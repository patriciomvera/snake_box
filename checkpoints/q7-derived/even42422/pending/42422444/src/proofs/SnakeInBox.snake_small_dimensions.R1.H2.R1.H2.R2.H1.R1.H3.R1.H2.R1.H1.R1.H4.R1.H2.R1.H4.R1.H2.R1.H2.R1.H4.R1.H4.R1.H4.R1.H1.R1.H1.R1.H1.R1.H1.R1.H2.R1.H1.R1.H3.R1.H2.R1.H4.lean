import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s33586 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 981870486713761803) (lf 57349) (lf 57349)) (node (lf 87046201075363972919820304) (lf 139649520484436) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 8412634141899923931268) (lf 138001058463756) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449944145) (lf 8559982887014198624278) (lf 7449944145) (lf 7449944145))) (node (node (lf 352267) (lf 136347495612427) (lf 352267) (lf 352267)) (node (lf 57727649128457) (lf 8265042167208377647162) (lf 57727649128457) (lf 57727649128457)) (node (lf 7449747535) (lf 1130511269347491872) (lf 7449747535) (lf 7449747535)) (node (lf 2056379) (lf 972891879862042662) (lf 2056379) (lf 2056379))) (node (node (lf 1543675923) (lf 1117004868243882012) (lf 1543675923) (lf 1543675923)) (node (lf 97318457409680) (lf 8486511190180933402696) (lf 97318457409680) (lf 97318457409680)) (node (lf 120410684874907) (lf 1103496269726875696) (lf 120410684874907) (lf 120410684874907)) (lf 3227927)) (node (node (lf 120407060603027) (lf 123158993305640) (lf 120407060603027) (lf 120407060603027)) (node (lf 69823350956091) (lf 1144039664308437082) (lf 69823350956091) (lf 69823350956091)) (node (lf 15369789603) (lf 8781388844198808289288) (lf 15369789603) (lf 15369789603)) (lf 3342667))) (node (node (node (lf 1597573) (lf 15302230027) (lf 1597573) (lf 1597573)) (node (lf 15101075617) (lf 900822184887795764) (lf 15101075617) (lf 15101075617)) (node (lf 57729259970569) (lf 1130496974890811412) (lf 57729259970569) (lf 57729259970569)) (node (lf 2007267) (lf 1071975468637208598) (lf 2007267) (lf 2007267))) (node (node (lf 112711552835717) (lf 16643981323) (lf 112711552835717) (lf 112711552835717)) (node (lf 837764100167843978) (lf 9150566947541339553850) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 6510223439) (lf 1103486373316771876) (lf 6510223439) (lf 6510223439)) (node (lf 141304358953183) (lf 909831590682116158) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 10182836931262867980292) (lf 9371927859933582409756) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12819308723) (lf 1671254) (lf 12819308723) (lf 12819308723)) (node (lf 69825498701903) (lf 138003608961118) (lf 69825498701903) (lf 69825498701903)) (lf 3277089)) (node (node (lf 1279038238836817932) (lf 139646433148968) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 140200551866543) (lf 136354877866086) (lf 140200551866543) (lf 140200551866543)) (node (lf 128108608643239) (lf 972885280778911752) (lf 128108608643239) (lf 128108608643239)) (lf 3359067))) (node (node (node (lf 2483200005) (lf 112162668757003) (lf 2483200005) (lf 2483200005)) (node (lf 15235113123) (lf 1671220) (lf 15235113123) (lf 15235113123)) (node (lf 128107668971721) (lf 1130496975025029142) (lf 128107668971721) (lf 128107668971721)) (node (lf 2023543) (lf 828753601639006240) (lf 2023543) (lf 2023543))) (node (node (lf 1433745) (lf 900814493943660572) (lf 1433745) (lf 1433745)) (node (lf 1433647) (lf 12885590080) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 1130507971215212582) (lf 1728595) (lf 1728595)) (node (lf 3187075) (lf 130856380727406) (lf 3187075) (lf 3187075))) (node (node (lf 14563942551) (lf 11543429160) (lf 14563942551) (lf 14563942551)) (node (lf 1107989974287171734) (lf 139646433149012) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1008928926708908190) (lf 1130517869235929162) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3375413)) (node (node (lf 8117414157133615939732) (lf 11543429172) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 141300197695665) (lf 1103478674856214536) (lf 141300197695665) (lf 141300197695665)) (node (lf 7047274537) (lf 7674512144379207122956) (lf 7047274537) (lf 7047274537)) (lf 3309935))) (node (node (node (lf 319495) (lf 1144019866924613643) (lf 319495) (lf 319495)) (node (lf 10847144904496058220550) (lf 1144037459110920244) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 981897982089117834) (lf 138001058578458) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 25233924214) (lf 936849888569327652) (lf 25233924214) (lf 25233924214))) (node (node (lf 5435957257) (lf 8043618171436002656284) (lf 5435957257) (lf 5435957257)) (node (lf 12819226795) (lf 1035940077903855688) (lf 12819226795) (lf 12819226795)) (node (lf 15101272265) (lf 1130514568553513002) (lf 15101272265) (lf 15101272265)) (lf 3293449)) (node (node (lf 972878685320429716) (lf 125356808290344) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 105015911211163) (lf 14630469718) (lf 105015911211163) (lf 105015911211163)) (node (lf 123710025113761) (lf 1103509466953613406) (lf 123710025113761) (lf 123710025113761)) (lf 3350935)) (node (node (lf 10805829783) (lf 1008911881190768704) (lf 10805829783) (lf 10805829783)) (node (lf 1728707) (lf 1103512759717183496) (lf 1728707) (lf 1728707)) (node (lf 7449927759) (lf 8559964871516177481748) (lf 7449927759) (lf 7449927759)) (lf 3187075)))) (node (node (node (node (lf 548869) (lf 1144000075715018763) (lf 548869) (lf 548869)) (node (lf 123705863954589) (lf 1008926174841929818) (lf 123705863954589) (lf 123705863954589)) (node (lf 13893181635) (lf 1103496267310956556) (lf 13893181635) (lf 13893181635)) (node (lf 860209) (lf 8560081966206000955414) (lf 860209) (lf 860209))) (node (node (lf 1400971) (lf 125358956437594) (lf 1400971) (lf 1400971)) (node (lf 10920940892388331913224) (lf 981896881435787322) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 14027448523) (lf 138003206111264) (lf 14027448523) (lf 14027448523)) (node (lf 2105589) (lf 999900283755282474) (lf 2105589) (lf 2105589))) (node (node (lf 12013707411) (lf 10469670940) (lf 12013707411) (lf 12013707411)) (node (lf 3959857203) (lf 15302459464) (lf 3959857203) (lf 3959857203)) (node (lf 9224362949183415074970) (lf 1130525564072607792) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3195163)) (node (node (lf 6862900449933387776138) (lf 5772050472) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 96114251527134608856825886) (lf 1035953273654001760) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 128108474425509) (lf 8560036922513145774088) (lf 128108474425509) (lf 128108474425509)) (lf 3260753))) (node (node (node (lf 1335443) (lf 139649520484363) (lf 1335443) (lf 1335443)) (node (lf 2617548835) (lf 981890277923356724) (lf 2617548835) (lf 2617548835)) (node (lf 14564270277) (lf 1103486372243030036) (lf 14564270277) (lf 14564270277)) (node (lf 2023651) (lf 828753601236353050) (lf 2023651) (lf 2023651))) (node (node (lf 7527046280383705464964) (lf 94568469299228) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318390292621) (lf 15302344762) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912858317001) (lf 1103496268921569316) (lf 114912858317001) (lf 114912858317001)) (node (lf 140203773386943) (lf 936856486981271620) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1237015) (lf 9371954881531346681884) (lf 1237015) (lf 1237015)) (node (lf 12819308695) (lf 1144034165810774106) (lf 12819308695) (lf 12819308695)) (node (lf 69825364451359) (lf 1130511271360757822) (lf 69825364451359) (lf 69825364451359)) (lf 3211559)) (node (node (lf 86322065875085) (lf 125359358738472) (lf 86322065875085) (lf 86322065875085)) (node (lf 9371810785588751483038) (lf 1103463281693196296) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15638257831) (lf 8781695088973470040072) (lf 15638257831) (lf 15638257831)) (lf 3277151))) (node (node (node (lf 10000343173) (lf 981886982677020730) (lf 10000343173) (lf 10000343173)) (node (lf 29139809902597) (lf 139646433132596) (lf 29139809902597) (lf 29139809902597)) (node (lf 8560262142083443753096) (lf 1130507970141470742) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 8523800679) (lf 999900283084193824) (lf 8523800679) (lf 8523800679))) (node (node (lf 1695883) (lf 1008900885000749084) (lf 1695883) (lf 1695883)) (node (lf 7449485359) (lf 8265123235300205346880) (lf 7449485359) (lf 7449485359)) (node (lf 6107619411) (lf 134704671277094) (lf 6107619411) (lf 6107619411)) (node (lf 3252619) (lf 999917877283504190) (lf 3252619) (lf 3252619))) (node (node (lf 10805747849) (lf 126455380754472) (lf 10805747849) (lf 10805747849)) (node (lf 2039993) (lf 14630469716) (lf 2039993) (lf 2039993)) (node (lf 1144036915530023070) (lf 1130531063375659082) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3506485)) (node (node (lf 1302559) (lf 1409076) (lf 1302559) (lf 1302559)) (node (lf 9445602264933595545760) (lf 1103486371437723656) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 66527500509225) (lf 8781316788803793485836) (lf 66527500509225) (lf 66527500509225)) (lf 3482023))) (node (node (node (lf 9740061023700435124228) (lf 123158993657952) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 15503515811) (lf 15435874356) (lf 15503515811) (lf 15503515811)) (node (lf 121510062301381) (lf 138003206062106) (lf 121510062301381) (lf 121510062301381)) (node (lf 136905775456473) (lf 828755801064947750) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 9731940489) (lf 105563585773596) (lf 9731940489) (lf 9731940489)) (node (lf 16040583343) (lf 981894675970031688) (lf 16040583343) (lf 16040583343)) (node (lf 1794139) (lf 138003206193194) (lf 1794139) (lf 1794139)) (lf 3244301)) (node (node (lf 50029725442067) (lf 900825483422728232) (lf 50029725442067) (lf 50029725442067)) (node (lf 9224227824150619963546) (lf 1867862) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 141302345441441) (lf 5460866824533992112136) (lf 141302345441441) (lf 141302345441441)) (lf 3506497)) (node (node (lf 12819095707) (lf 1144019870012129344) (lf 12819095707) (lf 12819095707)) (node (lf 1613893) (lf 1130485979237498892) (lf 1613893) (lf 1613893)) (node (lf 13503584176538181550126) (lf 8191120062033862934548) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3383707)))) (node (node (node (node (lf 286731) (lf 15301148679) (lf 286731) (lf 286731)) (node (lf 10805813393) (lf 125359359361120) (lf 10805813393) (lf 10805813393)) (node (lf 13826064578) (lf 1130525561656688652) (lf 13826064578) (lf 13826064578)) (node (lf 974931) (lf 8191210135125922136086) (lf 974931) (lf 974931))) (node (node (lf 9887580933094851559428) (lf 1144034160575987723) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1342104577880973322) (lf 981886979388637242) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 1695947) (lf 1130534359092019232) (lf 1695947) (lf 1695947)) (node (lf 2007229) (lf 999900284157935664) (lf 2007229) (lf 2007229))) (node (node (lf 14161207443) (lf 125354795253788) (lf 14161207443) (lf 14161207443)) (node (lf 1466515) (lf 139651399532616) (lf 1466515) (lf 1466515)) (node (lf 14832853149) (lf 1130534360165761072) (lf 14832853149) (lf 14832853149)) (lf 3375389)) (node (node (lf 8043618172539877081226) (lf 126450682986536) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 140200686117051) (lf 9371981940512506298464) (lf 140200686117051) (lf 140200686117051)) (node (lf 1099005867797004452) (lf 8560081958509419560968) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3424597))) (node (node (node (lf 1089541) (lf 119852807651339) (lf 1089541) (lf 1089541)) (node (lf 11208532131) (lf 981894675969933364) (lf 11208532131) (lf 11208532131)) (node (lf 15638077641) (lf 1130531059751780372) (lf 15638077641) (lf 15638077641)) (node (lf 2056403) (lf 8191120065332397817882) (lf 2056403) (lf 2056403))) (node (node (lf 647185) (lf 85767678656540) (lf 647185) (lf 647185)) (node (lf 97318390243469) (lf 918844288031850560) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724066449) (lf 1103509463061299236) (lf 114912724066449) (lf 114912724066449)) (node (lf 9408965512754617893054) (lf 1071964475802632260) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1237139) (lf 126454307012636) (lf 1237139) (lf 1237139)) (node (lf 12819259543) (lf 136354744336504) (lf 12819259543) (lf 12819259543)) (node (lf 123710025195727) (lf 138003206357054) (lf 123710025195727) (lf 123710025195727)) (lf 3457321)) (node (node (lf 121506572230797) (lf 1867816) (lf 121506572230797) (lf 121506572230797)) (node (lf 175926223028256) (lf 1103469878763061256) (lf 175926223028256) (lf 175926223028256)) (node (lf 16577847527) (lf 6051198665889813790732) (lf 16577847527) (lf 16577847527)) (lf 3440993))) (node (node (node (lf 11074117765) (lf 1116994970222805003) (lf 11074117765) (lf 11074117765)) (node (lf 94569074278532) (lf 704564) (lf 94569074278532) (lf 94569074278532)) (node (lf 1486237360290619402) (lf 1130525562327777302) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 16712130791) (lf 6494001601647080685604) (lf 16712130791) (lf 16712130791))) (node (node (lf 927837191354318986) (lf 1116987276057837596) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 4228243495) (lf 123158187999296) (lf 4228243495) (lf 4228243495)) (node (lf 46734814781461) (lf 1130531060959739942) (lf 46734814781461) (lf 46734814781461)) (node (lf 3449251) (lf 8191291228506517274698) (lf 3449251) (lf 3449251))) (node (node (lf 14563844233) (lf 119852807651368) (lf 14563844233) (lf 14563844233)) (node (lf 32439015923739) (lf 136354743648340) (lf 32439015923739) (lf 32439015923739)) (node (lf 193520556818464) (lf 1103509466014089296) (lf 193520556818464) (lf 193520556818464)) (lf 3440955)) (node (node (lf 6375612447) (lf 112162669690938) (lf 6375612447) (lf 6375612447)) (node (lf 1597507) (lf 1103496267042521096) (lf 1597507) (lf 1597507)) (node (lf 136904835899593) (lf 828750301761896460) (lf 136904835899593) (lf 136904835899593)) (lf 3252619))) (node (node (node (lf 9740205152083120300038) (lf 119852807913483) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 22542605918217) (lf 864793388674187322) (lf 22542605918217) (lf 22542605918217)) (node (lf 990906280989769924) (lf 1130493677161185312) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 136904835801273) (lf 882806693175001126) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10805715081) (lf 8043681221830785957916) (lf 10805715081) (lf 10805715081)) (node (lf 4362477615) (lf 981894675970048072) (lf 4362477615) (lf 4362477615)) (node (lf 1558297154224209946) (lf 1130531061228175402) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3211535)) (node (node (lf 85231410240267290920763402) (lf 12885426216) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12685107373) (lf 16643981398) (lf 12685107373) (lf 12685107373)) (node (lf 9445746397716005126304) (lf 972859992011096072) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3227973)) (node (node (lf 14966841503) (lf 119860459044954) (lf 14966841503) (lf 14966841503)) (node (lf 125907571876035) (lf 1103472078054785036) (lf 125907571876035) (lf 125907571876035)) (node (lf 139654017630382) (lf 999900282278887444) (lf 139654017630382) (lf 139654017630382)) (lf 3539327)))) (node (node (node (node (lf 77978150488493595035746308) (lf 105564659515403) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123705863938193) (lf 139653278957694) (lf 123705863938193) (lf 123705863938193)) (node (lf 15436726466) (lf 1130491477332590612) (lf 15436726466) (lf 15436726466)) (node (lf 679987) (lf 8560199059796312801302) (lf 679987) (lf 679987))) (node (node (lf 112710479126669) (lf 1117015860944044043) (lf 112710479126669) (lf 112710479126669)) (node (lf 102816082649251) (lf 981886979388653626) (lf 102816082649251) (lf 102816082649251)) (node (lf 1958095) (lf 1103478676735262756) (lf 1958095) (lf 1958095)) (node (lf 69826438225983) (lf 999917876343980080) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1220629) (lf 1026940572277620764) (lf 1220629) (lf 1220629)) (node (lf 169328347856932) (lf 136353133035604) (lf 169328347856932) (lf 169328347856932)) (node (lf 1826911) (lf 134704134553680) (lf 1826911) (lf 1826911)) (lf 3522845)) (node (node (lf 15944730714125) (lf 123151745466408) (lf 15944730714125) (lf 15944730714125)) (node (lf 140200686117039) (lf 1117019166726881382) (lf 140200686117039) (lf 140200686117039)) (node (lf 1892455) (lf 118759604944904) (lf 1892455) (lf 1892455)) (lf 3359063))) (node (node (node (lf 4630585349) (lf 1138740) (lf 4630585349) (lf 4630585349)) (node (lf 11476983971) (lf 13690912820) (lf 11476983971) (lf 11476983971)) (node (lf 15638012041) (lf 1130491477466808342) (lf 15638012041) (lf 15638012041)) (node (lf 1728691) (lf 999900282681540634) (lf 1728691) (lf 1728691))) (node (node (lf 647215) (lf 1035913683047612444) (lf 647215) (lf 647215)) (node (lf 792728653582860428) (lf 112163071623232) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 941365585509941392) (lf 1103478676869480486) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 17249018081) (lf 1044949475108126800) (lf 17249018081) (lf 17249018081))) (node (node (lf 12416376981) (lf 102266124582952) (lf 12416376981) (lf 12416376981)) (node (lf 855785096216887446) (lf 119852807929940) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 140202833862815) (lf 1130534361105285182) (lf 140202833862815) (lf 140202833862815)) (lf 3260715)) (node (node (lf 103914386137229) (lf 1144040757645852712) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115691323553) (lf 1103473177297993736) (lf 106115691323553) (lf 106115691323553)) (node (lf 9076870068535266394278) (lf 828743704692031500) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3309923))) (node (node (node (lf 13221798021) (lf 105558753935371) (lf 13221798021) (lf 13221798021)) (node (lf 125355869642884) (lf 14630469684) (lf 125355869642884) (lf 125355869642884)) (node (lf 120410282221763) (lf 1130493676758532122) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023655) (lf 828759099465662500) (lf 2023655) (lf 2023655))) (node (node (lf 3288473613) (lf 10469408796) (lf 3288473613) (lf 3288473613)) (node (lf 11879702695) (lf 136352327729216) (lf 11879702695) (lf 11879702695)) (node (lf 186922681532436) (lf 1130500274902138922) (lf 186922681532436) (lf 186922681532436)) (node (lf 3178761) (lf 1044957173837004894) (lf 3178761) (lf 3178761))) (node (node (lf 14564139169) (lf 136347495333928) (lf 14564139169) (lf 14564139169)) (node (lf 1414162721943142426) (lf 16643981396) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123710025212065) (lf 138003609223262) (lf 123710025212065) (lf 123710025212065)) (lf 3211583)) (node (node (lf 4228112407) (lf 112163072344128) (lf 4228112407) (lf 4228112407)) (node (lf 13624713411) (lf 1103503963624030216) (lf 13624713411) (lf 13624713411)) (node (lf 136355080093896) (lf 936849886958714892) (lf 136355080093896) (lf 136355080093896)) (lf 3449251))) (node (node (node (lf 109960827576452) (lf 139646433132555) (lf 109960827576452) (lf 109960827576452)) (node (lf 57727112241161) (lf 9371810782835944980538) (lf 57727112241161) (lf 57727112241161)) (node (lf 990906280989720716) (lf 134702523744288) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 9187586568371679461560) (lf 999900283486847014) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14027071633) (lf 112160655720476) (lf 14027071633) (lf 14027071633)) (node (lf 106114751783085) (lf 8265123239698251857992) (lf 106114751783085) (lf 106114751783085)) (node (lf 121510733439131) (lf 1103486374122078256) (lf 121510733439131) (lf 121510733439131)) (lf 3326223)) (node (node (lf 87421711769747) (lf 1035937872303685672) (lf 87421711769747) (lf 87421711769747)) (node (lf 12684992669) (lf 123159932829786) (lf 12684992669) (lf 12684992669)) (node (lf 6913024035) (lf 6125057697579801018376) (lf 6913024035) (lf 6913024035)) (lf 3195211)) (node (node (lf 53330676293661) (lf 11543429204) (lf 53330676293661) (lf 53330676293661)) (node (lf 125907571875973) (lf 1103475376589717516) (lf 125907571875973) (lf 125907571875973)) (node (lf 1144045712428351662) (lf 1044953870738718740) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 112160655245323))))) (node (node (node (node (node (lf 90117) (lf 1008892084880637959) (lf 90117) (lf 90117)) (node (lf 10625756967207516225552) (lf 123156845822038) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1026930679425286276) (lf 1103486371706159116) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449944113) (lf 8560009908611962896406) (lf 7449944113) (lf 7449944113))) (node (node (lf 614411) (lf 139646433148939) (lf 614411) (lf 614411)) (node (lf 10920940892388331929636) (lf 8486403096093294919738) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 6375989323) (lf 1130514567882424352) (lf 6375989323) (lf 6375989323)) (node (lf 2105595) (lf 8781695105466144456742) (lf 2105595) (lf 2105595))) (node (node (lf 1812111379) (lf 1144026466008154140) (lf 1812111379) (lf 1812111379)) (node (lf 105564995960976) (lf 123158724870216) (lf 105564995960976) (lf 105564995960976)) (node (lf 9224371956933029675210) (lf 1130517867491098672) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3277079)) (node (node (lf 120409073885339) (lf 15302492200) (lf 120409073885339) (lf 120409073885339)) (node (lf 69823350956079) (lf 136354072559706) (lf 69823350956079) (lf 69823350956079)) (node (lf 15504007363) (lf 6494001586253917896712) (lf 15504007363) (lf 15504007363)) (lf 3178833))) (node (node (node (lf 1204363) (lf 1409031) (lf 1204363) (lf 1204363)) (node (lf 123708011454609) (lf 981886979388424244) (lf 123708011454609) (lf 123708011454609)) (node (lf 57729796874249) (lf 1103478675661520916) (lf 57729796874249) (lf 57729796874249)) (node (lf 2007251) (lf 8560289131788860375062) (lf 2007251) (lf 2007251))) (node (node (lf 112711552966797) (lf 16644137080) (lf 112711552966797) (lf 112711552966797)) (node (lf 837765199679471754) (lf 9371927876426256826426) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6510223433) (lf 1130507971080994852) (lf 6510223433) (lf 6510223433)) (node (lf 141304358953151) (lf 936853188446388286) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 10537312403) (lf 1026943870812553244) (lf 10537312403) (lf 10537312403)) (node (lf 12416606375) (lf 125358956970074) (lf 12416606375) (lf 12416606375)) (node (lf 69825498701855) (lf 134705745166440) (lf 69825498701855) (lf 69825498701855)) (lf 3326241)) (node (node (lf 1279039888305586188) (lf 125358956036136) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 140200551866527) (lf 9372063008604333998182) (lf 140200551866527) (lf 140200551866527)) (node (lf 16040927463) (lf 972891877848776712) (lf 16040927463) (lf 16040927463)) (lf 3391835))) (node (node (node (lf 4630683653) (lf 102260219002891) (lf 4630683653) (lf 4630683653)) (node (lf 8338730055520019054755) (lf 136353133035572) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 119311039013001) (lf 1130500273559961622) (lf 119311039013001) (lf 119311039013001)) (node (lf 8523817079) (lf 7674593220167616217120) (lf 8523817079) (lf 8523817079))) (node (node (lf 1695889) (lf 112161730035740) (lf 1695889) (lf 1695889)) (node (lf 3288719403) (lf 1144019866924777536) (lf 3288719403) (lf 3288719403)) (node (lf 5839167571) (lf 1130514568285077542) (lf 5839167571) (lf 5839167571)) (node (lf 3195139) (lf 1044957171689521246) (lf 3195139) (lf 3195139))) (node (node (lf 12416376969) (lf 119858310889512) (lf 12416376969) (lf 12416376969)) (node (lf 1107989973884518550) (lf 1008926169741606996) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1144037465621479582) (lf 138003206455370) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3391797)) (node (node (lf 8117414157133615939724) (lf 119858310889524) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 141300197630113) (lf 1130500272620437512) (lf 141300197630113) (lf 141300197630113)) (node (lf 8121032777) (lf 972858892767887372) (lf 8121032777) (lf 8121032777)) (lf 3375473))) (node (node (node (lf 1122313) (lf 1035937874786959432) (lf 1122313) (lf 1122313)) (node (lf 10847144907794660253702) (lf 1867828) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 114912724082885) (lf 1130507970409906202) (lf 114912724082885) (lf 114912724082885)) (node (lf 25233924200) (lf 118759605174308) (lf 25233924200) (lf 25233924200))) (node (node (lf 3288604689) (lf 102265050841116) (lf 3288604689) (lf 3288604689)) (node (lf 16040452267) (lf 13691846728) (lf 16040452267) (lf 16040452267)) (node (lf 16711950553) (lf 1103496269324222506) (lf 16711950553) (lf 16711950553)) (lf 3326217)) (node (node (lf 972878684649324680) (lf 1035930175722176552) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 102816351084699) (lf 1117012562409111638) (lf 102816351084699) (lf 102816351084699)) (node (lf 123709890961617) (lf 1130534363252768862) (lf 123709890961617) (lf 123709890961617)) (lf 3375425)) (node (node (lf 12819112095) (lf 125357211877440) (lf 12819112095) (lf 12819112095)) (node (lf 1859779) (lf 1130534357481406472) (lf 1859779) (lf 1859779)) (node (lf 7449927727) (lf 828747003763834900) (lf 7449927727) (lf 7449927727)) (lf 3219847)))) (node (node (node (node (lf 286727) (lf 11543052295) (lf 286727) (lf 286727)) (node (lf 12953329823) (lf 125358956707930) (lf 12953329823) (lf 12953329823)) (node (lf 15503794371) (lf 1130517865075179532) (lf 15503794371) (lf 15503794371)) (node (lf 663601) (lf 882806692101259286) (lf 663601) (lf 663601))) (node (node (lf 1663115) (lf 14630469643) (lf 1663115) (lf 1663115)) (node (lf 1400875) (lf 13691732026) (lf 1400875) (lf 1400875)) (node (lf 1712335) (lf 1130525562998865952) (lf 1712335) (lf 1712335)) (node (lf 2105565) (lf 882806693846089776) (lf 2105565) (lf 2105565))) (node (node (lf 14161191059) (lf 1144000075715477532) (lf 14161191059) (lf 14161191059)) (node (lf 3557187619) (lf 1117018065336205384) (lf 3557187619) (lf 3557187619)) (node (lf 9224371956382669815962) (lf 1103509463866605616) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3244315)) (node (node (lf 8043492070650799079562) (lf 119852807913512) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11732696719620923834398) (lf 15302656096) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 125909316706469) (lf 8781397851398063046664) (lf 125909316706469) (lf 125909316706469)) (lf 3342673))) (node (node (node (lf 1597587) (lf 105557411659787) (lf 1597587) (lf 1597587)) (node (lf 2885984291) (lf 12885426228) (lf 2885984291) (lf 2885984291)) (node (lf 15638012101) (lf 1103489670777962516) (lf 15638012101) (lf 15638012101)) (node (lf 2023635) (lf 828755800259641370) (lf 2023635) (lf 2023635))) (node (node (lf 139275) (lf 837755296490520604) (lf 139275) (lf 139275)) (node (lf 95119232770189) (lf 126456320278586) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085573325) (lf 1130517866685792292) (lf 123709085573325) (lf 123709085573325)) (node (lf 9445881521099734106334) (lf 118760410644548) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1252017190627065862) (lf 15302098972) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 12416508055) (lf 15034056800) (lf 12416508055) (lf 12416508055)) (node (lf 69825364418639) (lf 1130514569895690302) (lf 69825364418639) (lf 69825364418639)) (lf 3227943)) (node (node (lf 103914386186389) (lf 1035951066443415592) (lf 103914386186389) (lf 103914386186389)) (node (lf 1581121) (lf 1130484879457419272) (lf 1581121) (lf 1581121)) (node (lf 16040911075) (lf 5534689831825006821388) (lf 16040911075) (lf 16040911075)) (lf 3318163))) (node (node (node (lf 11074084997) (lf 125356808290315) (lf 11074084997) (lf 11074084997)) (node (lf 1315073083908046852) (lf 119852807929908) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 1663051) (lf 1130514567211335702) (lf 1663051) (lf 1663051)) (node (lf 8523800663) (lf 1044936279357980704) (lf 8523800663) (lf 8523800663))) (node (node (lf 1433759) (lf 125355869569052) (lf 1433759) (lf 1433759)) (node (lf 3154468903) (lf 1026940574693539904) (lf 3154468903) (lf 3154468903)) (node (lf 14698569923) (lf 1103503965637296166) (lf 14698569923) (lf 14698569923)) (node (lf 3285391) (lf 1044953873557291070) (lf 3285391) (lf 3285391))) (node (node (lf 12416458901) (lf 1409064) (lf 12416458901) (lf 12416458901)) (node (lf 16711688377) (lf 1117012562409111636) (lf 16711688377) (lf 16711688377)) (node (lf 1843297) (lf 1130534361910591562) (lf 1843297) (lf 1843297)) (lf 3522869)) (node (node (lf 2214846491) (lf 136350985551924) (lf 2214846491) (lf 2214846491)) (node (lf 9445602264933595480224) (lf 1130507969201946632) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 136904835916005) (lf 8559964867118130970636) (lf 136904835916005) (lf 136904835916005)) (lf 3506545))) (node (node (node (lf 9740205138888510980100) (lf 15302492171) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15503581351) (lf 16643981364) (lf 15503581351) (lf 15503581351)) (node (lf 114912724033677) (lf 1130525562596212762) (lf 114912724033677) (lf 114912724033677)) (node (lf 141303956185305) (lf 828759099599880230) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10805715085) (lf 9371810766343270563868) (lf 10805715085) (lf 10805715085)) (node (lf 8781505959783715651750) (lf 1035937872303784008) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232909840411) (lf 1103503965905731626) (lf 52232909840411) (lf 52232909840411)) (lf 3260685)) (node (node (lf 50031738724379) (lf 981890277923356712) (lf 50031738724379) (lf 50031738724379)) (node (lf 9224218816401005428890) (lf 139653278580822) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9445746397716005191888) (lf 828739306377019400) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3522881)) (node (node (lf 14966579355) (lf 109962706190408) (lf 14966579355) (lf 14966579355)) (node (lf 46734143692867) (lf 1130488178260787212) (lf 46734143692867) (lf 46734143692867)) (node (lf 140203773452495) (lf 8560081965106489327636) (lf 140203773452495) (lf 140203773452495)) (lf 3408255)))) (node (node (node (node (lf 286739) (lf 15301148683) (lf 286739) (lf 286739)) (node (lf 12953329821) (lf 15033794656) (lf 12953329821) (lf 12953329821)) (node (lf 126457663258818) (lf 1103509461450686476) (lf 126457663258818) (lf 126457663258818)) (node (lf 974899) (lf 8560145016600784257046) (lf 974899) (lf 974899))) (node (node (lf 1206973497100812292) (lf 1144034161448697946) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 10994520702000933650442) (lf 125356808503354) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14966972619) (lf 1103473179177041956) (lf 14966972619) (lf 14966972619)) (node (lf 1810621) (lf 1044936280431722544) (lf 1810621) (lf 1810621))) (node (node (lf 12013756563) (lf 10469687324) (lf 12013756563) (lf 12013756563)) (node (lf 12550824099) (lf 15302492244) (lf 12550824099) (lf 12550824099)) (node (lf 15101305037) (lf 138001461477438) (lf 15101305037) (lf 15101305037)) (lf 3391773)) (node (node (lf 1286173) (lf 688168) (lf 1286173) (lf 1286173)) (node (lf 12953575599) (lf 136354475212896) (lf 12953575599) (lf 12953575599)) (node (lf 9003056068993060733092) (lf 882806691161735176) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3473749))) (node (node (node (lf 872488965) (lf 15301246987) (lf 872488965) (lf 872488965)) (node (lf 11476967587) (lf 1035937872303685684) (lf 11476967587) (lf 11476967587)) (node (lf 14027399305) (lf 1103512760522489876) (lf 14027399305) (lf 14027399305)) (node (lf 2056371) (lf 882806692369694746) (lf 2056371) (lf 2056371))) (node (node (lf 253963) (lf 981870486713860124) (lf 253963) (lf 253963)) (node (lf 103915728511117) (lf 900825484228100160) (lf 103915728511117) (lf 103915728511117)) (node (lf 123709085556881) (lf 1103512761596231716) (lf 123709085556881) (lf 123709085556881)) (node (lf 17249067257) (lf 936859785516154954) (lf 17249067257) (lf 17249067257))) (node (node (lf 1302679) (lf 9371981903129110954012) (lf 1302679) (lf 1302679)) (node (lf 12819161239) (lf 15436709990) (lf 12819161239) (lf 12819161239)) (node (lf 140202833862875) (lf 1130525565012131902) (lf 140202833862875) (lf 140202833862875)) (lf 3162411)) (node (node (lf 88521223348365) (lf 136354743648296) (lf 88521223348365) (lf 88521223348365)) (node (lf 175926222913568) (lf 1130491476527284232) (lf 175926222913568) (lf 175926222913568)) (node (lf 135805726941351) (lf 6124985642184786214924) (lf 135805726941351) (lf 135805726941351)) (lf 3490145))) (node (node (node (lf 13221601413) (lf 1144016568389681163) (lf 13221601413) (lf 13221601413)) (node (lf 125355869642914) (lf 139646433148980) (lf 125355869642914) (lf 125355869642914)) (node (lf 12175256455500754599946) (lf 1103509462121775126) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2040055) (lf 828753601907441700) (lf 2040055) (lf 2040055))) (node (node (lf 1187857) (lf 1144008873822109724) (lf 1187857) (lf 1187857)) (node (lf 7449468967) (lf 15302393920) (lf 7449468967) (lf 7449468967)) (node (lf 186922681647172) (lf 1103512761730449446) (lf 186922681647172) (lf 186922681647172)) (node (lf 3482023) (lf 8781587038866296668234) (lf 3482023) (lf 3482023))) (node (node (lf 14564139157) (lf 15301247016) (lf 14564139157) (lf 14564139157)) (node (lf 1414164371814629418) (lf 139653278580820) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1585320401457250336) (lf 1103512764549021776) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3506491)) (node (node (lf 2080595991) (lf 102266124795962) (lf 2080595991) (lf 2080595991)) (node (lf 5033730115) (lf 1130517864806744072) (lf 5033730115) (lf 5033730115)) (node (lf 136355080093924) (lf 828753600296828940) (lf 136355080093924) (lf 136355080093924)) (lf 3375481))) (node (node (node (lf 9731907717) (lf 688139) (lf 9731907717) (lf 9731907717)) (node (lf 57727112241189) (lf 864793388808405050) (lf 57727112241189) (lf 57727112241189)) (node (lf 936861435992506508) (lf 1130494776672829472) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 9445854497302812360920) (lf 909828290939273254) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 11879456905) (lf 8265042150715703230492) (lf 11879456905) (lf 11879456905)) (node (lf 35737416572945) (lf 1008916274136924232) (lf 35737416572945) (lf 35737416572945)) (node (lf 1558295504352788506) (lf 1130534359763107882) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3244303)) (node (node (lf 85232590831888008332066826) (lf 112163608395816) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12685107357) (lf 1144050653250650198) (lf 12685107357) (lf 12685107357)) (node (lf 9445746397715736690848) (lf 828747002958528520) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3408201)) (node (node (lf 8191210140627843104918) (lf 123158993928288) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125907840311491) (lf 1130493675819008012) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407076245678) (lf 1071957876316946452) (lf 131407076245678) (lf 131407076245678)) (lf 94568469200907)))) (node (node (node (node (lf 1138821) (lf 11543429131) (lf 1138821) (lf 1138821)) (node (lf 123708011454621) (lf 15436447846) (lf 123708011454621) (lf 123708011454621)) (node (lf 1646665) (lf 1130493676355878932) (lf 1646665) (lf 1646665)) (node (lf 1666396739890462770) (lf 972891878788300822) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 112711552868493) (lf 1144037459110920203) (lf 112711552868493) (lf 112711552868493)) (node (lf 6862972516324592599178) (lf 8265123232001670463546) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040845519) (lf 1130500274499485732) (lf 16040845519) (lf 16040845519)) (node (lf 1720444884563640414) (lf 1044953872617766960) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 46732801122323) (lf 8486484144393913319452) (lf 46732801122323) (lf 46732801122323)) (node (lf 169328347856916) (lf 139651667968084) (lf 169328347856916) (lf 169328347856916)) (node (lf 53332690034775) (lf 138002669437008) (lf 53332690034775) (lf 53332690034775)) (lf 3178785)) (node (node (lf 18143888187405) (lf 15301525544) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819325103) (lf 1144040764491153510) (lf 12819325103) (lf 12819325103)) (node (lf 61029942616103) (lf 999900281473581064) (lf 61029942616103) (lf 61029942616103)) (lf 3408215))) (node (node (node (lf 1409392645) (lf 136347495333899) (lf 1409392645) (lf 1409392645)) (node (lf 12013854883) (lf 119860458373172) (lf 12013854883) (lf 12013854883)) (node (lf 114912455598217) (lf 1103472078725873686) (lf 114912455598217) (lf 114912455598217)) (node (lf 9224480056518695862450) (lf 1044936278955327514) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 81605370723245044590002182) (lf 10469310492) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 846773498580123788) (lf 125358017347648) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1008921229322190992) (lf 1130500274633703462) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 17249018049) (lf 1071971072872398928) (lf 17249018049) (lf 17249018049))) (node (node (lf 14563860629) (lf 109962706092072) (lf 14563860629) (lf 14563860629)) (node (lf 1107989974287270054) (lf 123151745466452) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 140202699612367) (lf 134704671522884) (lf 140202699612367) (lf 140202699612367)) (lf 3309867)) (node (node (lf 121506572181645) (lf 16643981352) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115557171377) (lf 1130494775062216712) (lf 106115557171377) (lf 106115557171377)) (node (lf 1908841) (lf 7010429357724455305228) (lf 1908841) (lf 1908841)) (lf 3424615))) (node (node (node (lf 7231862348606289805445) (lf 981890277923356683) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1368103) (lf 1117012562409111604) (lf 1368103) (lf 1368103)) (node (lf 8043708269824413548682) (lf 1130494776270176282) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2039929) (lf 972874287541518372) (lf 2039929) (lf 2039929))) (node (node (lf 5435957261) (lf 7084387479601361141788) (lf 5435957261) (lf 5435957261)) (node (lf 12819243183) (lf 139650862661696) (lf 12819243183) (lf 12819243183)) (node (lf 1540295950055694418) (lf 138001058709546) (lf 1540295950055694418) (lf 1540295950055694418)) (node (lf 3211529) (lf 1071984269159415912) (lf 3211529) (lf 3211529))) (node (node (lf 14564139145) (lf 864793387331960872) (lf 14564139145) (lf 14564139145)) (node (lf 105016045559979) (lf 17046683732) (lf 105016045559979) (lf 105016045559979)) (node (lf 123710025179345) (lf 134705745428584) (lf 123710025179345) (lf 123710025179345)) (lf 3244351)) (node (node (lf 6375596055) (lf 105564659679296) (lf 6375596055) (lf 6375596055)) (node (lf 14161584323) (lf 1130525561388253192) (lf 14161584323) (lf 14161584323)) (node (lf 136355080077512) (lf 1044936278015803404) (lf 136355080077512) (lf 136355080077512)) (lf 3473785))) (node (node (node (lf 1138699) (lf 119852807929867) (lf 1138699) (lf 1138699)) (node (lf 26940786647049) (lf 918844287629197370) (lf 26940786647049) (lf 26940786647049)) (node (lf 1695823) (lf 138001058627616) (lf 1695823) (lf 1695823)) (node (lf 9445854496202495295672) (lf 1044936279760633894) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 14027202705) (lf 125358017052700) (lf 14027202705) (lf 14027202705)) (node (lf 106114751766673) (lf 8486484168583169130568) (lf 106114751766673) (lf 106114751766673)) (node (lf 122610245066955) (lf 1130507971886301232) (lf 122610245066955) (lf 122610245066955)) (lf 3227925)) (node (node (lf 102815008792731) (lf 13422362664) (lf 102815008792731) (lf 102815008792731)) (node (lf 864795044787617948) (lf 9150593986731289870426) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1594330349826490402) (lf 6493992579054663139336) (lf 1594330349826490402) (lf 1594330349826490402)) (lf 3244363)) (node (node (lf 53330676293649) (lf 15302230100) (lf 53330676293649) (lf 53330676293649)) (node (lf 125907840311429) (lf 1130496974353940492) (lf 125907840311429) (lf 125907840311429)) (node (lf 909417) (lf 828747003898052630) (lf 909417) (lf 909417)) (lf 85767544340491))))) (node (node (node (node (node (lf 155653) (lf 125354794778635) (lf 155653) (lf 155653)) (node (lf 10805829789) (lf 15302230102) (lf 10805829789) (lf 10805829789)) (node (lf 1026932878448541828) (lf 1130507969470382092) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449747505) (lf 828753600967917590) (lf 7449747505) (lf 7449747505))) (node (node (lf 1155211) (lf 1008926169741606923) (lf 1155211) (lf 1155211)) (node (lf 10920940888539839889416) (lf 109963645616186) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 7449731147) (lf 1130517866417356832) (lf 7449731147) (lf 7449731147)) (node (lf 2056413) (lf 8560081977201117233194) (lf 2056413) (lf 2056413))) (node (node (lf 1812127763) (lf 85767679016988) (lf 1812127763) (lf 1812127763)) (node (lf 105564995944592) (lf 9371954905720602493000) (lf 105564995944592) (lf 105564995944592)) (node (lf 9224371956933029675162) (lf 134704671359024) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3293463)) (node (node (lf 120409073901723) (lf 126457528238120) (lf 120409073901723) (lf 120409073901723)) (node (lf 69823350956063) (lf 139652607492186) (lf 69823350956063) (lf 69823350956063)) (node (lf 15504007331) (lf 828753600028393480) (lf 15504007331) (lf 15504007331)) (lf 3211601))) (node (node (node (lf 1335435) (lf 1409035) (lf 1335435) (lf 1335435)) (node (lf 8265006124671624773776) (lf 12482723892) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1477237857751474244) (lf 134702523645972) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 2007219) (lf 6272613645666841002010) (lf 2007219) (lf 2007219))) (node (node (lf 6346382602072256233604) (lf 17046683659) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 97318390292645) (lf 123157785346106) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436416017) (lf 1103489671851704356) (lf 5436416017) (lf 5436416017)) (node (lf 141304358756543) (lf 118760007991358) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 10537312389) (lf 8486511165991677591580) (lf 10537312389) (lf 10537312389)) (node (lf 12416606359) (lf 14631403610) (lf 12416606359) (lf 12416606359)) (node (lf 69825364451415) (lf 138004280049768) (lf 69825364451415) (lf 69825364451415)) (lf 3195173)) (node (node (lf 88521223397525) (lf 14630469672) (lf 88521223397525) (lf 88521223397525)) (node (lf 17114325167) (lf 139654620758136) (lf 17114325167) (lf 17114325167)) (node (lf 131407277777063) (lf 999917873659625480) (lf 131407277777063) (lf 131407277777063)) (lf 3440987))) (node (node (node (lf 4630814725) (lf 102260353220619) (lf 4630814725) (lf 4630814725)) (node (lf 1351717) (lf 139651667968052) (lf 1351717) (lf 1351717)) (node (lf 128107132035209) (lf 138001058545686) (lf 128107132035209) (lf 128107132035209)) (node (lf 8121147495) (lf 882806692772347936) (lf 8121147495) (lf 8121147495))) (node (node (lf 1302667) (lf 94568469659676) (lf 1302667) (lf 1302667)) (node (lf 3288719399) (lf 981890277923536960) (lf 3288719399) (lf 3288719399)) (node (lf 6107603027) (lf 1103496269055787046) (lf 6107603027) (lf 6107603027)) (node (lf 3219847) (lf 1071978769453793374) (lf 3219847) (lf 3219847))) (node (node (lf 14563860617) (lf 123156845821992) (lf 14563860617) (lf 14563860617)) (node (lf 1581241) (lf 125358956036180) (lf 1581241) (lf 1581241)) (node (lf 9371954918371161129118) (lf 1130525565817438282) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3424565)) (node (node (lf 8117414155484147122316) (lf 15302230068) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 7121298999747529801888) (lf 134702523547656) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 8121032745) (lf 8191020978444014092300) (lf 8121032745) (lf 8121032745)) (lf 3408241))) (node (node (node (lf 40134925950981) (lf 13690912779) (lf 40134925950981) (lf 40134925950981)) (node (lf 10847144907794593103878) (lf 136354743648308) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912724082829) (lf 1130514567479771162) (lf 114912724082829) (lf 114912724082829)) (node (lf 141303956300009) (lf 1044936279626416164) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 5436088337) (lf 7379562406379015110684) (lf 5436088337) (lf 5436088337)) (node (lf 12819226791) (lf 1117004871196672072) (lf 12819226791) (lf 12819226791)) (node (lf 16711885001) (lf 1130517867088445482) (lf 16711885001) (lf 16711885001)) (lf 3178765)) (node (node (lf 972878685320413320) (lf 12482723880) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 9224227824150620029098) (lf 125359358738518) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 141302345441489) (lf 1103512766159634536) (lf 141302345441489) (lf 141302345441489)) (lf 3408193)) (node (node (lf 14966595743) (lf 1035933478955040832) (lf 14966595743) (lf 14966595743)) (node (lf 14161633475) (lf 1103463281961631756) (lf 14161633475) (lf 14161633475)) (node (lf 8523735119) (lf 828750302298767380) (lf 8523735119) (lf 8523735119)) (lf 3416479)))) (node (node (node (node (lf 548871) (lf 11543052299) (lf 548871) (lf 548871)) (node (lf 15100813471) (lf 14631141466) (lf 15100813471) (lf 15100813471)) (node (lf 15503843529) (lf 134704671064076) (lf 15503843529) (lf 15503843529)) (node (lf 7047094321) (lf 936849887629803542) (lf 7047094321) (lf 7047094321))) (node (node (lf 1155085) (lf 14630871130) (lf 1155085) (lf 1155085)) (node (lf 10994520702000933650442) (lf 1144026468021420090) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14966989007) (lf 1103509462792863776) (lf 14966989007) (lf 14966989007)) (node (lf 2105533) (lf 936849889374634032) (lf 2105533) (lf 2105533))) (node (node (lf 10403111059) (lf 981870486714236956) (lf 10403111059) (lf 10403111059)) (node (lf 1532083) (lf 126457259802696) (lf 1532083) (lf 1532083)) (node (lf 15101305051) (lf 1130531061630828592) (lf 15101305051) (lf 15101305051)) (lf 3277083)) (node (node (lf 8043618172539944263818) (lf 123151745450024) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 11732696719070832476190) (lf 1144039664711090272) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 128108474179749) (lf 828759097586614280) (lf 128108474179749) (lf 128108474179749)) (lf 3375445))) (node (node (node (lf 1597603) (lf 5637570571) (lf 1597603) (lf 1597603)) (node (lf 6644080675) (lf 1144019866924613684) (lf 6644080675) (lf 6644080675)) (node (lf 13490495625) (lf 134704671129620) (lf 13490495625) (lf 13490495625)) (node (lf 2023603) (lf 7674611231267590848538) (lf 2023603) (lf 2023603))) (node (node (lf 253969) (lf 900805692213231644) (lf 253969) (lf 253969)) (node (lf 103915460059277) (lf 136351925076026) (lf 103915460059277) (lf 103915460059277)) (node (lf 123709085573321) (lf 134704671260708) (lf 123709085573321) (lf 123709085573321)) (node (lf 9445881521099734106302) (lf 999906881764573252) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10256777031044682629126) (lf 1117018062383415324) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 16577405095) (lf 1117015866581385312) (lf 16577405095) (lf 16577405095)) (node (lf 69825364418591) (lf 1130517868430622782) (lf 69825364418591) (lf 69825364418591)) (lf 3260711)) (node (node (lf 121506572230805) (lf 15033172008) (lf 121506572230805) (lf 121506572230805)) (node (lf 35738356162593) (lf 1130485978969063432) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407143526567) (lf 5682263784414951669772) (lf 131407143526567) (lf 131407143526567)) (lf 3375457))) (node (node (node (lf 13221568645) (lf 12482723847) (lf 13221568645) (lf 13221568645)) (node (lf 125905692565667) (lf 123151745466420) (lf 125905692565667) (lf 125905692565667)) (node (lf 12175256455500754599946) (lf 1130517865746268182) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7986798679) (lf 999917875270238240) (lf 7986798679) (lf 7986798679))) (node (node (lf 1695903) (lf 1035922482765021212) (lf 1695903) (lf 1695903)) (node (lf 4228243499) (lf 119859653066816) (lf 4228243499) (lf 4228243499)) (node (lf 14698569875) (lf 1130525563401519142) (lf 14698569875) (lf 14698569875)) (node (lf 3293443) (lf 972891881875308612) (lf 3293443) (lf 3293443))) (node (node (lf 14563942549) (lf 139649520484392) (lf 14563942549) (lf 14563942549)) (node (lf 1531963) (lf 15033172052) (lf 1531963) (lf 1531963)) (node (lf 53332689952801) (lf 134704671621200) (lf 53332689952801) (lf 53332689952801)) (lf 3359035)) (node (node (lf 2214846487) (lf 864793394579767354) (lf 2214846487) (lf 2214846487)) (node (lf 9445602264933327044768) (lf 1130511267736879112) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 128108608659657) (lf 6272586616372495335436) (lf 128108608659657) (lf 128108608659657)) (lf 3359091))) (node (node (node (lf 79791760605864921497911300) (lf 1671179) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 126455515504802) (lf 17046683700) (lf 126455515504802) (lf 126455515504802)) (node (lf 121510062301325) (lf 1130534358689366042) (lf 121510062301325) (lf 121510062301325)) (node (lf 141303956185273) (lf 8560081975002093977638) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 11879456909) (lf 918844285615931420) (lf 11879456909) (lf 11879456909)) (node (lf 1450033) (lf 13422461000) (lf 1450033) (lf 1450033)) (node (lf 1558297154224275530) (lf 1130525563669954602) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3326221)) (node (node (lf 50031738740763) (lf 125357210992680) (lf 50031738740763) (lf 50031738740763)) (node (lf 9224227823600260169882) (lf 15435874390) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8302034753247350751392) (lf 7674476113383164837896) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3547567)) (node (node (lf 12819095703) (lf 1035937877001551944) (lf 12819095703) (lf 12819095703)) (node (lf 1459205866317692932) (lf 1103469879031496716) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 140203773452463) (lf 855785094202769428) (lf 140203773452463) (lf 140203773452463)) (lf 3441023)))) (node (node (node (node (lf 548883) (lf 1138728) (lf 548883) (lf 548883)) (node (lf 15100813469) (lf 1867948) (lf 15100813469) (lf 15100813469)) (node (lf 15436677314) (lf 1130534357749841932) (lf 15436677314) (lf 15436677314)) (node (lf 811091) (lf 972885281718435862) (lf 811091) (lf 811091))) (node (node (lf 112709673787525) (lf 15033171979) (lf 112709673787525) (lf 112709673787525)) (node (lf 102816082665643) (lf 12482936890) (lf 102816082665643) (lf 102816082665643)) (node (lf 16040714443) (lf 1130494776941264932) (lf 16040714443) (lf 16040714443)) (node (lf 1153058959936684220) (lf 972885283463266352) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 14161240211) (lf 1144000075715493916) (lf 14161240211) (lf 14161240211)) (node (lf 12550824083) (lf 126457528238164) (lf 12550824083) (lf 12550824083)) (node (lf 15101304989) (lf 134703329247300) (lf 15101304989) (lf 15101304989)) (lf 3440925)) (node (node (lf 18143888236565) (lf 136347495596072) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953575583) (lf 139653010145376) (lf 12953575583) (lf 12953575583)) (node (lf 1099004218327990436) (lf 909828288926007304) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3490133))) (node (node (node (lf 1409359877) (lf 425991) (lf 1409359877) (lf 1409359877)) (node (lf 12013838499) (lf 13422362676) (lf 12013838499) (lf 12013838499)) (node (lf 15638143177) (lf 1130534358286712852) (lf 15638143177) (lf 15638143177)) (node (lf 1859795) (lf 909828290133966874) (lf 1859795) (lf 1859795))) (node (node (lf 385055) (lf 1008892084880736284) (lf 385055) (lf 385055)) (node (lf 103915460010125) (lf 8486403099391829803072) (lf 103915460010125) (lf 103915460010125)) (node (lf 123709085524113) (lf 1130534359360454692) (lf 123709085524113) (lf 123709085524113)) (node (lf 17249067233) (lf 118761215950928) (lf 17249067233) (lf 17249067233))) (node (node (lf 10805764245) (lf 136349911810076) (lf 10805764245) (lf 10805764245)) (node (lf 16577454231) (lf 16644669560) (lf 16577454231) (lf 16577454231)) (node (lf 123710025195679) (lf 1103509464806129726) (lf 123710025195679) (lf 123710025195679)) (lf 3195179)) (node (node (lf 103914654638221) (lf 139653278580776) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115691389105) (lf 1103472077786349576) (lf 106115691389105) (lf 106115691389105)) (node (lf 16040911015) (lf 6272559594774731063308) (lf 16040911015) (lf 16040911015)) (lf 3514795))) (node (node (node (lf 11074183301) (lf 1144016569262653498) (lf 11074183301) (lf 11074183301)) (node (lf 1026915284114751620) (lf 1008926169741606964) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 113813212455107) (lf 1130534358420930582) (lf 113813212455107) (lf 113813212455107)) (node (lf 17114783975) (lf 8560036937906308562980) (lf 17114783975) (lf 17114783975))) (node (node (lf 1140957193) (lf 900805692213329948) (lf 1140957193) (lf 1140957193)) (node (lf 7449600047) (lf 126456722931776) (lf 7449600047) (lf 7449600047)) (node (lf 186922681647124) (lf 1130534359494672422) (lf 186922681647124) (lf 186922681647124)) (node (lf 3514795) (lf 1044953874362597450) (lf 3514795) (lf 3514795))) (node (node (lf 12416458889) (lf 126450682724392) (lf 12416458889) (lf 12416458889)) (node (lf 1414164371814629402) (lf 15435874388) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 193520556703776) (lf 1130534362313244752) (lf 193520556703776) (lf 193520556703776)) (lf 3522875)) (node (node (lf 4228112411) (lf 12483657786) (lf 4228112411) (lf 4228112411)) (node (lf 6644342851) (lf 134704671031304) (lf 6644342851) (lf 6644342851)) (node (lf 128108541542600) (lf 828755799320117260) (lf 128108541542600) (lf 128108541542600)) (lf 3408249))) (node (node (node (lf 13490004101) (lf 1138772) (lf 13490004101) (lf 13490004101)) (node (lf 26940786663433) (lf 8043645209526441345082) (lf 26940786663433) (lf 26940786663433)) (node (lf 990906280989769868) (lf 1130496975696117792) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 9445854497302812360888) (lf 936849888703545382) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14026940553) (lf 8486403079600620503068) (lf 14026940553) (lf 14026940553)) (node (lf 4362477609) (lf 13422477384) (lf 4362477609) (lf 4362477609)) (node (lf 12765570287405265141786) (lf 134702523875376) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3260687)) (node (node (lf 85232590957989897477251082) (lf 109956800512040) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953559213) (lf 1026943874973302874) (lf 12953559213) (lf 12953559213)) (node (lf 9445746396616225063072) (lf 828750301493461000) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3457353)) (node (node (lf 1318945) (lf 15302492332) (lf 1318945) (lf 1318945)) (node (lf 125907840344261) (lf 1103473177566429196) (lf 125907840344261) (lf 125907840344261)) (node (lf 139654017433774) (lf 972891878654083092) (lf 139654017433774) (lf 139654017433774)) (lf 837755296490422283)))) (node (node (node (node (lf 1204357) (lf 123156845821963) (lf 1204357) (lf 1204357)) (node (lf 12953329809) (lf 16644407416) (lf 12953329809) (lf 12953329809)) (node (lf 57729796874309) (lf 1103473178103300116) (lf 57729796874309) (lf 57729796874309)) (node (lf 2023669) (lf 8560226081394077073430) (lf 2023669) (lf 2023669))) (node (node (lf 95118293049477) (lf 1867787) (lf 95118293049477) (lf 95118293049477)) (node (lf 783720904639398026) (lf 1026940574290886714) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1712209) (lf 134702523777060) (lf 1712209) (lf 1712209)) (node (lf 1720444884563640382) (lf 8781695110963702595632) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 46732801187861) (lf 119857237147676) (lf 46732801187861) (lf 46732801187861)) (node (lf 1387137825643986964) (lf 123158993305686) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 69825498701915) (lf 16443441336) (lf 69825498701915) (lf 69825498701915)) (lf 3211553)) (node (node (lf 1279039888305635348) (lf 126450683002920) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12819325087) (lf 16644866168) (lf 12819325087) (lf 12819325087)) (node (lf 13208400242012188368994) (lf 1044936277747367944) (lf 13208400242012188368994) (lf 13208400242012188368994)) (lf 3424599))) (node (node (node (lf 2483134469) (lf 139646432870411) (lf 2483134469) (lf 2483134469)) (node (lf 15235080355) (lf 15302492212) (lf 15235080355) (lf 15235080355)) (node (lf 128107668906181) (lf 1130493676490096662) (lf 128107668906181) (lf 128107668906181)) (node (lf 2040053) (lf 8191210137324945391642) (lf 2040053) (lf 2040053))) (node (node (lf 1187979) (lf 1144000075715117084) (lf 1187979) (lf 1187979)) (node (lf 846771849111306380) (lf 1035940077366984768) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1008921229322158224) (lf 134702523793446) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 17248821441) (lf 122060287705182) (lf 17248821441) (lf 17248821441))) (node (node (lf 10805764233) (lf 13691617320) (lf 10805764233) (lf 10805764233)) (node (lf 1107989974287270038) (lf 15301525588) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 140202699612319) (lf 1103509465208782916) (lf 140202699612319) (lf 140202699612319)) (lf 3178801)) (node (node (lf 6936696433977169445004) (lf 17046683688) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115557105825) (lf 1103475376321282056) (lf 106115557105825) (lf 106115557105825)) (node (lf 8121032807) (lf 7231790286609372577804) (lf 8121032807) (lf 8121032807)) (lf 3457383))) (node (node (node (lf 73735) (lf 1008911876090232843) (lf 73735) (lf 73735)) (node (lf 10846892702916925472774) (lf 1144034160575987764) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 927853687049044106) (lf 1130496975293464602) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 206716307161192) (lf 8560081973902582349860) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 2214731785) (lf 7379535384781250838556) (lf 2214731785) (lf 2214731785)) (node (lf 16040468655) (lf 112163608494152) (lf 16040468655) (lf 16040468655)) (node (lf 12618104422856248672278) (lf 1130507971483648042) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3227913) (lf 8781695136252470034526) (lf 3227913) (lf 3227913))) (node (node (lf 828750302433935496) (lf 102260219002920) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 105016045559963) (lf 1008926169741606998) (lf 105016045559963) (lf 105016045559963)) (node (lf 141302345490649) (lf 134706148081774) (lf 141302345490649) (lf 141302345490649)) (lf 3277119)) (node (node (lf 6375858207) (lf 105564659695680) (lf 6375858207) (lf 6375858207)) (node (lf 15235326147) (lf 1103509461182251016) (lf 15235326147) (lf 15235326147)) (node (lf 1957999) (lf 999917873928060940) (lf 1957999) (lf 1957999)) (lf 3506553))) (node (node (node (lf 106507) (lf 123151745466379) (lf 106507) (lf 106507)) (node (lf 57727649128485) (lf 900822185693216826) (lf 57727649128485) (lf 57727649128485)) (node (lf 5436465227) (lf 1103486373048336416) (lf 5436465227) (lf 5436465227)) (node (lf 2089211) (lf 1071957877524906022) (lf 2089211) (lf 2089211))) (node (node (lf 7674638256168252833928) (lf 1035940074951065628) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 864788446912544912) (lf 119860189937736) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 122610245066907) (lf 1103489672657010736) (lf 122610245066907) (lf 122610245066907)) (lf 3162391)) (node (node (lf 120407194837147) (lf 1117002666804314152) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564735) (lf 9371954915616207143002) (lf 1564735) (lf 1564735)) (node (lf 15504023779) (lf 828752500516749320) (lf 15504023779) (lf 15504023779)) (lf 3260747)) (node (node (lf 10625612834976808796176) (lf 1409108) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1026932878649893058) (lf 1130500272888872972) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 909393) (lf 7010456384819777716246) (lf 909393) (lf 909393)) (lf 85767678558219))))) (node (node (node (node (node (lf 286725) (lf 10469212171) (lf 286725) (lf 286725)) (node (lf 106113677910173) (lf 1409110) (lf 106113677910173) (lf 106113677910173)) (node (lf 1026932878649892996) (lf 1130514566540247052) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 860241) (lf 972874286601994262) (lf 860241) (lf 860241))) (node (node (lf 1269899) (lf 125358956036107) (lf 1269899) (lf 1269899)) (node (lf 10920940892388331929608) (lf 112162668970042) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 7449862223) (lf 134704671227936) (lf 7449862223) (lf 7449862223)) (node (lf 2056381) (lf 909828291207708714) (lf 2056381) (lf 2056381))) (node (node (lf 10403094675) (lf 1035913683047972892) (lf 10403094675) (lf 10403094675)) (node (lf 1466419) (lf 1035953272043389000) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029609626) (lf 138003206242352) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3162395)) (node (node (lf 120409073868947) (lf 1671208) (lf 120409073868947) (lf 120409073868947)) (node (lf 11732417495893935505438) (lf 9372063002007264231514) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 128108474425541) (lf 972868788104249352) (lf 128108474425541) (lf 128108474425541)) (lf 3244369))) (node (node (node (lf 1597579) (lf 1409163) (lf 1597579) (lf 1597579)) (node (lf 1335331) (lf 900825483422728244) (lf 1335331) (lf 1335331)) (node (lf 14027399365) (lf 138001058529300) (lf 14027399365) (lf 14027399365)) (node (lf 2056439) (lf 828750302701420570) (lf 2056439) (lf 2056439))) (node (node (lf 7526974222789667537028) (lf 1144050653250650123) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 103915728511147) (lf 9371954898024021098554) (lf 103915728511147) (lf 103915728511147)) (node (lf 12396644407632502259728) (lf 1130514568150859812) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 140204310388959) (lf 909834889216999492) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 85771907383428) (lf 123155772080156) (lf 85771907383428) (lf 85771907383428)) (node (lf 12819308711) (lf 1117012568046501978) (lf 12819308711) (lf 12819308711)) (node (lf 69825364451407) (lf 138004682702958) (lf 69825364451407) (lf 69825364451407)) (lf 3162407)) (node (node (lf 88521223397517) (lf 1144034160575987752) (lf 88521223397517) (lf 88521223397517)) (node (lf 17114325151) (lf 1130480481410842632) (lf 17114325151) (lf 17114325151)) (node (lf 16577798375) (lf 1044953869933412360) (lf 16577798375) (lf 16577798375)) (lf 3539291))) (node (node (node (lf 9463472261) (lf 981886979388424203) (lf 9463472261) (lf 9463472261)) (node (lf 29139809902627) (lf 688180) (lf 29139809902627) (lf 29139809902627)) (node (lf 128107668906121) (lf 1103486372377247766) (lf 128107668906121) (lf 128107668906121)) (node (lf 8121147479) (lf 936849888300892192) (lf 8121147479) (lf 8121147479))) (node (node (lf 1433739) (lf 94568469676060) (lf 1433739) (lf 1433739)) (node (lf 4228259887) (lf 12885606464) (lf 4228259887) (lf 4228259887)) (node (lf 5704933443) (lf 1130517866820010022) (lf 5704933443) (lf 5704933443)) (node (lf 3227907) (lf 1071984267011932264) (lf 3227907) (lf 3227907))) (node (node (lf 14564139159) (lf 15302230056) (lf 14564139159) (lf 14564139159)) (node (lf 16711688377) (lf 1035947767908483156) (lf 16711688377) (lf 16711688377)) (node (lf 1144037465621381278) (lf 1103509465611436106) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3473717)) (node (node (lf 8117414157133615890572) (lf 126455380754484) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 9445602264933595545776) (lf 138001058430984) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7047028777) (lf 8559955859918876213260) (lf 7047028777) (lf 7047028777)) (lf 3457393))) (node (node (node (lf 40134926016521) (lf 119860458373131) (lf 40134926016521) (lf 40134926016521)) (node (lf 11745419427) (lf 139653278580788) (lf 11745419427) (lf 11745419427)) (node (lf 112713566560397) (lf 1130517866014703642) (lf 112713566560397) (lf 112713566560397)) (node (lf 141303956299993) (lf 8781695104366632828964) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 5436219409) (lf 8043645193033766928412) (lf 5436219409) (lf 5436219409)) (node (lf 16040452263) (lf 1144026468960944200) (lf 16040452263) (lf 16040452263)) (node (lf 136354476007624) (lf 134704671309866) (lf 136354476007624) (lf 136354476007624)) (lf 3195149)) (node (node (lf 1269787) (lf 1144016568389681192) (lf 1269787) (lf 1269787)) (node (lf 9224227824150620029082) (lf 15033172054) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123709622460577) (lf 1130534363923857512) (lf 123709622460577) (lf 123709622460577)) (lf 3440961)) (node (node (lf 10671579287) (lf 12886310976) (lf 10671579287) (lf 10671579287)) (node (lf 15235375299) (lf 1130484879725854732) (lf 15235375299) (lf 15235375299)) (node (lf 69826438291535) (lf 828753600833699860) (lf 69826438291535) (lf 69826438291535)) (lf 3359103)))) (node (node (node (node (lf 155659) (lf 102263909990440) (lf 155659) (lf 155659)) (node (lf 123708011454623) (lf 1117012565899018330) (lf 123708011454623) (lf 123708011454623)) (node (lf 15503843523) (lf 1103503963892465676) (lf 15503843523) (lf 15503843523)) (node (lf 1657385142991847472) (lf 999900282413105174) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 9887580933094851559428) (lf 1117012562409111563) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1342097980609806346) (lf 102260353433658) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 16040730831) (lf 1130531060557086752) (lf 16040730831) (lf 16040730831)) (node (lf 2007261) (lf 118759605272624) (lf 2007261) (lf 2007261))) (node (node (lf 12013723795) (lf 1008892084881113116) (lf 12013723795) (lf 12013723795)) (node (lf 1466531) (lf 136352864600136) (lf 1466531) (lf 1466531)) (node (lf 14832853197) (lf 1103512762401538096) (lf 14832853197) (lf 14832853197)) (lf 3326235)) (node (node (lf 8043618171440365453450) (lf 15301509160) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953575611) (lf 126458870415456) (lf 12953575611) (lf 12953575611)) (node (lf 1099005867797004484) (lf 972874285662470152) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3391829))) (node (node (node (lf 873787397950750852) (lf 5771788299) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 2886000675) (lf 112163608395828) (lf 2886000675) (lf 2886000675)) (node (lf 14564335817) (lf 1103509461987557396) (lf 14564335817) (lf 14564335817)) (node (lf 2056419) (lf 972870988335497242) (lf 2056419) (lf 2056419))) (node (node (lf 385041) (lf 85767544438812) (lf 385041) (lf 385041)) (node (lf 103915728511141) (lf 139650460008506) (lf 103915728511141) (lf 103915728511141)) (node (lf 123709085556937) (lf 1130525563267301412) (lf 123709085556937) (lf 123709085556937)) (node (lf 9445881521099733975230) (lf 1044942878038360132) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10256777031044682629126) (lf 1144039660147687452) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 16577405079) (lf 1867980) (lf 16577405079) (lf 16577405079)) (node (lf 105785658228184424664121374) (lf 134704671473726) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3309863)) (node (node (lf 103914386186381) (lf 126459138850856) (lf 103914386186381) (lf 103914386186381)) (node (lf 175926223028272) (lf 1130488177992351752) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504007335) (lf 5903624713299868942348) (lf 15504007335) (lf 15504007335)) (lf 3408225))) (node (node (node (lf 10000375941) (lf 12482723851) (lf 10000375941) (lf 10000375941)) (node (lf 125905692565637) (lf 15301525556) (lf 125905692565637) (lf 125905692565637)) (node (lf 1486230763019452426) (lf 138003206029334) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 17114800375) (lf 1044953871544025120) (lf 17114800375) (lf 17114800375))) (node (node (lf 1695919) (lf 11544002588) (lf 1695919) (lf 1695919)) (node (lf 7449468971) (lf 9371927879724791709760) (lf 7449468971) (lf 7449468971)) (node (lf 119860928987282) (lf 1103509463195516966) (lf 119860928987282) (lf 119860928987282)) (node (lf 3318163) (lf 1044953873959944260) (lf 3318163) (lf 3318163))) (node (node (lf 12416360585) (lf 109955995041832) (lf 12416360585) (lf 12416360585)) (node (lf 34638576050203) (lf 1867860) (lf 34638576050203) (lf 34638576050203)) (node (lf 193520556818512) (lf 1130525566220091472) (lf 193520556818512) (lf 193520556818512)) (lf 3391803)) (node (node (lf 4228128799) (lf 900822191598796858) (lf 4228128799) (lf 4228128799)) (node (lf 9445602263833815416992) (lf 1130514566271811592) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 136904835915977) (lf 828747003226963980) (lf 136904835915977) (lf 136904835915977)) (lf 3391859))) (node (node (node (lf 9740205152082650513412) (lf 5772050443) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 26940786663461) (lf 7379562422871689527354) (lf 26940786663461) (lf 26940786663461)) (node (lf 121509793800333) (lf 1103472079396962336) (lf 121509793800333) (lf 121509793800333)) (node (lf 141303956054201) (lf 855785095410728998) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14026940557) (lf 900805693018800156) (lf 14026940557) (lf 14026940557)) (node (lf 35737416622121) (lf 1117002666804412488) (lf 35737416622121) (lf 35737416622121)) (node (lf 1558297154224275482) (lf 1103509463463952426) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3162383)) (node (node (lf 50031738707987) (lf 1035933474257109032) (lf 50031738707987) (lf 50031738707987)) (node (lf 12953559227) (lf 1144040757645852758) (lf 12953559227) (lf 12953559227)) (node (lf 9445746397716005191840) (lf 828744803935240200) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3195205)) (node (node (lf 14966579351) (lf 13423181896) (lf 14966579351) (lf 14966579351)) (node (lf 112713432342723) (lf 1130491476795719692) (lf 112713432342723) (lf 112713432342723)) (node (lf 139654017630414) (lf 936849887495585812) (lf 139654017630414) (lf 139654017630414)) (lf 3506559)))) (node (node (node (node (lf 548899) (lf 102266124582923) (lf 548899) (lf 548899)) (node (lf 106113677893777) (lf 136354744074360) (lf 106113677893777) (lf 106113677893777)) (node (lf 15436726472) (lf 1130488178797658132) (lf 15436726472) (lf 15436726472)) (node (lf 811059) (lf 8560172038198548529174) (lf 811059) (lf 811059))) (node (node (lf 95118293082253) (lf 1117015860944044039) (lf 95118293082253) (lf 95118293082253)) (node (lf 102815948431523) (lf 1144016568389894202) (lf 102815948431523) (lf 102815948431523)) (node (lf 1827023) (lf 1130496975964553252) (lf 1827023) (lf 1827023)) (node (lf 2089087) (lf 972891880533131312) (lf 2089087) (lf 2089087))) (node (node (lf 7748434236364146507923) (lf 8265123215508996046876) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 29140480991253) (lf 1671252) (lf 29140480991253) (lf 29140480991253)) (node (lf 14832738461) (lf 138002266783818) (lf 14832738461) (lf 14832738461)) (lf 3490077)) (node (node (lf 18143888236557) (lf 139646433132584) (lf 18143888236557) (lf 18143888236557)) (node (lf 17114341567) (lf 9372063005305799114848) (lf 17114341567) (lf 17114341567)) (node (lf 1099005867796758692) (lf 936849886690279432) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3539285))) (node (node (node (lf 2483101701) (lf 425995) (lf 2483101701) (lf 2483101701)) (node (lf 15235063971) (lf 1117002666804314164) (lf 15235063971) (lf 15235063971)) (node (lf 14564270217) (lf 1130488178931875862) (lf 14564270217) (lf 14564270217)) (node (lf 1859763) (lf 936849887898239002) (lf 1859763) (lf 1859763))) (node (node (lf 647199) (lf 125354794876956) (lf 647199) (lf 647199)) (node (lf 846773498580123812) (lf 109964048269376) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1008921229322191048) (lf 1130496976098770982) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 17249067201) (lf 999913478834339920) (lf 17249067201) (lf 17249067201))) (node (node (lf 10134659209) (lf 139648446742556) (lf 10134659209) (lf 10134659209)) (node (lf 16577257623) (lf 17047322750) (lf 16577257623) (lf 16577257623)) (node (lf 140202833862863) (lf 1130531062570352702) (lf 140202833862863) (lf 140202833862863)) (lf 3244331)) (node (node (lf 121506840682637) (lf 15435874344) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115691389089) (lf 1130493675550572552) (lf 106115691389089) (lf 106115691389089)) (node (lf 16577781927) (lf 6493920523659648335884) (lf 16577781927) (lf 16577781927)) (lf 3539297))) (node (node (node (lf 13221666949) (lf 900825483422728203) (lf 13221666949) (lf 13221666949)) (node (lf 125355399856260) (lf 125358956036148) (lf 125355399856260) (lf 125355399856260)) (node (lf 120410416455883) (lf 1130491477735243802) (lf 120410416455883) (lf 120410416455883)) (node (lf 2089207) (lf 8781397866791225835556) (lf 2089207) (lf 2089207))) (node (node (lf 2214731789) (lf 981870486713958428) (lf 2214731789) (lf 2214731789)) (node (lf 11879702699) (lf 9150620994035402981440) (lf 11879702699) (lf 11879702699)) (node (lf 1531270608053633044) (lf 1103478677137915946) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3383707) (lf 1044953874765250640) (lf 3383707) (lf 3383707))) (node (node (lf 14563942537) (lf 426024) (lf 14563942537) (lf 14563942537)) (node (lf 1414164371814563866) (lf 1144040757645852756) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 123710025212121) (lf 134705074339934) (lf 123710025212121) (lf 123710025212121)) (lf 3162431)) (node (node (lf 6375596059) (lf 900825490133680192) (lf 6375596059) (lf 6375596059)) (node (lf 1614019) (lf 138003205914632) (lf 1614019) (lf 1614019)) (node (lf 1117020816129425608) (lf 7674638245168773726220) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3424633))) (node (node (node (lf 13490069641) (lf 136347495596043) (lf 13490069641) (lf 13490069641)) (node (lf 57727649128487) (lf 105565599039546) (lf 57727649128487) (lf 57727649128487)) (node (lf 990904631520952460) (lf 1130500274231050272) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9445854497302812229816) (lf 118759605190694) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 11879587985) (lf 109961632350236) (lf 11879587985) (lf 11879587985)) (node (lf 11215908654132681310224) (lf 1144024264971305032) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 122610379350171) (lf 138001058758704) (lf 122610379350171) (lf 122610379350171)) (lf 3293455)) (node (node (lf 85232590957989897410068490) (lf 125357747929128) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953559197) (lf 8486511200076538052698) (lf 12953559197) (lf 12953559197)) (node (lf 1859683) (lf 7674566185375712411656) (lf 1859683) (lf 1859683)) (lf 3162443)) (node (node (lf 53330676293663) (lf 1671340) (lf 53330676293663) (lf 53330676293663)) (node (lf 112713432342661) (lf 1130494775330652172) (lf 112713432342661) (lf 112713432342661)) (node (lf 1144045712428351662) (lf 999917874464931860) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 864776894657298443)))) (node (node (node (node (lf 1335429) (lf 15302230023) (lf 1335429) (lf 1335429)) (node (lf 15100813457) (lf 17047060606) (lf 15100813457) (lf 15100813457)) (node (lf 44535120437257) (lf 1103475377126588436) (lf 44535120437257) (lf 44535120437257)) (node (lf 2056437) (lf 1044953870872936470) (lf 2056437) (lf 2056437))) (node (node (lf 112710479093893) (lf 15435874315) (lf 112710479093893) (lf 112710479093893)) (node (lf 837765199746654346) (lf 119859250413626) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 53331750412361) (lf 138001058660388) (lf 53331750412361) (lf 53331750412361)) (node (lf 1720444884563509310) (lf 882809992917844030) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 46732801122309) (lf 9150566931048665137180) (lf 46732801122309) (lf 46732801122309)) (node (lf 169328347742228) (lf 15302492246) (lf 169328347742228) (lf 169328347742228)) (node (lf 69825498701911) (lf 16846094520) (lf 69825498701911) (lf 69825498701911)) (lf 3244321)) (node (node (lf 1279039888305635340) (lf 704552) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 17114325179) (lf 17047519358) (lf 17114325179) (lf 17114325179)) (node (lf 15638257891) (lf 1071957875511640072) (lf 15638257891) (lf 15638257891)) (lf 3490135))) (node (node (node (lf 4630618117) (lf 864793387331960843) (lf 4630618117) (lf 4630618117)) (node (lf 12013887651) (lf 126457528238132) (lf 12013887651) (lf 12013887651)) (node (lf 128106595131529) (lf 1130494776001740822) (lf 128106595131529) (lf 128106595131529)) (node (lf 2007269) (lf 999917874867585050) (lf 2007269) (lf 2007269))) (node (node (lf 1302673) (lf 864785696924631068) (lf 1302673) (lf 1302673)) (node (lf 846773498580074636) (lf 13691781184) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1008921229187940496) (lf 138001058676774) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1157564758855778496) (lf 127557845844072) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 12416458903) (lf 11543412776) (lf 12416458903) (lf 12416458903)) (node (lf 1107986675349635222) (lf 704596) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1144037465621479630) (lf 1130534361507938372) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3244337)) (node (node (lf 8117288054694580748428) (lf 109962706092084) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115288670369) (lf 1130496974085505032) (lf 106115288670369) (lf 106115288670369)) (node (lf 7047274569) (lf 7453151215494289850380) (lf 7047274569) (lf 7047274569)) (lf 3285391))) (node (node (node (lf 188423) (lf 12885426187) (lf 188423) (lf 188423)) (node (lf 88859811084653856798556166) (lf 15033172020) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 981897982156300426) (lf 1130500273828397082) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 206716307161192) (lf 882806693040783396) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 3288473609) (lf 918836589034422300) (lf 3288473609) (lf 3288473609)) (node (lf 11745452199) (lf 981896882375311432) (lf 11745452199) (lf 11745452199)) (node (lf 1540295949585891350) (lf 1130511270018580522) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 3260681)) (node (node (lf 972865490509791368) (lf 981886979388424232) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 105015911276715) (lf 125358956036182) (lf 105015911276715) (lf 105015911276715)) (node (lf 123710025179297) (lf 138004682965102) (lf 123710025179297) (lf 123710025179297)) (lf 3309887)) (node (node (lf 10805829787) (lf 981890283426496576) (lf 10805829787) (lf 10805829787)) (node (lf 1663171) (lf 1130531058946473992) (lf 1663171) (lf 1663171)) (node (lf 8523735143) (lf 1044953870201847820) (lf 8523735143) (lf 8523735143)) (lf 3539321))) (node (node (node (lf 221195) (lf 704523) (lf 221195) (lf 221195)) (node (lf 57727112224777) (lf 8043681238323460374586) (lf 57727112224777) (lf 57727112224777)) (node (lf 6376005711) (lf 1130507970812559392) (lf 6376005711) (lf 6376005711)) (node (lf 2056411) (lf 972885282792177702) (lf 2056411) (lf 2056411))) (node (node (lf 1204243) (lf 13691486236) (lf 1204243) (lf 1204243)) (node (lf 105564995961004) (lf 9371927884122838220872) (lf 105564995961004) (lf 105564995961004)) (node (lf 122610245001371) (lf 1130514568956166192) (lf 122610245001371) (lf 122610245001371)) (lf 3211543)) (node (node (lf 102814874558611) (lf 119860458373160) (lf 102814874558611) (lf 102814874558611)) (node (lf 35738356244527) (lf 15302606938) (lf 35738356244527) (lf 35738356244527)) (node (lf 15369789635) (lf 8560027915313891016712) (lf 15369789635) (lf 15369789635)) (lf 3293515)) (node (node (lf 10625756950164884652048) (lf 136350985551956) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 918844288368394372) (lf 134702523580428) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 909361) (lf 8191048005539336503318) (lf 909361) (lf 909361)) (lf 85771235803164))))))
set_option maxRecDepth 524288 in
private def p33586 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x34423d80ba9fd71f1c7de82a919e60b2c040806103e2358c7d180bb0de61b243958fae9f8b33543e38fbd1f8e34441548cf3059630d47ef8c91196a08a40428fe101ca35547f581ed03d23154636810500c23f12365c6cb0e0604aa7f5c2db1f9b122c0684fc7986a32d466a82291f7a02143e386870d020bb415b82e1054600a47e48c6d00fe3f1c7df80e319223f446934fc785c23ef40428fe108f63e8c06881f11ac53efe16280611f0f3edc05d4c359f7a1f1c15582b119e6344404082c31f0e07240f881ed03d2078c6b18c5518da32447d1805f01c602ec37986c90e563e2466a8faf01c609d45f18d27186a3f327c8cfbf0e4d30d60aa814f1922065461a4f879f7a1f1c1588d111f8e2f8c7c382751f1233527c3cfbd1f0e32440d38c6d1f8e2f8c02e87c7056234441558cf305863fac36086fd0e4e3ebc66a833318aa3e447f7c1d302553fae7de87c7056234447e38be301be01747c38c91055633cc16186810cfa18cc31386d90e7a01a47f582f7006a0eac61a83a902960b9419f41a7834e3f5a7f5c05d026a01a401a8c349f8f3e1c64881551a4d3e1e7c38be31a4e056c6af4f879fd60b9466a8fbd0f8e0ac46888275055633cc11782c31f8e3e1a79fc2f71e7e09727f6c7e10e4d3fae0fa8fbd0f8e0ac434386830d0219f41d48345079d3ef660a87c71fce3f7c64880d700fa1a1c3428fbd03e207b40f48d6318aa31b40e18197020a017c7d9867d02561bf437f86c10d8a1c6c38481ff02e6147449b4fbd8f8e3f9c16d86810cfa3ef41d44fe98fc61c227f3c6870d020aec15f808905c23f8a7f0c7c70d0e1a0433e80bd017e03041d482fb1fc20aec7f2c2bf1fc708cc1514fe18f8e1a0405f867d01820ea417d8d110756030c05e86870d0619fc04d80ef01d603a422f8d5519220f3c5f18d4b1f660c9c02e808319aa0b1413a8fa68efb1f8c378400d82e61c2438686c50d961bc43be80bb001a11327efc1e30d0219f416d83b907513f7638687bf0ef93f6e38d81fe9f9b041402f8fcc9f6f3edc37b4f9f8d0e1a0c340867d1f3d3f660fe80bb1f521c6a7ebc6810cfe3f56043818c9f4b3e940cb808518293f4e05f82fc9fa31a0433e81e3076e0ea27e7c10501763f3637786f10de61b0436286c90e361c2438081ff02e6146c0964fcb80a20214343868501d209440528029029e07047e4c1e91f1d3f1e030825d0e4e1b0436c80df1f663f1c00280689f8f018413a8fc58256097438187bf0e593f0e09580691f831bf47dfc7e10db13ef61da8d269f771a0412cc08904b13ee6232845e9f2303fc0828f909e57022c7954fb784ba1b3e367872e9f6b1cbc05d86cf0ded3eb6340867f1f590966170829e84a7094c00f82588f8f1f1c50a4fb383921a0433f81cb039a31b462a8fb1810e3eb27d7c22f04b93e1e7c38c549f5b04340c84fab85ee02ec39e8fa98fc21bba7d3c67f01ce0bdc39e86c10dde02ec23e8fa09f4b064c0ca8197186a305402780a49f4719fc2418fa19e82352a3e3c7c70d06189c30f8fa1069219d27d0c7c71abe19c46934f9b85ca3d2e118826c8f8f3d2c7cd8a1c8da71b4c3e34f9f818203cc7cec3cf07513e6e2dd837d1dda19f450f4f999dd219727a5cd5f143a359c30f862f0b1e10a47a54f9787ae10527cac021005a09427c9c04d08753e466368f8f8d0219fc7c6c08703213e2e24b85489ddb190c7764f89864e349a7c3c3291a4d3e1606683a89f07128c2e18f509ed33da43a6423d847608f431d46d58daa1f727c0c09908f13dfe0b5819c9efb190c34f4f7b8faa3de63f287428da31f5c3688767075d3dde26184d49eeb193426d4f73819e151a7b8c6530c7a1aec1a386768daf1b5c3b14f6f8aa2130c3d88f6d8f2213527b5c74507621b443b34f698fd21d027b3c7150f231f643c847a18f421fa43884f658cfa193c3564f638f1a3d863f487a09ebf086c2ba47998fd21e627aec68106ce0da4189829c9eb71f643a24f598a2e026410c81c29eaf0904171829c9eab0ddc34a4f5385be0a723e1c7e70fd21f0a7a8c65d1e9f153c25fc7d70fb21ec225bc4b7018612fa7a6c6b30ce93d2e2e185c512753d2626184d29e8f007401583fe9e8b0d9c79e808904660b8414e4f4387be116a7a0c08b09220f7c2304f3f8e4e1f8439e436b8d020dc41b54f3d8d020daa79dc0bf018615023abc7e10ead3ce633e86b71e6f0dd434a4f358f7e1c0a799c4131e63167c2d3863a846f03240174235846a08dc31d4f2f89221042796c08b17b63cae24984609e53126c0684f278216133a792c1e50a813c8e32886789e4300ac0934f1f8a2611e278ec44500f119ee31e867a9e3718f432786769e33158424684bc9e2f19f43408aae9e2b03cc03c4f13887e01e2788c0f71e1f0efc1814f0d85ba17da22dc08b0922116a785c6830d0a15d2784cbcf09d62f6a781c08b07b23c0a783c48b084e150e1eb84128a7f150c066853e9dff122c77f443b81ea10ec03c4f0583ca158424685449e07118c244845a9e03122c21984109dff10cc25e4efd8c62188c77dc5171df30de434a4ef78a2e1a5277ac2e3053d3bce11c829a9de3144c34a4eef821604540e044ad895a12d40684eed8cbe3bae34e8ee98fa63b9e3f487e69dcb191c3304ee3822a062a770c6610c260c6276fc51b099213b2596c4a31659) (ReplayFast.packedGroup 6 0x1b16362867f0d0228344a589d504de05b434089d506fa27247b4c3091ed13ff681b8c37039630e2362c2c500c23eec194894b04ea1b140aa814b175a2efc5d58081045e04047e5c12b0e0627a63df86cb8e720a3a362c94b04ee09d41378d671f7641a43658bbf20c61b12365c94b04de09dc83489e91ace0ca416280611f76053c7e58c97187a306c040822f02021b2c2f34fcb9f763ff4040807d1f962fea7fec94b04de09dc8348d6706520b140308fbb20da31047fe812b0e061efc37a80bb090a417a836c04b02b61a140a7894b04de09dc83489e91ace0ca416280610d0e19fc340822f1f9609440e380250052063c2f387bf0e06313c835c12b020a040460b45e780c21bd439680bb0bce0992834c0d3207e039c0718c8f190a400c6385067851e419605d877d0e6927a633e894d0cfa0d1417a89e8a0c7121482446c580c2359c164808101761bc4362873520c308bc147505f8cfe3d046704fbf845e3efa82ec7d10e55416e0958c40a0b3037c06c8ba6a0af09bc13a8bb6a0ab181464250538e3e41463e886dca09319fc7a08bcea0030ca4005900d2092359c33f867d187e40040e681db18e63334782904ea01b1a0403d807f0102316c65b81e920194126071904918e540060058c3f2086017c6b3904b05923fda364c6c92001413e3028cc6a09b017c095504b8cfe12147cecf41198504be02f80bb1f3a04ba824c0df02aa2eea821c0ff020a410a823c0e701753da618c8f6906a941163f4874ca0873f2462d50418cfe3d0281fc0e301be2eca56ac67d15aa177c56d503d8c06323a81dcf7b0cbd40e60aa8bbea06f07340e98c56a06b18cc3138fd1067d40ce3f186e6a063409c6a7502f8bbe2e12816c051014940ae3f187348e671ccc395502980c24052813c4972021409604280470149408e3408aaaa0431a1c342813d203f04dc0e0501d8d0e1a14023804903893ee62448fb8a0371bcc05d5019844e0a8a80bc3291a414056117825e9f73021433f8fb8a02718cc313833ea02319fc33e8548a01f1a0403f808118be3364806cf8f05c200a41514fad8396073462f8fad1885402e33f848520133d0467f4fc7810e3eb2005c00b1fce3eec1938fc719b54006380812a9ffb03fc0828fc918b93f1e6b3832705ca1a1c34186810cfa02047fe9001079e0ea419981c903e207a47e35007820a3fda800cffd1ace002c1938fe705ca078c800500580d20014095500380963c72800c827200203443028ff0a00303e47ffc6051a353ff61938cf69ff7022c7f5c48901a1002e19382e51ace002c0e481f103da07a40f18fea9ff33e7405d4ff7801a02ea7fac7d10e013fae0428f891fe633dc7e3c2c9188a31ec630805f020a038c0958fc71f3b1c04399c7d10de5003636586f480170b947ce800d046201440428f891ace1a1c34186810cfa0ea406883ab079e0ccc0d3800b04da33dc2d4848b081a01e436082811a491b063028bd2801719fc33e800b1fd61b04782873303a6181462647338c0a319a360c6c118d6076c61b46c183a6075c628400b99ee3fcc23d800b01ce19fc7a0848b092e35046338ff51a9d002e16482f71f561cf4005805f0d823104399828e9fe701fc0408c5c87df0144128400d85ca02147c48d670d0e1a0c340867d001a0ea41d5832706663e741e780d1034e0fbc66d8c4519ee318416781d300fe11ec02f8fab01ce3fc62458d1a9fd7317c0e98c429f8b1f8437e43ef864e3fc40238fea801b003434382e5010a3e2415b8d670d0a18bc30f80bf039207c40f681e903c63ecc04082cf1fe63f141938fe1008e01e405480a50382048c01783ef0b2a2852124c24913893fce64d8c3d18b231c465780e3090e3f3c0428193032a02940278c1a9f8b359c17280851f123ecc167808103c607a40f681f1039202fc34382b70cfe3f1463b8c5f188634242438ff31786011c05480a503263f3c0728d0308ca33fc7fac4eb13493f3e02f8fce9fe7017c01b80dd1fbb01a47d4c0bb1f521b627e2cd6705ca02147c48fb30456078c0f481ed03e207240668687056e0c9c7e24fc7988a348402f848701753f16042867f0c0a311468d805f1fe63ee468b4fb3864e336a006c68705ca02147c482b71ace1a1433f801f005200b47e48fc51fe202fc06681c903e2078c05284610382064c00681ed1f6500360148fc9044e1a1c1728f89056e02041678fc700be00347fa8c5f1a1233fc082848709d611447ee81728e1b1efc3864ff584f63fcc68b814f179d3fce16780810cfe1214506828f0e6a1b1437880bb01c6315c2758c8a801b326c62c8c71195e329c08280e300193fc634382e5010a3e2415b86830d0219f41d483271f3a0f3c10980a49fd7327c7f0ccf704f62f1a7e3c327066631127d9cfb318813f1634382e5010a3e247dec2b712953e7634386830d0219f405f80eb1f393ece63a8cd918ba33b467080e3059201fc082800d890e13ac0064f898d0208e41514d679f121f1a61ac22b010211ac2328d3f1a9601141e980188f8f30d465a8fbd1fc233543e3827104e62f8c6b3804700f2111c6af47c7986a32d466a822900c21f1c34386810cfa3f1405680b503923ecc6488fdf1a220adc17083a907563cfa7e2cc35196a335411480611f7a02147f087c71f8e344416d82a919e602041658fc51fd6097439587d10de6)) (q (ReplayFast.packedGroup 6 0x279a7e5c6870d020afc15e8b9f85ae0a8a3a7c67d0d0229b45358a2521360d1c51583b307021d943b587e50eda1d3c3f883550c261a7a3d8c6330c4e0cf47ef8fe08eeb1b2c0318775219e0d2453547758e8a1b2c03190cf06920d141db868115b22ab43a6c38121111d1e1db827f04f609143658063219e0d143a28fc7010e1a1c31986270d02197c3a387d706120c5c3ec8a7713aa1d9c1d7837d068642f45cf82bd1f7630823a3c3b704fe1b2c03190cf0e8a197c3eb87d90f621d9c3e987e90fce1f6c3e487750faa1f943a787430c86091c13d8245068a01747e380870c3e19fc319862f0c4e1a0418d811902be1d1c06e874d075e0df40e783830702423c1a18a9f109e2aa42c8859507d210f45428b9f1f9602ec37987d10e0242f4620810120b542f634090bc9f97149c34d848108492e7e34390d48e9b187c33f862f0d02217c5668a7715a60d641aa85910b2a0b3414781cf087a1cd455b87e30de21c7405d82030a4e127c2a747478d963f1c3408c390766040442f8a7706b20d5486582cd1f951d163658063219e0d241a283b70cfa1a045578adb14da2e9418487470e8a0c6413d827f07661dac331876d0fbd1d163a383b70d96018c867867d068a2b6c1a48ba50e961d143b687d90fbe1d9c1d982810cc51d1e1db86cb00c6433c33e8681155e0d1456d8a6d21123f1c319862721a20d0c12d83090cfe2e1430f862f075a1d3418c874b0e8e1db43e487970e620a0c2dd8b9f0b1e0fa45ad90d3898a134a3a6c3b70d96018c867867d0d022abc1a28adb14da0d245d290891f8e18cc31390d106860c24343824504fe423c86987e90e9a0d6486ac28b056e0af407689e8a1a71f4c331508986123da41aa827b211143461be832703d23da481b827b04e20b6c65d50cf9f8e18cc313815d18320cf2866c5f51921432e0ed81d91efa0d54864c7eb218f1f943a750c580ba03740e681fd02563fd438f50c1817e0c0a634c0f70605305e3c587610dd91b2e63486cb182e054c630508b891641ae1eb841098b3316417ec0ed05620bf27c4c431082d1b2e63086cb02b231a24f4c2d906051b2e6308c570d96073c7fe832918c51b2e8608c5f0d0e1a1408c81c118c20d148458beb205a316404286cb18c6431419582d9186e3e2402f906b18ba3fcc38182cd045627a2862cc61076e316c846827102862eba365d0c118be1a1c3428119038231841a2908b17d640b462c80ed064e0ca416d8c5b186e0bf4030822920d60aa43818c5d1fe61efc16586caa11719f434088d911d224dc47183090702422a860c6870d0a04640e08c5718c20d141db86812182236447488e3075a3da4631826f064e316a860cc61068a0edc17a90c11455430e321851d1f05430608e8ac0a05b021407682b1205942fe8538766a17b08e416f82a2a177152c29f50b98e7600643d586cca16f1f2439850b5803a011c0e3818ea1671a1c3418139026a0f22858c5f518a91b5636a8794a15f238c08e8a948cbf190c32f503d83c63f7c7e481a7005200747f38250a01f31dc13a903d1766400c82a4fada01e3eb466c900b1786419614780dd20c942b6043867f0d0206440c686870d0a00a400e810704a20ac40e350aba00232ea852c7eb0f471f943d1509b8cfe29642928a50a12b3fd439b4f9f85ea0eba1dbc6811f3e25941db89710cfa26f41c081f5076242543b243b79f3e426c8528c63076e3182852d09b1f3e07d433f89a50cfa26f440a868103be063410d89ad0a3a154428e87af0f661f943da87a30fde13bc308869ea137426c0948f9f0c66189c1be833d068e0efc4dd90a512ad42a62a884bf0cc1429e3ec87d6a14b1a044b283090cfa26f432186870cc21f543f287430e9e0c641ac824505163ef2851c6f7017542866318fc71891426e7cf909b027e426c7cf8159189d427e7ef8fe69f3f1a044b2867d137a1a1c3418f9f06fa0e044b8909d868a0f2284dcc451f8e31827cfc68112ca19fc4d2867d137a267c32585250d3e1fac3f2874f1f3d42663f2878ea12b1f943a79094a12f0c2418d50958d023e7c4b2509385463372848c6811551423e33e868113aa287c1c089e6a11b18cc3138342a1170d54844c3af0daf1b5c3a6508785261cdc3e8872b210b4054841c5990bdd4206325851f0d3d41f61848318a0f334ac2428d389fff021c34082a1053e00a40658f8e9f8f079c7e34fbb810e19fc34081070352063a7cfc3550612255a692c67d05d2319e24785f490171fa43f38f7c8d8b252c176880b0016359c3628cbf04de09d413b8c9f178e34946338f09817e03c47cf4c67a0063ffa405c6c505da1a1c31986270cfa1a0c34082e920f20ea41e7907d067e202c65f8275027a2f1a4a6cf09175d202e7dd90790c4e18cc33e82e90d021b1483e833f1f8e3fcc83a83a9075619fc4a689391286202c2fa847b092a123c24d907f1f56039c6a78d4109d6319a83fc16d0a5231aa83ec2e90cfa16d42f8507b8cfa126c2fa507985d21b1433e80cd03da17e42da9012a0ef123c068507585860b1465b507389063e72838c2e920df19f42fa4c19820e3f22362c2ed0d8a41bc8004beb983241c45f3819517d541c60cd8197182d306660c8c5703322fba81bc67d0d0240da362c6c520df0ba433e8681206e0ba4836c67d20d303342fa506388f617d281bc3450751) (ReplayFast.packedGroup 6 0x5c283ac0cb018a1a04113822f212540f60fa812921d207cc33f867d207a34b429f855b1a6140f620d80cd083e41ac6944f9d8cfe19f438487e30e3a325685d81fe85fb0eac06e90e90392017417e8c5918b601fc3eb86fd0e061f843df86e50db21bd481e80bb20ea325401b806904f632ec65f909b1f3a2fda83ac0dd017e031402e90ed00d200c40198bf7205a029465d82ab20e943b68748c5b00fe03741778cbb205a2fdc865c0331f3940f68398ccd03e233041d6903d1975316687481c9017e032c7f08c590606317a62cc1c91fc2316406e805d00fe1f5c37e87030fc21efc36c86f50e5a1cc45fe870b006609c40344fe181ba09d41628fc29f3b065c0474c9799e63da465a4c5981ba072405f80cb00ba316403f87d70dfa1c0c3f087bf0db21bd439690ef04ea09c4181870b83920334065867d193608bc16580bb04ca402c2cc85f91a210bf61d581f521d21a1c34281c31f3a316403f86870d0a07d487481c300ba072462c87d70dfa1f8436c87030f7e1cb4877827104ea1c043e8870b020a064c06590ed02e605c427582fd1936342414581f11fc10bf6065908905fa32bc64b81f12196328a877c0dd03920334065805d0cfa3f0c03482c505960b4c00380371936098484485990bf233ca62cc0dd21d207240658c591f860b141658c5f2112317262cd0e9019609d41388c58a1db43a40e4805d0cfe43b43df87030fae31967a08c64a1db07d406e86df21da43ba62ccc5918bd43b639686870d0a07d487481c30cfe3d0401b80070196329c878827521d943c606e81c9019a032c02e867d1f86098416882d30b3234ac2fc87c6a1df1a1c34290e90386032c02e806904ea09c48208ca721db0bf467f4f9da1d2064c09481c900ba19fc62d807f020a1f5c38087d10e1605cc7ce86330c4e13ac66681f1068543ae16682c319f543a60b3818ca1cf0334065867d090a358c872c5b50bf1438e2fa8cd4a1c3017401c842100d541ce33f9072a1bf0b546795019839202fc065869907160eac1815005819603143408faf04ba406463a4fc380ba1b843d5872f04ba004c0038fc28dc301743708705200943762438fa28e671ccc13150db9e82320a86cc7bf0eb9435e63a8f6918e143568448be8a1a319fc2418f411895433e24180baa19704140e98081069e05c47f1c7d71fea1c2a3bec01901761df4361473b8f561cea64dc681193633640448fe2a14342846364f6984663da2856c0cf097942861a78cf28ee31f443b8509f84660aea84dc2c101da422465b82cd198242561da8302a113021434082a9053d40f633e847b2096335481bc2dd0be9403e02882ab046609427fcc6f101753f8666c834f19f53f2e04490bc9f5b42fc1d94f698d02022415282a099a3414c0fe4c8f80ba0354047806b1837414437447d7820a04aa3c7c34f05191dd6264851b09dd1d3e28d8b8c8e8b03dc3a2474d8cfa1a040f4874785b60ea23a2cfc70c66189c7ef89e906851d0e2fa8d108e63032c86043b781020a320c6c3b70e8e1d143658f6918361d3c3a6877500c6433c1a2818d0e62064412b861f0c5e163c32186610faa1f5c3f287d90e861e3c3b38fcb075e0fa43408381144a0c6430c84d315290a0e14187e7a16e1f6a398c28104ea334432f8c8f064e1f5469b87e5075a1d0c7e5418d8d960edc03187470e8a3da43a690cf0eea0d147e386330c4e16ec32f87d50fb61f943e487430e623f2c0c681e90686096c17a8282831b1b2c60d83b700c61d147b4874d219e1dd47e3808700ba1a1c342867f0c66189c340818d1f1e42b408381c70556025c3f3834306fa40dc77682c105d242ac13a900f19b208bc7d647e79ed2306c1db86cb0e8e1d143a68687010e19fc340818d0d0a3e3c08381c7055603fc03190cf068a1dd432f87d50fca1d0c7e587db0f921cc47e3805d04b60c9c14180df05de1f9c61c8c7518fe02040ec83810256425414847e78cbe1f4c3f487e7075a428466e8eed1efa07340958081090e3fe27e5c68114ee41f4515474d9f8e021c34386330c4e077c0d3909f0e9a0cf260dcf690d96021c60d81df1f1e069c0148fca98371d1c3658fc7187a3da43a28087076e017403186870c66189c3ba90cf18e2190c06e81cd1fc20d0c12d90bd057a0adc7dd82ed183600d4080866102561f6c37e87c90fc21cc436c82830b9201aa7f0c68703d240dc17082db056d3da63a386cb076e018c7b48fe1219e0d1481e832703d240dc64a82db04ea326a82dcf8f020e071a7f0c6cb0e8e3da404383b70cfe1a040ef818d193e084c7f0903da11e328a7f0cfdf064e326c13a8c949ed31b2c0c882510e9f3f1c3198627005208c47e483428323021c34386850cfe1a0400e805500a2063c0c881df038d1d1633e8a6d0d961d140ef8f8f0052069c33e8681155e1d1c7e380870c66189c50f8fcb0e9e40f419e474f8d0e18cc3138f6906fa1d361a190bd057603dc1df89e88e8f1b2c043867d048a1d1c3a281df1f1e069c0148fcb143d1d1e3a783b704fe09ec36580630d02197c3eb87d90ece1d343a390cf068a289451587b187020eba3a6c6cb010e09140ef81a71f1e00a47e5868100c60edc7e387b1139227543a6834513cd1d3e1db827b048a1b2c7e3808700c619f4340877503ea077c7c781a700521ec43a78fcb143e275450e874d068e))) (q (q (ReplayFast.packedGroup 6 0xbf47e58ff30521436e86d8170984331d40ca8c20a1c70d3c86fc17721b7004c1464c3d988230f4115828ca1af02fc065830098bb43a417e8fcb18ba072402e81ef21ab1f5c62050d18cfe19f434c84eb124140d616690de98bf0c9c6904743a0a21e1a2f2c2fd019a032c2f2874319f6400400547438bca0334065867d18be402c3a14c5f85fa3f2c2f28cd9059a43a462f834f18c73fcc0e4805d18c5400633e90e49f7b0b341a7801705253e8e16690348bcb0334065867d0bea1792693c34f14ed31b62428fbc94e702ec37a87bf0eba0e1a2f2c2fd1f96002c85d85e521d23fcc0e4805d0cfe29cc6938c6d192242840f081e518aa358c0828fa301761bc43f1870902ee13ac7d04d2780ba43a417e85e500163f2c85d8d2714e53ef633f9001090e3ef2865c0bb071b1bd43df875d0719349e7f9867f0cfa1b2c6938c7503ca33b434c8b8509d6417a693c1c90cfe0d3c78b86991a4e0a4439a87e30de202ec8008fbd83ca3e1a693c48518c702ec37887e30e6a0a42539cfcb1fe607248098c6319ba34cc63580bb0de21f8c39a877914e613ac2298017051d29ce33f8a728bcb0bf47e580cd01961a1c33e85f5001617941d682f51a72180c69b8d2704623ef2693c2fd01961b262d4826c8bcb0bf4066867d019617d400586830d0e07d41e58fcb2176432c2f282fd1f9643a48508c6d03920174693832b070e31543ad81050d91179687482fd1f963fcc0e4805d0bca02ec37a87bf0eba1bbc3f0871b0cfe0e1c3658acd02d607f2865d0e905fa3f2c7f981c900ba318c69c85e5219602ea2f2c67d0bca2b6a865c6f321961f4462487010fad433637780ba939b0eb41a789cca1970cac68950bba1d60b1c66e42fd819a032c33e85f505f941d62d18d0ca0870d3c54d4c6b8cfe120c539cf411a550bf617e81ed14e630fe61f82d305aa330261fccd505a234e2539cc3f05fa07b485d90e90392032c062805d0d0229cc66a8c6d1a72358c7d1807f01761bcc3e8872b18d633cc1518227046632d4138825c98d743a4636807f039201747d18c5b81761bc43f1873517e70d3c117828c94e730fc17e81ed217643a433f8a73199a34cc6358bf319da0d3c62d900d890a3e1e7a08d4498b72fcc676822f21d231ac03f81c900ba02ec62bc6f10fc61cd41494bf3a1d231ac03f81c9019a032c062805d0cfe1a04151802d044e08cc2308caf1a8a09c401b848520ca02ec2cc86ef0fc24012539cc3f05fa07840f686870cfe19f43418bf30796403453990cd18ae31cc6608cc319761a6462d4c9b875a2b3a62bc0cb1f0e315c13a827119353e1e341868703da07841e580cb018a19fc33e8681044e08a483a82a319361a6463a8ce118b70eb42758ace98af121c0e4805d00fe3e1a539c6830d0e0bf40f681e10796121c87481c90196031433e868118b6318c62b8c5f18ba1a6413a83ad054621841138a72a01b1a0c34382fd03da07845f983cb090e43a40e480812086316c6318c5718be08bc13a83ad14e52fce5f9818ca00b1b648064bf3890e30fc17e81e10392017403f80bb0de61f44395904317e631cc86b827120092fce2438c3f0392017403f80bb2086433437a87bf0f521bbc3f086d90dca0bf40f081ed21d2032c86890d50d322fcc2758ce12112432c60350d580fe032c66e9089219630125f9cc3f05fa07840e480cd017e14bc2a5854d17e633a46008ce497e743a406586870d0a19fc33e90891ed2070c490819721da2fca868c6870d0a19fc33e8cc1198632dc34c84eb2112070c5fb81971241433606680cb018a19fc340844b08c200b4151905ea087121c61f81c900ba01fc05d86f50f7e1d7437887e30e6a0bf40f6807f039240d46609075051d40d634c8c43869e0e3261bc67f0d0230dc63f4c3f85fa07840f690bb21d2032c33f868101ba037c06a80e118ae31fc6458c7717de32148448fb918ea30de641834f09d62a7a17ed0bb05fa43a40e480cb018a01743408c37187e314403f904321a240d462082a3005a08cc61e82712126315416990cd20ca037c06a90d51885433606690b18b321062832cfb504bd40d617e80cd019619f485882fd187e0b2c85d8c5121a2410c8748c3700fe0724065805d0cfe19f48208c4b09d62e1434c8c49206a419461c50bb8c66189c0f8909583de0d0a821c0cb018a1a04113822f05463102800c67f090a436a17ec2fd21752b5606585f494e70b4c02e80df01761bcc3e8872b04be166456a42fd819604a417e8a7321d240d462b9001017e032c13a8c7b212a31da809c1e503e231fa806c413083601b23e7c7e50f9e186a800ca7305fa04a406680cb0cfa40d480082d32199400602e81c9200a1cbc3d587050fad31662b38c01885e12f2539c2fd0252032c319862718e640d41a146fd8a4a29ca17ecc0105fa42ec37e81f1199a41cc821900d21d2316c06e81c9019a032c02e867d0fae431438181970f7e2fdc37a9089017632dc16790e2980342ec17e86fd02520334065867d1976404c2fa90008e170f5c1ff46fda1d207247f086fd18be31841da8c588dfb07247f080dd00ba01fc08287d7218a1bf43818193032e1f843df8c590db21bd439690ed0e160ed460050ed80ba09c401b8068980330048168c9ea17704a4846509b869e0e1a849c0cd019641ba39fd0510e7d3e76082807f1f3a) (ReplayFast.packedGroup 6 0x13ac6a582cf1a82075c1a7869907120eac302830319fd31c60eb8fa298ab03240b784eb1a9643740eb807f00ba1a0485e82a31986089c11982d3194e02ec1388fb682df19fc7a08d5902de01fc02e867d18aa123c63882c105ba0b9c1718d09199a33b41178275210d31c666f8c559ab2351403f805d0cfa353c070847d18aa033c16082dd05ce0ba41718d09199a34cc6768275045e07546384fb3876a34822f2c3330fae17926accc5509d605bc03f867f1e8235625fec0df01aa2ff26acc2e305ce0b7416080cf00ba338467f8cc304ea08bc33e908682eb05d405d4c71a1064192631cfdf19fd315633e84990be9273667f8ce106fa1a1c341868101f203bc64183cb05762732628c6870d02022414f82a301a208cc6314c49800a01aa0b7c16d02d605bc6388c4918a20ba462a8d3298a331440b4867d0d02315469983a9075643146458fd11a41337e247906e9893312466f82e921e5337e66f8c4909d631c40b7816b02d219f434085e51a560ba41d483ab218a320c7e88d1698e305b46388c55202e34ca62ac07f0cfa1a041a78ced011242f41718c55054633346a2822704660b4465782711ab2319c6a74d5980ba19f4070847d20ca166424c85f898e3312487982e909d631c466fc49520dd320617485f498e334ac1948d16989313ac0b6807f0cfa1a041a790f1011242f417182a3044e08cc62a8c671891318e07782be98ab1a0404482e3054600b433f849508c1312602e867d1a82330c653849901c211fc16882710bf216648324c39891e30de33e82fd85c617d20bac6f320a201b20b4c18d187219fc3408a9f05fa05d40f1834f1a6205d40f180cd02d2038417e834f186e34b217ec0cb019a0bf40b480e120de30e40ba81e503c63f2c33f867d19ba33b46798ce50d3233a42178aff0822105c1eb85a919be10846784c39a08230e46a18175019a05a40709041187230dc6a04c3982ea07942758d5902d203840f28d4f019a30de05f8c5887df159c25e417582d2037417e8175064e31ea0bac16901ba03545f780e1190a3ee464182fd1f9631d43408c7f02ea0d3c1e98c8108d62a2a0bac16901ba03545f780e1190a3ee417e8fcb18ea037c63b80af21d23fcc63f8c37069e322c0f78c39020a05d4638823105620fba0bac05d006e08ac85c829282d3063487482fd1f963fcc0e480cd019601740b4817503c2078c0f286dd21ea02ec37887e30e121cd43bc90010cfe3d047d98c49020a05dc1a78c6283e731540f98d389f6719fc33e8cdd19da33cc61ac699170907ce082834f02ed05d6849817503de07c40b490e905fa3f2c7f981c900ba19fc0f98fb31e8230d483c8105069e3f8c0bb4fb383e6032c06682fd02ea07c436e81ef02d243a47e58ff30392017433f80bb0dde1bc43f087e30db21c2439a87791e8231240828177069e31fc695903d08a6312e004806a989331246258be99f7a114a0f9d0930196033417e817503e21b740f78fcb21aa3f3a0bac2fd1f9605d484980cb019a1b746b382cf1f6505d684982fd21ea05a48748fcb1fe6072402e80bb02ea0c9c33f8f4121d20bf47e58ff30392017405d86f10fc61de437787e10db205a40f984531a2d07ce066805d07a20024208841b00d505d637a87bf0f521bc43f187790e123fcc0e4867f03e62fa40ba8173002a40d41a78f4108a634aa81ac6f10fc61de47cec44d20bd2fa60e4867f17d2325662e8c6d9e82318e2288d2a98bb19fc3408c21869e2a7a5f4c67f0cfa337463a8c2119da33cc34c852f03f242cc56746f98df202ea0b4d0e905fa3f2c7f981c9019a032c02e816903c6079487986dd21e243d405d86f10fc61cd4148c34f0521179662884eb18950a366b184eb1f4105a617e81c9019a032c33f8c6303e207bc0b486dd0bca2fa47a0900120f20d3c61a8f9d051930d662a848518952fa67e5900121a91b7636e82cd059e400469c46dd9f96337480090348bcb05a463190e905fa3f2c7f981c900ba02ec37887e30e121cd42f290db18c605a42f286ef0fc21c6c0f881c90cfe19f41a78c9518fd179637987d10e0231720b4cbe9212605a4146cc6d192105a617e8fcb21aa02e40b4816b032617948748ff3019a02fc02e8197186a12148208c07205a329c01b822b051a1cdc3e886c70dba006403590e587a23e9620d8410986b065c05c816902d61a047d08fa5182a11f41588d5515160a4465a8c350e6e1f4436350d5a0be12146794be998c607c417e8fcb21ee2fa4809d03521dd2fa663181ef21d20bf47e58ff30392017433f80bb0de21bcc3f187d10e6a1de43808fcf1e822fa48098c83187b3ef42274be982d6064c0f785e521d20bf47e58ff3039201740cb87d717d240b461e4fcfa1d20bf47e58ff30392017405d86f30fa21c0486a4c63a1d20bf47e58ff30392017487890f518c607cc87b8d67059e02ec37987d10e023f3c3eb8c509f9f439417e8fcb21e243a463181f321ee359c16790f51fe6072433f84eb1e82320c7e78c4aa1cb05ac87482fd1f963fcc87a81c900ba43c463181f321ee359c16780bb0de21f8c39a90e4a1ef0bf406680cb2001318e17e8c6321eb0334065867f20de43748738f8698c70bf47e590f103da43cc166834f21d2318a7d0c67f1f4143ce33f8d331e8213ac69550f1a0be13ac67650ef99ba0b3c69c50e5a1d2)) (q (ReplayFast.packedGroup 6 0x22c22f41f3892e002624e816f00fe017433f8009165207cc6998cc103ae3d046958fd1187e02ec37786f10fc21f8c36c87090ef211341e88fa508012ca633f847f08fa3e1a0f9c0091fa230fc33f8f4100fe075402e80bb0de21f8c3bc816f0cfa1a0462490e516520d3c55190ab03aa01fc0b786f10fc61c2482181f30282357a594c6f10fc61de40b7807f16522592624c6f10fc61c2437787e10db207540b7807f00ba424c7ce834f189205da855c45321553e7633f8f410de21f8c3bc81d502de01fc4b28f9d05ae11346ac50b381da0342651c05d01761bbc3f086d900da001c832400982de01fc02e867f08f642cc69981d71e8212646958c3f01761bbc37887e10fc61b9439a8779089a002400b8ca3051e3372651c72701263012200c67f1e8234ac0b7807f00ba1a141e88009002a0f4c03681731a5209e413881931a6e328c215858d00b240b423a8400a16711ec0b7807f00ba19fc33e868103aa126461f80bb0de21f8c3bc8f411f7a42cc594834f08a62a8c855c6991a892ca624e86850cfe19f48558699089a2ca482f872708e942ce02e816f093211ec03f81d5187e02ec86590b908361bcc3e8872b07a2005c20a859904c93ef637887e30e6a01fc4b28fbd2165432e33f867d199a30d466a50b98cfe3d0437887e30ef205bc33e9093216630d423d816f00fe42aa859c6f10fc61de423d816f00fe11347d050ab88a63512849c6ef0fc21b646254bf7996e1c9c5fb5043893a1a0c342857102de19fc3408d63192225942a69042989701746255089980a1c9c66e5087a0e231c283fc67f0cfa34b47828c7e9ffb059c0e58ffd066631fa83ac67f0cfa3c147ef8d2ca04719fc230c08b08c12abe33e86812046177c557504185920b4c65d503d85b2034281bc67f0cfa31dc7828d0297df19fc33e90351e0a31d43938beea06b302c3938ce4a02f33cc3938c14987b1cd43bc8c3ca00b107c2535001811619fc23083d908be0b6466f80d101da3c7a7f1c3ad14ed3f4633e90369f4719f47d14fcf85b241ba7dfc05d0b32419413a827920e93ece06180cf060130f603f8c3c9f470b9c2fa4f89891a126c6aa49cd939a33926a4c169202132be13a825c992f033c2a44c5f891a15220b7c16f155705a481349658de61f443958cf3011242f466a837d187e017464b8271045209721c4c2c705a232ea149c67f0cfa05a4148c49b0a9105be33f8f4102de0e2403f829101ba037c06a8c8b1a1230447ef8d330e4e33b41a7829305b23c4469042938cfa1a0455780df1a120354608872719da03846a780af1ac6333411782930e6e1f4439585df015e017431786270d02405455580670b7210c4542472785ae4222148c16f0712358c6a28485052234cc3938c5f19991c9e0b783891ac61c9c676807f02ce19f4340873d1a1209d44de8fbf20fe259239ec1690cfa1a0416d8fb307511c9e03f816900ba19f43408089217a0b8466682a307520b4c1138233075632bc138825d0e5e1c9c3d587e10dee1cf405d82f7039634247ef8c8a852305bc1c48d63090a01fc02e81d505aa02ec37887e30e6a35247e5829119d935260b783891ac6121403f81d500ba0b5405d86f10fc61cd46668d4917e633b26a4c38902de358c242807f03aa017416a80bb1a9217fc6844d498dde1f84372838900fe0b5c84485e5182134e68558cbe99bf022c24480fb01a131c66b38d3898c702ec37787e10dca024a4e6c60519b117960198092871319fc7a084eb02de43740eb807f0bca0e246708c631a560b9416d89cd1fa1318e275838919c21794160816f1a9643740eb807f00ba0d3c34c8c6305b233fc06f90ca98c705bc2758d4b071233842f282c121ba075c03f805d071a02ec06e8c8306fa3156319862710ab0d0c09f833a871b1a641a781d707190e260b790dd00fe075c2f282c100ba13ac16b8cff01be031c85e8cc304ea352c06783890e6616642cd8f891a911cce39980ba8bcb0e240b784eb1a9643740eb807f02d2017462a8ce1059e31c442a8d2b139a02ec37986f50fa21efc380872b0eba17947d149cd81ba037c6318c8290ab338433e8681069e1a6442a80d101f62732638c16f09d6352c62a8ce1059e43740eb807f00ba030c63880bb01ba037c6418cff06060efc68b4c7182de13ac6a58c5519c20b3c0eb816900ba19f434086f30fa21c043958c711a560ea466f85e5198531c637a87bf0eba31c27dbc0c3060531560b784eb1a9643740eb807f1f6e31546ac4fb781be035467f9089180d0e260b784eb21ba075c03f805d1a8203841c482c101761bd43df875d1f6e33847e78d2b05ca0b6c7e8ccc319fe09d47df4fcf89d631c66388d4a9f6f35046a582d71f6d0e262758d4101c205bc6a590dd03ae01fc0b4805d0712356467082cf01761bcc37a87d10f7e1c04395875d1f463f3c2f28d2a9f9f35046a5867d0d020d3c34c885501a22a9c07b8fb78c0a33fa553cd410d0a19f434186810ae2320c2a68aa69f470b3c0b4867d0d02330c6388d2b19be0ea26acc05d0d02022485e82a3198600b4113823305a6329c05d8271006e1bbc83287e10b3240121c4c4eb1a8203840b78d4b21ba075c03f816900ba19f434080c318aa338416780bb0de61bd43e887bf0e561d741c490f30752337c66183271a2d337e02e8faf04ea345c1da8cfe8713) (q (ReplayFast.packedGroup 6 0x14bc004816f02d21a1c33f867d0d060bac67990ab155631b434c889301a203e41e58c9b18e9273633f867d1aaa40bc39947c781120d4434087c7054522362978849001201fc33e8499111a43ac59489cd19812ca603f805d01761bc43f187350e1205bc871488d8932223461b8cdc911b14bc424849906a20b1c61b905f196e01fc02e80bb0de21f8c3bc8499001205bc33e85ef1f7e113600b844c909307540e5907f0e791f1e1138c3486a314bc004816f02d219fc33e86811a061f1c424800b1976122c4468cd9153e2e144d2835104f209c467b834914b22e0c18c8643207522361708c5090931f1c1be852f0012340c2ee848f210d1f1e29780091a0631042458cfb1a2205bc6a48fa51a1114be297848108fa2ca41498fa08dbb19fc804452f80122234297800b0f8e181436e47a984ea34e236ec009111a14bc00586dd00fe05a402e87a90176075c3ebd0271a111ea637887e30ef219fc7a08cff02de01fc228452f8a5e181444687d71f96404c03f805d0a5e21240ea80bb0de21f8c39a870902ce1ea23ebc7d702d219fc33e8c450a5e18144468c3f00fe017405d86ef0fc21b6429787d719aa09d4625806d0836107c8358d3e9897001c61a47d78a5e22343eb8fcb202621240ea807f00ba02ec37887e30e6a1c247e5888d02de059c24b8c6d1f4a1ea23ebc4970e7a22342978c3f1092223406780c90d021f5c1518227186a181466a4c3580fe017405d86f30fa21cac65747d780fe017405d86f10fc61cd4384888d02ce18143d4ccf321421f5a297c009111a19fc67d8d111e8233fc61a8d491a12075403f805d05aa02ec37a87bf0f521bc43f187790dde1f8436c816f0d3214bc2518c4a986b00240b7867f0cfa125c61a8d08911b223424c9070911b22347dec4991f4522360b4867f0cfa12646228c410932002403f867d111a330461b82c5139a3372446c07f00ba310416380bb0de21f8c39a8709111a31361a787d6911b19f462084990bde17d4171888d0b46108c6784c41801201fc33e8cfb03aa126461b8fa319b232ec1c489cd845e3efc2f7488d80fe19f465b82752106328a424c60518e11f5e0b7807f21bd1c0667d8aa31a211b7661f90410f8d15164e68cf2801305bc0b4867f00123f2c16c86dd08f61c0483790dd0fae31c4242888d0a891f5e86e816f02d2409c63645458cfe19f46a78d4120021512380c47b090211f47d18fa08dbb002436e870103aa3ff47ef90750e791c0636e800905b23f2c0b7807f02d2017433f867d0d0221247ef83a907560ccc626906f1ace310416780bb0de61f44380888d0fad31060b48ce518ea310407d810501a24314042819717f5313603f805d1fe2410c16780bb0de61f44380848b0faf01743eb8c4c90931b7400482d91f9605bc0b490ab20de357c7de88492171357e69680fb1abe0342424c67f0d020d3c55188491f9d42e633f867d19e63374672869901f6224c06850ab892e3fc48218c4918da2a8e33f867d0d020d3c34c8aa2a08712642458d549fe3122c6724fcf81a203ec6aa4cdb8936123c6a746dd801205a433f867d19b61b740ea8ffd1fbe31162a4873c8dbb1b74004867d05b20ccc193837d19b63f2c6228ff08dbb336c00481690dba3ef48138d329f7b3f2c0b781690cfe19f42a48c6d8cfe1a046108cec8dbb01fc02e8cdb00120b6436e80bb0de21f8c3bc816f0cfe3ef46368cdb00120b647e5816f02ce05a433f867d0d023f3c07b80d11092224c34c90a09f9f1bd43df87a90a3200247e5816f0cfe19f434090430d322a8c297834f0a9a31d27deccdb1f9e002266dc0091f963ef41be8fdf064e3ff419984991ace311603f805d19b60b3c05d86f30fa21c043eb8c44a1272e145bc851f16c1403633f867d0d022a8c54d851f15313ef67de84970e793ef60048fcb0932404c0b7807f00ba19fc05d86f10fc61de463680091f961264809807f00ba02ec0b7867f0d023ef47d28c21092e33b27d2c67f0cfa30d239ec1d503ae34ca004c00902de3e9439e868105b605a433e83a9076a19fc68d888d81f622340684ff18bea31c27d2c73d00121a0416d81690cfa0ea41da8ff08e7b00240b4902718f612747ef86850d0615c47d2873c98f705a433e82db0d020ea41da8fdf18f53e960b7867f1ab315345bc496585963eba004c67f12ca002423d8fd118bf3d0483c40098012259469681690cfe19f46ac8c5f1a65356600489651a5a03ec660816f00fe05a402e81d71ab23f4461f80bb0de21f8c39a8d5f01a20b5c8308cdc9abf19fc4464d5980122594624c48b1a5925960b4867f0cfa259423d85490cfe312486e900d1ac5312623d8fd092cb2aac0ea807f00ba00246248fd1187e02ec37a87bf0f521bc43f187790dde1f8436c816f0cfe1a044b28c210cfe3d040ea807f02d23e746af905f05ae35627cecd4f19da03ec22f4d5f83aa05bc0b4867f0cfa1a64449852f0a96357c06882d719ca3e7420d84bc9f3b05bc03f8c4b989611326afc1670d0e1a1407d80ed01ee40d464281c317d3065c868496583aa01fc02e80bb0de21f8c3bc873502de25945f48fa098930754004816f00fe017433f867d0d02126461f80bb0dde1f8436c848b1a9e331c6aa869915460d3c6728f6921da32aa0f9c7e30ef1002600481690cfe19f40f9854888bf022416b80d08803) (ReplayFast.packedGroup 6 0x2f0c5d9894d069e1b724d3c16f134e2ca45fb8155197d2fde5948cb7069e05bc65d86870cfe19f43418681079631cc1d68a7509d60a446664b2982de269c5f48b2897e711f48234bef8c66189c19d4be98c66189c0aa833a965305bc1c486870cfe19f434183cb052201840ea807f139a0d3c1178c571556340c6428d4f01c6433a555c47d0176039c0728c76954f407c81249cd8d061a142b8867f19b231d46768ce5075a13ac2a68ac8934f0e240ea807f00122eec5e98bbf17860184073847d18b505be319862702de0d0a449c0090d0e1a145f1894d17b62ecc5518bbf0e4e070c5f48ba682df04cc0b7484989d62a8c449473d8aea14fa397c6830d0a15c4004867f0d0225345ed8bd31766153454d416f8c66189c1a1816f00122ebc0a18c6082df2124340816f01120b5c15180090e5e2f2c63880f301a2269c62486011a6d1cbe03f884902de022416b87271ed218cc31381d5134a1cf439749a781e6007c21c80788e5f00243978bce934b03ec7e6472f80122f8c2428bbb00c21cba4b5c0fb111b1234068473d8e7a0d0a424c16f09320b5c83747a9a11a1cf6319862702860cea397c00917762f4c5db8ba705a200f406d8c6282df05bc36590270e791c260048bcb0cfe43cc1c6843300f20124023901d17d62472146c04700f105be319862706861c24365888d027a1c243d486cb204e22340b7867f051a31fc879838d08664084397891d032e30121c6cd3318fe1a1433f86830ae23564696428da04e1b2c7f9834f051a25ac6618c831092018486e8699154e0e3421980bb0e5e035c603496b869e409c33f8681090a213454f84eb187a322c3f186f10176035c0728c11206210cc397428d869e409c33f868119220a34449843320421cbc47081971829224e6b186850d0615c46aa867f0d020d3c5518a9b0a9a3242446c0090cfe1a045e5834f153e409c4a647d78e6a00245dd8bf317951ea624c8fd08e9b00245d980e517a51cbe0238f148e1300245df814519d105be0b782cd059633020b7c16f19b91c062758d208a5f0b74181444d84260f3a1a8c74d076a0cfa006c05d0176017400642eb875a07f20c6d0eb21763362004c00903190a4e7e3908c82df0b4465b4169891e3f42004c1690cfe05bc00480d301be0384149835117fa340c042844d001632ec4d2806704f20bac57e444d85d241da1a8c2930012037463d42938012038406f80dd02de0a4c2978351206e1c04684435182de002422680e102d20d4416c8c491abd0d460b7867f089a33044d2816f0012037c06a80e106a219fc033827915fa10c469b444d889a14be0b7800901be0354070829306a2037433f867d0a5e2ff481b8cfb1a2233640428d09217a1a6465d89a70012037c0b7867f0cfa019c13c82eb15fd14be0b4816f00120354070829301ba2fbc844852f1f960b6467690ab217114be00480d517ee03740708bef0526405c0b4816f01be0d44069867f0cfa14bc7ce86991126034416b89a7001205bc33f867d00ce09e457f843119e114be0b7800901be0354070848b06a319fc3408d031a5a308481a42938012038406f80d302de05a433f86810526123c7e8835117fa33ec042834f01a20b9c65d895f0012037c0b7867f0d02019c13c8a7f05d710c468642938012038406a80df01a605bc0b4867f0d02340c6968c0b206a0b741a7808501a2126c66d895f001205bc342867f0d061a040338a7f201a13842b5400982de002417582930a5e359c005872f209609d4384452f85260bac23d9070852705bc33f86810526308429746dd875a29d2297c2eb0a5e19fc62f452f85d614bc173867d20c514be175847b02d219fc33e852f18d61524699452f82d2409c36e86810cfe05bc149834f0a5e333413a895e8dbb0bac297907304ea0a4c1a7868102de19fc4af452f80120bac0b486dd09061f5a149c2eb001205bc0b4829321ba1cbc29787a9090a409c424c67f1f0d1ea6343867f0cfa1a0c6388cf31ac6022485e8f0519aa0f2c6488275075a25aa297c2eb0a5e19fc6aa84851e823502397d00b1a210a4e17586f720be120c1498cec8def11ec61b43519a0633641718c5085d700240b7835105d61bdc00587a90e1319fc4d246f78cfa0bac174852f0dee319c7de8cc68def0d4438482c30cfa0bac174852f00fe017413a8faf0e5e1eac37b80bb03ae336c2fa470986a214bc17582e91a4a05a433e868107520eac02e8ce5011242f41518cc7044e09d41628f3e85d70d44297800902de01fc02e867f10920bac7e590bb01761bc43f18779192a1c24297835105d63f2c0b78cf319ca42ac3e3860319e11f1e21885a9082d1c26297884900fe01741a8800905d63f2c85d80bb0de21f8c39a8709111a31343e38d2c911b3f2c67287c7891e3e8a175c52f10920d440b7807f00ba19fc4468c3f01761bc437987e30fa21de439582eb089a34b46608f4104ea34ac80a84530b320f4c7838d28889b05bc62e42eb8a5e212403f805d111a30fc05d86ef0fc21b641a8816f0cfe0bac6968c4919823d0413a8d2b089a3c1c69480391651113605d86f10fc61de42cc844d20c90bae446816f05d633545558fa519990bae297884900fe01744468c3f06a205bc13a89cd05d61f1c39980cf0b320d4413a807f00ba02ec37787e10db2312c594c06d0836105a175c88d06a2))))) (q (q (q (ReplayFast.packedGroup 6 0x1a1c1e58fcb031a15240b780870d0a3f5c0e380e900f21cbc3958c888e5f11ec06882e708661512395c1691fae064c00b8fcb031a1bdc0ec805f01061cac07183ad1fb11cae00b8d068def1bdc0b4454981063f1c0048bc3207e2eb45d9805f03b20eb43958bab020215240f58bdb09063fda2a4c0091f8e2eb402f80830cfe19f47eb819303fa1c843df86f5017611ec241854917b51cae3438fbb0576423a384c083155602ec68180e319091bde7e38c4e8d830404095401782d23f1c3198627002e0cf41df8744802f0a4c00b8d1300122f2c07982d90d81005e0b48fc70c66189c00b833c8de70af4377c0ed0605005e14982d9002e03cc360401785260b640b48009179e3ef45f1801701f61b061a28302871b021c0f5896a802f00247e58bbf090a0b347e38bad00be2ecc0e780830e9a02ec37887e30e6a1de41478017089d0e263408b9e85e700245e34293852605a20b7c049010e1a1c342867f0d0242d20b4c6cb02de344c0b786f302d105be0b486330c4e0e24179816902de3f2c7de8009178619fc33e8be30d821bba179c16902de18cc31382f3071304f40aa833c85e703dc16c830300120efc5e3428d85b219f42d285f082d305bc7e580090d0e05a41468bcb1a560bcc1c480f5071a01e4024804b008e407415b8beb119d0e366388cfb00122f2c222894c87130a34695816f02d21cac179c67d05ce319c7d1849b07190a36341868702d20f2c0b78fcb0d020a3467f8c8305e63382146c16f02d21a0c34383cb0dee0e2414686f7069e1cbc07a861f0c5e10ec03c84450b1e1c22424c23104ad1cf609881168e130d3c848428d81ea1a0c34383cb1f96336463a83ad08660a3463a86870d0a070c5f48bfa8a8b11f42428d54871305bc0b486830d0e0f2c37b8fcb0e1215141a7872f07121cf433f867d0f5302fc06185488e7b3f2c341868707960e24342867f0cfa01e439e867f0cfa138429f4389939a21241a78d0919160eb41c4472f8d020124023901d17d6238a384cfbd02dd1bde7e580090dee2f0a0b4c16f001205a43978bca82d305bc00481690e5e2f3a0b4c16902de3f2c7f987090e5f03cc16c87a88e1307547e5901300121a045f18bbf176612141a7884d187a1f8c37880bb01a6035c5d380091f962efc1a782d9155e16a4340861f0c5e0c041588591155105a60b4816f05b241ea0b4c00902d22f2c079870882d305bc16c800902d2269c5e7416982de0b640b489a7112505a60b782d91f9605a439789a781e61ea618186870d064272397c009177e0d3c397416f82de1b2a148c0891de905be148816f1a261bce0048155179505be148816f1a5601fc63f81cb0de641e44d38cfb18fe038c6608061058a02ec37887e30e6a00245e5872b01ea111453b807919ba006c3d44a77858a41824d3cc7119f625363018d368f5303d43438681088a400c03c801f008e0afc150472b98e233ec3028d2c8de7330439586f28ebb012c03c472b893619f456a90108de731fc0e586830d0e0f2c03f8d33090613ac1c68c39091e33ec0718061058a02ec37987d10e5633743ae82c500c219f417a90848ebb19fc566438d9a6613ac1c646c19e0a0024360429198aa0a42377c009177e25345518bda8dbb02ec37a87bf0eba0e2a148c2910c66189c84a816f00121ea454d43898d0229da148c6830d0e05bc1e582910712075403f867f0cfa1b746618cff1a96320c03083ad01c6269c3778d4514f2152423d8bfc94f3320c3438685180e070c5f446ef9906352c0ea807f0cfe19f434090dd0d3202ec5678a790dde05ac3f0871b03f9269e67f8c83075a1a0c34383cb0d02349c67046dd82de0a4433f867d0dba2df43d489a717de32442a4848d20a92fbe1c4867f0cfa2fbc2a48cd5091a413a5f7c0e3075a075403f867f0cfa2fbc242854917fb01840448681019e123414f82ab0c0a3eac1378caa97df0eb40ea807f0cfe19f42a4806101121a040678f89053e0aac7d3826f19691ea6341868702de0f2c14887a9001219fc33e8be3176625345ed83ad0d322b3a5f4c19711d12df60048a9b8f522f0a4d3c67f0cfa325c3ebc0890d0e1a047f2829e8dfb125c06846dda04e1b7237bc0090d022efc5d982f3869e3f8a148c2f305220b8c83642f38d0e05bc148808905c61a0414f82a304660afc17980eb0eb10bce148868105c60224151823302de0e240ea807f05e6330c67f8ca71906018413783ad01c61bdc7d542f382de0a44171867d20d21a1c04482e30d020a7c1518233057e0e240ea807f00121bdc179849b01a203a437e8bc285e71a0c34383cb0712075403f82f30dfa03a43acc49901a11bf60048bbb176640fc82b8061075a3eaa179c0090d0a19fc33e86830d022f0c63b8d0901d213ac068848f0ae2340c2a68ac915360e045be42918cfa0a440668ad4852305bc00482f3179e0a440aa8d16852333841a78cff0d0e19fc33e86830796320c1d682910cfe1a0453a867d14f21bf46a242f382de269c5fe8bef180a2fa41a7867f0cfa3c140b7838903aa01fc0048681177625345ed806109061f5c3f186f10e521d6405d8c0b14ea0bcc7d74c0b83aa0eac84d4c0580122f0c0ab8d0697df2fbc004903897fb269c247867f0cfa152436e4bf78dea02ea36ec6830d0e05bc1e587a90db92ca60a183428dbb002433f8681177e) (ReplayFast.packedGroup 6 0x134c08c83e9038e11e40fa849d0aa9326e1b88694843342fc1d84209843208240684c97823a068264ac37d07613246822871086b30c241ac4c8f84660a72645c6af0d5a0d94171849b0be5322603f807d03f2067a641c77519061e92642c1f50791320e853866098ff13142794c7b810612143bb4c77810a03ac0684c75803a0942639c3d708521042636cbc303f931ae02980a698cf100423083d91e3d318e02a825698c3318c0e98c6098c7318c6fe81db1c79318e0ec81d503ba37fa630c1d703aa384262fc0e101aa037c6eb488d83ca03e44464c5d8076017c06b8c5d0d823f143724c5d833602421c3c2c7075a0e1a62dc63f04ad315e01c80df050210840364a73858e0eb45394c3f81b230fa62ac0d9007e1f22628c515038d313e02380a6989b079c0868188989713f43af457389c215b62b9868b0ad93126079804d1e2531160ec904c9883036c61fc03f012530f60c48fd5022a140a61cc0fb060130de27485408b5712342a3432f8b5616c431d4325864a0cbc1f1c3e307c218ea61acf9104bd308616d83b5180d0f0e3f283fe877b0f0c1de8694982b122c2094c11898a13b2605c51b03fd2a9e1148aa721d9301e07d830297af03dc5eb4c058856104a5fec47f0eed2fee2c685da97e70eec34a4bef8066107c5f5c06b17d3306c0484be386f207125e9c3a906e62f4a5efc2dd06012f6e167901a97af0ee41814bd3861a3cf25e7c3b505b60c0a5e6c2db03e225aa5dfc1f1177d2f2e02c83fe978f07fc5e1c09120661c72567c49b159d0cd619a83310c752efe1748f289777125c20b4bb7892e1042567c6a9159d0d4e1848352976703d478e4baf805a095a5d6c48b08212eae2158410974f168c20c4b9f8b1a2a8a39bc7371fea27325bec2b50d292b563bb8fda959f0ba42fb4aaf8326049a555c3d70831150e24c8542954f1b647f6825c95470f5c215840295371e0c2534a799f8a27323f4c3d708051f961ee83db0c751f8e03487e19f8227323ecc6b31e351f463d5854e868319c42ec4339867218b41a047cd80423c823e4c07d18c51f0603090648e67018439945e785a6179a3c7c0810f1d1efe07090048f7b01f464747bb8d023d12360c1cd0d811ee60e68fe08bcb01f42f247b58cfe3cb2036c05d00d901a602e806880df0174037406b80ba01aa038c05d00e10976030825c812701f4049428f81020a3a0b9c07f02e505de03f8176889f020c227426180c20982132c06104c9097e030825e84c70184131412d80be04b2228c08308a1024603e809088a7020c22947b38fb21eea3cec7d90f391c4e3f287128d8f1f4436346fb8fa21bea3bbc7e121991db63f087768ed71db43b547558eda1d523a5c76d0e951c663b687188f571ed43d9479f8f6a1e7a3cac7b50f291c5e3da87168f171f243de461b8fd2186a3b0c7610f1515ee3d5857a8edf1eac3e047218f7e1c82361c7e30d851c963f1876e8d9b1f8c392461b8f9a186a2bdc7b90af5006636680188d8f1b1c00c46c38d8600620dfc0dd00ba06fa53bc34f03aa0b341c3496580c225924e6c10500be3fba0b8c1cb02e11f1e24587c6934f02247ab494d81123d4a471c63d1e99224e31e8f22909b03d477f478181f23c62054c0850151164631f859088bb022c22e42a381120a8a14dc08905350a76044829c853f022414f477981123bca150c08905411ac633e86b08d5b19f435643678d020d9a355c67d0d551abe33e86ae8ce718f433945058cfe1412283c67f0a0d142633f85088a0719fc28140a7810a029a052c0850149163e31f858e8b2f18fc2cb45938c7e164a2cac63f0b2919d631e86748cf318f433c46778c7a19da1b6c68106d90da6340836886cb1a041b2475f810e3b8a0c5c087031506260438188831f021c0c7450b8cfe142a047c44b011d0e2604483888e8b0024824473587be3cba397c04b1e291cae07a90028e4f00245f1470980122f6a383c00917ad1c0e0048bd28e0300245e746f780122f3237ac00917851bc60048bbe8dcf00245dd454980122eda21dc009176510260048bac879b00245d343c580122eba1a8c00917bd0a4e35a8694837f3344034417180fe040c0ca8170837b06fc34981bc834f157c0f2854682df1b840b4c7ab0ebd04de1e6868d0789023e00b86330c4e023c7e38350811f005c7ef86870d0a18cc3138169067e05bc0d380890e4e0e240e1801f026e023c5f588fe834f05bc00b86270c6605a419f81ed034e409c7ef86cb0d0e1a140e1867f026e2fac380891c834f03cc00b86270c660cfc7ef86870d0a2a9c00b81ed05b603cc04280d1008e18cc31782b100f2090c0988409005d06363b0878082df0bcc0b4c0170d020b6c33e83b521820ea2095c6e501771f84383401782d2005c31986271f8e0cf2047c68508ea10ec23b4017802e05a4004812b02aa2f3c5e5808303be3f5c0d28193034e3f1c004867f0cfa2f0c5d69059174e2eac163805f03b200ec04786e70fc61bc45f980bb17a6120c7828bda825700240958bcb02b634c2095c00902562f3c0ad8d428257005c1498fcb031a1a0c34383cb02d215240b7814f02b61bdc39580bf03d601e437a8c8903b23f2c2a48d0701c60eb409546f58906439a095c05f0106021c33f86810256063c0c98fd88257017c07f812b0e061efc37a84330e111cae0b480170d06)) (q (ReplayFast.packedGroup 6 0x36c5f7478f859a1e3a883c511220d095602c8254a1a311f4868508783d64292832c03b210d1ed628b90648d83017c36045e581aa1792004c0090f69319603f867f0106319287bc67f0d02063c0158fd5019a11840f48016a1971adc87b45a18b42432a339c6b30ce5402e023900a989707ac6254f658d663d923bcc2df0ef1441e0c18506a20b060c28286391e79440e03f808106b1440624d82e301a143fe24b8c728343068408e8872a1fb31fc43946d58daa3b9287dc5cb0cea0c9c2dc50f9861a0cea87bc397203d43d6014801d04ad43ce31c833e9f833f04035500d845e4032878c6b50d5d43be02a812697471934323864b174543ae2df85c3173143a658885df161925e62de85c512f1439e0798302a1cb3cf415287ba9617438c58585c512ed438e2e385c313652c1e58585bd160d17c601985f0a1bf08a4168825c989f03a46274255854a16341198254a1bb036c24087c8a1b718ec3f290d58b0a00ba7ccc6431f321a6a868c3d308a5433e2d19026929b08e44a645f181aa2fa40344045808a10741f645ef8bde033c2f850cd84260ddc35b83c8a19718a4310862f0c6a08f4860c2d904d942f60108410a177145c0e350b984ea0b147ee50858076035c84250b5a1321ebc2aa4ee98d363ba433050ab8da2198a852c4ff031542861288594a137420c25e4c6d81ae31b284ac63f1e6d4246267863aa11f1b647f68262a11b0ecc2aa87ab0ed142260ed904c836b06d434a4cc38c8e136c3cf8cc2a107158c84150878336035c048412b808604aa842c19b178d420e2b2869487830f04603507f8afa163a6a5cd4b0c1d2fce3b583ae87830f045f9507b86e6062a83cc22904de09727bdc65d1ef60c6a83bc22f0f8140a61659028954f09c4553480b9016197a1ddc3bb180d19ce3278672811f023c380507583060c341b34fcd9f9a425a366c2711cc1092e36d86cd0495411e2be85909b13411c6c450738bb61764838c57d0b2941be1688fc2a0db3f1482650698c861a6a832c0a308f1418e1c08f7ca0c31f547bc83189f9f3f3c33148e38c9e238a821c3732085417e01c806b07da1c9436d505989863dd27edc653068e3f6a82bc2f5076541563e8869ea09f177c34d47d18fa21fba825c3af20931dac3f8504784de3642686c3791a19410e2888183038141062888694a07f3e8484b4e5984ea09c472c47ad8a9e1e643d64f878d223e1a1c3c1cf070d40ee31a8639048540e6151829d206f0c34810c37106cd04ae06d81d7033213ac048812b204140d628881c6a06308a4169825e8ef71dc43bd502f846e104a813c499082540962d48f4aa043040c0cc8172a03f195c356501d86e63bda80bc4eb02ed405602f81db2145404e1f3863aa02313fc7a1500d85960992805c0e900f1402602a859484330864331500586f2070c62881071f19400e1048ff09a230dbc688500184da0094068419f8f42067a7fec68106de1a527f9c6550d553e8e322865c9e6f1af479b46118c22184c7d14ff18a2a15c27c4c657072e3e227f7c1e31a6d3f662be8fd89fcb0de405182ba9fc70fc41fc802e9fc319447edc6bb0ce930d661a806c9fb317342c74fd785961dda7abc0c9017a022c0428f569fa308841e74de58a2e11d26f1cde51bc6065c6dc4faf8a1a3eba7e7c7d51ef2425a7e6c74b0fbe19827e5c08500360224012825705793efe042808905753e9e1bb8085010e3e9a7dec7d51ef241f27d7c08b010e14cc2834fab8b8a19727d3c5150436070a7d2c4c509a93e8e26a831b1f431d2c3cb4f9d806601a27c4c6b70d5d3e1e62d82bc9ed30aec06380bd060515ee00d802504ad00662bd80189eaf12f423a4f538a3a13ba7a6c0331e8b01ac60d85e49e7f084c1e44f2f810a021c796c515042a070a794c6d509a93c8e0428087027605040de4f21818e02f41804f1d8d260f3a78dc2df047209b278cd0e11e273f048264eff85b23d2a11fc23f048218ea77ac68d0d121a0c189863b04823cf2602c3d718093bce04184830eed3b8e1408e7a9dc30b440ee901a9c7b07a41b081889c2b192434e4e1181ee37fe0f180d09bfb03dc0f280d09baf3aac20f8eb49acf126420b4d6385ae0c026afc48b0971356616b82a504660a6a6aac3b11a9f1d943b38f79214e3b82405c80b0fa5352e36987da9a9300cc3de4d45a14a13ba6a1c0f901d637026a0c033012134fe27584529a73107c70a412f81c211f40974d3781120b840684d33820204146d64d3182263e32696c059005d34ae35a86aa9a53160c693c6590c75348606180c10d5217d268bc0cf018609b400f8078880f1244203430581da02a217fc30501820bfa689cf5b0ecd34461c7830d06c9343628b80a3038d299653285c512a5342668483ce990b0df46424d09979a15d2683d0811a07154467fc7ab0fdd33ee3c887ec99ef1aec34a45f7893617da679c0ef097533c61a58676880f0f7c20943fd87fa00842034ced80a6119c1ec83fe99d314742a844f58a4a13d2672d09909a533861c0835699bb18d42c8858f00b20f6c1ff47518ea23d6c84b4cc7998e135266dc21b079133661be836699ab426428f8cd18f5e153a666c581005d13c628e84f0998f1e54661c7dd0cc1330603f808318fe13147b687a49977190c3304cb785c20ea265ac50f195f18fc34a4cab8b0215fc0174ca789aa) (q (ReplayFast.packedGroup 6 0x150285dc09f2175477e2f585d4a3a7059c0e04d039a061a7a14cc2991429344e689831aa3931acc7b2849b222d470609c813f038146b68d684dca37f124c2a051bb892a404c2305161895245828d3c51b0aa1464e1f18418934f1a044d3467389ca19ca87dc373237519ce2e886729dd73bac3304c838c8e320a834c57d21f5335624d85409297124c200494399aa3d2218ac51f209d0a6614c919306291f2e3d587ca862b0a6483483148d4b0bd44a1431592961a940c18373061a0c528d2cfe30b1d44ae1a486788d4b252c3528a129ea70c9c1b246a593ee0dcc186831502ce1a8485089fd143e28347a987a50d4a1e442c783e921a5252e4fb829905fe46fc335866d13ce252c17a8e8ea0d30e7c8d349e1805a41a24a2c9e105ea2512890c3490ce9436e06185469ebb0e447ae5009892611727f7c2332391164e2be85929e9f3d3c33047bb803e00b41ff4315862a1eec2c84d278c7e15f46934299853227da7a9c4c51ea51a962c0857f23a51a8e28b809f22411a8628b8021013e0fec8ba43158c6e16048d24299a37e145c1b9829903061a8c7f786a506ce0da431c8637062a022428486a1013e0fec80481c49fdf0dcc14c81830d463fbc24b85469fdf03148e04f2788ae11c2351cfef220d0a668df85170c7e1a0414c83f307ea0fec89591df1e4e3d5c18991d30d4600a48aa90db0bb1477e1b9851723a244ac14c83fb07e6474c32b90688d470dcc18991d306ca1a8c83451dd810e47528edced71c9e153476c50698052133c83451d986260d92895d12b05320fd41fd83f306e60c3468890a1129a467c32c91d30bb24552895c6bf237d4286043802523490a6689590a1237e145c1b9917523b2021404f862d0d460a641b251d98a2e45d48ec8085013e41a48e9512ba14246fc35f851722ea021404f8d11053344ac14c91d2a3b30dcc31a8639099e16540bf87baa14300b4010857f214133463ba851b19a129768ec8a5d0a36294a8ecc51f0a3a292a8ebc5c3146947561b3836901120c4a8e9c373062600bc0bf91a486270c4c18a802ea3a3021c04281c4825f020c0974f5d86d20d9c044862d1eb9473e1c883c8a2eb45d423b51cd88ee472e07784bca3930b5c14e4f5d8d6e0e447ae83691deb0b8c35646a1830646fc22c86a11dea00ba4d3c365134e18ea8e3c6b707221aba834c63f0d020c4c2c0863aa00f017c80347d18a3e1f448344217842e0f2a8cfc38f233d47162dc91c3893210428e0c0cb03e23d728dfc63f203946f60b384f2a34f194c1868373234d451e8a3831ca377060c8dcc30d073e0d9a8dbc30d073e0d928dac5cf0692139444951b393fa460c46751b1926246c482751a786ca25348d350db8caa436a8c6cd11071e46328d8c51f122546be1ec845aa35b1e743d251898d6646228d5c04f014946a68408b60a2e314748b851a7869243e28d2cf3d06ce0b8414e51a39cea09d46cb4f7d861a0e6c1b24cd99efa059c66c51a18c7a1a0418686530c7544ae895829ca33f0d1487c519d899227e2368c6d10cb9466e7a7865ea3330c341b6518b85da462a8cbc69308f13e0628b8f80a32b06c415e512b8b0244aa80ec68120392d962928b64a3270c34688838f0ca60d1c4a6833aa31f147c34d51058986451a64ac1f5192933362cb859107f633323cfc79f0c96130c28f84da9fdf0dcc28784570306441428286350c721eec1b3859508ce070c8c78feea3230c3432c833ea31f026410881c2a31b253487c518b83ea0eca8c4c64f0d55461e7a48a50a20b14441b99104a0270f948094cf786de33da8c2c36f061a0e3c1b35183823a45263089148a303139c73b517f891211728bec39f2227195c35744d7a226135a7b7c51f1edd45ee340830d1a51330608e8cc0a2f30f9408a823708c1326e3408c9aa2a703040619152a2ef1a6c2fe854ea2eb11842448478a2e700ac23051718a3e2d7a8b7c37519ed45b63599116a0e741cc2cb516b85ae0a8a8b4c02900560a8c0678460a2cf032c0669152a2cb0b840f483a899a31e8c668435982ce0d628b1c3f50f69458625880d0a2bf18f435c8694a2bb0bb41d94fad9f5a19828adc20501a1329e28b87d50fba42643d58ca6a2b31ad47f95157892a0b8c8a95155848208cc2c85153854600b423051518b8619728a7c3f51fb1453619e914b83ce04340c551498cc244563ea8f79213244528a3cfa109a9451676f8f639ec63dda8a1c0f9097941868308662a283172c83f504f8c92413a89fc39d067944f62ef8b54a277147428f8b38a273131463f8f6309a544d689a8b92a26f344c1d951358a3a2e0a899d0bf0cb9331e2618cc69baf375c6cc51318042095a897c1df079533de31e8cf6897f12fc331512d8aaa182c1d9512b84661652683c51f070207e46835129823a3dda893c5b90b9e104285ac11d03f242d47bb4cc7823a331a892c3f50b29331e3238cc69be712c41fbc3f708f137c61fd824f0b2937b66f68df30d3237c270ac5df1c29448e0ef80d0a2430fec23c511f8b7a177c7cc511d85ae0c0a88dc11d09b23e8418f511984720b7c15151178c9e1aba88ac4d52227186418d51118a3e3e62887cc870a9a355a802c51520092f1e06b8bc69dc301847704c43859a310a886c03d0125405e0eb9016a217036c048510981f6357a708c2db1c2113d626484f497df) (ReplayFast.packedGroup 6 0x4b4631f804b04ae08cc129869120161cbc15d4217a4c2085a952c46501de4a92967c21b0add4b3669e805924a14b2e11492c9858a097a963c0e124c9494e02687e8a4a318fc3f448b5823a22d2919c68f0d1212d48e7c21f0ae9472632c83429d2b0e448e4916d1eca0dbc35b8e94934f0d8c62589a69d2b494c8e744fb87ca13ec2304e6d883e3a5272ac49b24a136260f592329aff39546c48d7e9cab395413a82711cb9395672a827b1cd935de06f8d76a45f1a1c15b922e9aef038c0738d768403153410052c580ba037c1618bf6a58700b4012801f06e64762960c23118c50bde951827b05ed2f368c48bcd1ec93d46323851b1ea14afe286851503151dee1e9844f0ef60fb295bd02307b2005a713c49b1901373e95b8e271b9d4af6394903322194aee083810b0a094ae6348868f03814ade0cd8dcea56b0b441314b438c562d0a959c0d500d91be60e780e50df14ac62f785f309361aba957c2e305454ab62458416a55715ac07c856e9ba32eb401080789b9f37440ca8dce9c4f06647134b99a5562e644d952ab8b8a16f44d74b998b822e62951c03725454aa61408070a54f00dc0354235846a318a39fc37703850a6e11f829a85ef1cfc17b52a5891212e2951c27b00d14a8687b83c4a53f109c845529d806601aa94dc0bf019a12e26e6c08100fe373294cc197007a024294bc04b0b1e095a94ac0f5088a12f480584b7091211da949c6b90ae94a462be85cb0b214a3e07989e8a51b12441ef8418a097385417a904a8b43168477f85948bd3121c2f4528b8a1a14cc28243e78c6a141428483e720114a261059287872a04da942c345042604da679c46519e53b4e241847f090e3b4a941c4eb1c514a0614a82989fd7077c04380f91fd506de0ef8188836b06dc0da417580ba05d293fc5a91809040e01a8103032a03740b9924300d549f6191832d232549ee08181cb02e549b69368764a4f313943ec4773a1321dca882d105212d49de06f806c9f9b191c7e6527581ba1b0401a8fc0a4e74124764527181ce0eca937c37306cd49b6863926a8eeb05ac3ba526b86120d52934c4c309b5414e06e81fd20a601aa30dc3090c353ca6794865ca4cf16d489d4c4383aa310a8e7c6b7239d47ee05191faa21b03648865109886244228f8c51123e148863409220a4b3194c35c834924b1406616a90189fef017c7fb4a73839e29ca834c65120d148960e69224a4cb107c01c806aa4c71cb436f8069000e097a89bd137212d498617d82f901a1493e35a850d249d3d761c883cb05f63d722c1c5830821497e32a85ed0d59497680582b8a4b7047484b525989c619da92bc05707fd495635682e31dea0da4089818aa4a70f1c928c2dd1bf9493e2998570a39f0dbc8e74d139a263b222a8c1f90aa1493615f82bd05f20a8a925c05300ae06f2924c085011611da8eec131067d2f4e1b98087011203140638bd323b9491e2cb85910afe0ffa510c38114413f7e7ef8016a48b18dc314833ca4873fa436d45b38b6618ea920c3770436314291fc581049a16428aad155054548f60ef8f8ca477060409181c4a47303342008016a46300bc0bf91d4974705fc39ec1230e792dbe5d18b6e8d8b1b1437a4a8d861248c2522ca4520fa2a3291bc08701123cf291ac68d038d3a7e74f8ead0d323ac2914c08b245148ce0f88366a4630e041aa522f8dea1b1400b51f1830247c282dc69520b6070a916c5470a0d3f4e0658fd2a21700fc885522b83d23e3263ac02918e930660e181c7010e48840838c1900ae005c914c3d9005d116e22d857f07b21652913c00f0eed4896080812ca4470b841515221805a00a433f8f8d1f920334811d023002d3dae7b58318a43f366474782751ced487619d81470685486e172826c82f305e40e081e1022d3b261c083b09d3311642384e4d9c9a3b241d68e98a3f314448fc4ea59d4a486675e86991d8147e6266818123f2402428451f98a2247e4282845d030208da0bec17d0a09485e31591c4a4031964907863a9cb348046be8e591ca5485619f81110c75484e06080bf07513a8e7518eb6a423139c0b2520f861e483a904c13102bd48069049200a41f0c44017513b85ce09b2775c6431dd53ba63218ee89c9339e46cd8e911c1e1ee47244b3ba2762cea906ce771cc609c46cc520b83021422864c3810d3e43241ab4ea39d761a64751520984f609bc6c252079b3a3a4c13a8e7aa40b05440de5203814637925a1c63906752cee59d8525168548067358e591b1947fe084810b0c75456e108915aa3fb078c1d451efa3de39ac13c8d8ca3f7145c23b51f98a22140a8fbc349067547d67de865ea3e70e0470a50058412034404b9004a3e313342824b6f8c8a2dba8f7c27705023612633c4cb08b9115623a8c6708aa3caa883cec71d26181475c50a19d1e3ad43028ec09eb315ac2ba85370411351632c85b888af0dcc0c1836707360e7422b4cf18c9614942648d450d3514c635c84e319e1115e1b990a10532060c7ac80d108ae14c488343a386e60e8c0bd8366a33b13148ce4ef587423bd41b244b3896612ac06850d58b0643528f6c4c519b3149466c51eb8c3213ba8f4c4c519b31f543e987a31dce336427751e7830646128f2cc17094d478e3b686e4842f085c06851ad899246b427751e18c9613242928d450d3d445e35991172392)))) (q (q (ReplayFast.packedGroup 6 0x259406f8db11b6a36dc1528c388347068c06e8daf019a02fc62c8dc2834724e46df800d1b6609e44558dc512b603346e181a321c245766398dbc8347020c0068db30db241447e28ee1034636ea605c27905a6302a80cc23f0545256e0068db304f202c44558dc5090636fc49cd36f1b8522ae0068db3039207bc0f88dab20de36ea392c483269908ee21792ac83db038c06f81e5a63a36ba0efc0df254501160f081df0089068e0f681e9008b4da46d5400da63640246d58d69001a1c946e1400d9b5e078c6dd81e51b8a077c6d6804524ce37244e6848705aa1c14006816901be4062022cdaf03c636ec0ef8dad008a033406580c5047608c411c8db506da0d3c8ad820b1156256c0d187170ed224e48ae82b88e4b1c946acd3031b911c966b480dd03924dc49138003000a00dc7fb8db105920b3c3928db71ab236d2913c04501ba07249138069001e3c4a913c05d008a072406e87e31fba36b416a81e91b7542f606680bf086e42f403c4045a01207240658d69008a3d2c78d8db1244e36d413d93331b9202041678db71b5636e49b98327180e4db46e08daf269e03840ef8d331fed011602285a91b8d4dce6b48db904f636dc1df83b526da36ba787c2d526c501166b480bf01960a046dc8db706560c9c6d580451e1e36ba913cdb104fe489c6e35371890212146e08dbf26df10bc39a5019a03236da9b6c0451b8e03345f38be51b7216a493e5227819a032c2d285f28e4b01146e380cb204901166b492271b92011413f936d1b6101169138dc91ad203740e480cd26de36c401b80690db21b6c7e28725209a00546e185b51ace31cc2178dbd008a37029b7d22726da37229b4c9cd1b59489e9139358a6cf4a8c6d852279ad203749b48dad03d6371424393670392031402e8be717ca4dbc13f8db11b7208c477f832d064616bc31d81151a5a36f48708f19244e1b629b7cdbb1b8a03740e486e102d240620b7c0dd075a0a040b7838aa6db032c2da8f4aa6d70a941805369820a4d9c6b4800d090212146e08dbf07be07240668d691e3236f42138410801b041403f81c900194d9e6b480af059e0b541648db51b7636dc0f681e91b5636b46ac8db1006e09fc3f14d59873a35629b2d2eb01a20b6c9ac5363a63236ea9b0c2c705aa36dc6e480fb091e40f29afc111099d4d7623e83d3089d4d6e3008dc0a6b3180c6db5357875a1ddc38d90a302d20cac1c38a771b560d346d68ff7261203fc99d5355839a36ac0e783331b754d4e3008dc6a6a33e440364acf959e37229a7c47d269b4a346df534b865236e29a4cdc1268f10bc6e1534581e603429a1cdb526830a9417f533f8ab6370a99ec34d2677064c0c45339839e0b1c3bb533781020b3480d533584ba3e44038533384e24cc66dc832b1b6534b63f28d2ca65f2f9c5f292a300d236c40188231007200bc3f28dbca65b18346e3532b986e4342994c1411b854c9e1da8db8a64b10440618078a64718146e453218c1a36da98fc0e100d94c766b481571b854c6e1958db889f7124c27d5319864e36e298bc42d25f941de0409076a627180c6e352b584ee09bc13a8dc71b6235a4302872b1b8140266e1815b1b7130d627f8f409817166c0088c0a911b07740ea8dc509fe36b22b0cdc10b320b1400892eb00c60bb4651848108fe37246e281a701fa2efc9898dba8023000c0088c34834f16640f284970b6a168c6d98dc7058a09dc9758561111a03446e080f11ad2108c8048dbf034e1cd2804c08308fa328a0d3c5a31b8e03c46b485b51b6609dc2cc81a71b7640246de92b51f22315a989c2770b324ad47f686d92551069e07885a3092e1aa40d39009089115862d18dc70bda079424b85470ac24c4a98ac0ad03b236ac09e80711ad140261eb90090b46371c9758e551b6e118c989c60d1b814c466dc81471b854c3e0a18db8a61b1d44935530b8856433a6f1c379012e071a6e7cdcf1bc54c2606e81fc82fb14440be53078a2e11c2981c49926054c1631f8848a607499c2da802d08314bd60808ff6a4a3020497a4f4d81aa3d32903c04f024d47be02b812695cf1a645734c0b85a609e4651412d83a63cd43868721025a302c0b94e6589321062728cf1b1dfe0af26bec05324a109ce1398e651cf609c46ce42739ca209e41398d7c9ca3394c13f8d849b0708342b74d81a3de481a6bfc27304f236026bdc113031135e66bf8d831ca235e46bf8d831ca235ea6c1cd7f04fa09fc1398d829af309dc6bc51218ca64482980c34906714bfe07992fd809a01e297dc4e30a7d3dfe0fc8f7ea5d74bac2e2881486d3022c044808706d20db434986390a114be628a8292a5ef14647c452eba5d6228a916c0c9018a022c043922ca5d7032401392eb08314bd61668ff6a5d7032401384110ca216ec9754d138612344a728c279050209fc72852f3899213ba978cf5707ea492291bc30d246d4bbe0448087061a0daa976c34911c54bae272912aa5d30224043839f23314b9e0cb81fea5cb0324971c0c50a8d4b86044808706e20da28ecc3030571085e1bc8216852719f414951d586e2475414b91d8a3ab00bc0c391d498370d8c31d45e598361792966c41f25994b7e5a0811d12294b760a0833ca5b713fc79252d981c2037c68052d7a07a16e2130c22904e209825d7c059175e100a96ac63f0c7a176a969c19b1195) (ReplayFast.packedGroup 6 0x2c6015841103aa3cd436f81e31ad202c46d981771b6e370c2148435022236f20d1d27f1b8d05de014800d02ee0b640d140b183c635a40ea8f350dbe1c14367841b015e1e3c3868db7016205da386c41b015e1c3413c8c0b99be371a386c70d00d91e3e13a8c210e1b001c12e41d5821e36ac015800d17ce2f940ea8dbb0e1a02dc0e681d31b5e36b4089811508321e3c1978dc11a86372421893651b8d1e3e0bb8db700562f9c5f28419065e4c8a386c10f1b560d6e07f904c83ab043c6d580ff188905de0878dab00be02bc01581d505b20b6c16b8db31b7636d40ec808102ee406c0f28dc1268e10420eac10f1b5602bc07f802b004600345f38be501a226949a280d301ee37046b48daf039a41347fb8f3500fe000c36f8dad00d6044c08a841b08463ccc6e341a382de37242da826c82ef4174858900c8223315c6e3410f805605dc6e48e6502ee3724088810f266505de0bb8111021e2f9c5f281a31b6e0b5c16c8db51b661c3439481d50b3240a49878d6904f23cc46e341d58e1a05dc0d18db705b236cc030810d1b5a075403f80af06b63fe49878db91ad2037461c470d821a36b40bb81a31b6e0b6c6dd82d71b6a0d3c16c8db3045e02bc81583b683474cc495a81a28b5f328c0ba8c0b0b3200e46e38c051b79068e01581a3090237041c59312834707b40d181d5021a36b403f80af02ee033c01584190822166420d8ca283ab05dc06780c1021a36b4088810f0056008c0eb81d51b8a36ec5df8dc9001a2f9c5f293651b8e3cc420c429d9b7e1664946417782ee4d2c6dd4177821a36b408780ff00520df40bb878f0e1a0a7424d84950b5e371214ec1770222043c5f38be5065e0a722fcc00d04ee09e46db93451ad10a760bb810d1b5a043c3c790d906fa00a414e85f91b6a1a5c62145af9b7e405c1a785ae9e1f118422e850f0a091e3e0bb878f021a36b40ea931b1b66018403f8111021e02bc5f38be517ee3c3c23e8dbf065e4a32787c02b021e04440bb810d1b5a075403f80af263636cc030878f17ee008c006847b01a23c3c6e2872d06fa00a46e0896b01ea36dc6b482750be6166481485ae9e1f2f9c5f2847f065e4d24813478f8046003406981e501a2123c6e04177804600340bb80d303ca034439cc48b1b8116be14e8db486b712149a641779b9204346d681d506fa4c6c6d98061021e00a414e8db5045e0d3c3c7807f015e03fc39c902b0e1a3fe40bb848509d23d046df429d8546408414e43138b5e16dc31d40af815e0c4c7878dc88627126405782c100520c4c1518db5059a4d8a189c023058202bc015801d00522f9c5f2831306b609b42d9c5ad0b650d6e05782c1005204542da835a9a4340844a6836c86b717e41cf9039233102be05782c101fe00ac00e8023001a36cc16982d1058a0b2c6e48dbb1b6e36d495180d1268a35a4981834d06260d841ad8dad21ca36c469085f31b8a4ccc26684611b7e43b49219016a6672f9c5f2832ea63b31cc6e153039b660b041658db500520a8a951cdb305a649de24c8dc8a4c707741948dbaa44f076c0e88dab265236ba8aec02d1cca10546e4935319bf10d46e1438b88622eb20b7c481090a370466f8dbe81fb1a5c6d781cd01a602f46db82e7001a018c07e8db9064e36ec9b083ad02de0e2c6e3875b0b4a41447a59366a1c3073407f80051a664cec0df50df83b2414402f81e5266e36d436c800f0eee0b446d985b51e3535660ec805f03ca42f486f86d920a23f14826800f1f82356286fc1e517ce2f949328dbd0fca01ac20d84231b8e16a420a50bd83b2017c0f28003000a00dc8268db11fea3bfc2da8dc91f83120416a901a98b336ec0ec8dab039e30e609f8dae984309d493b4bab8b464a3249cc2cf051d22ae16e85f2808b180c6e4400d927200340228dc1019a107c1a0d15d1b8500360228dc103ca00346d98341090211fc23e8dc91b8a36fc0f781eb07be36ac6d68bab1ad222ac4e682791e6a371c36f930b24ca36f25d5c0451b820d0423e8dbf1b86256e21b873486830d0449ccd69217a370a1a0c0451b8207941a0807f0006003c6d681e703d236ac6dd8fc118890d060228dc10682181c6e347258ec2129a1a0c7251b92168c6dc8dc3086a0d02392c0451b8207940068db300c2072406682d3203641449328dbd07ae2eaa0f2c0e101ca07920f1c4371b85011602281a3a01235a2022c00d1b6601840e481a31b8e01146dd81e303d207c46d78dad1b8a037403f84310bce36e4610908b1b6e36f4162827500723f722f3c487090637244ad8dbe808b068c6e3800d1b66072406680bf01960b440228dab03ce07bc0f08dad1b8a36bc03f80dd0bce36dc49c8c390e361c9261cc00d1b6601840e48ef30eee36fc2438dc90862256e1ef90ce92730eac60345e7808a36ac0f08daf01ba068c6e3800d1b66072406680bf04ea0eb42f387258406152c25e84411b85179e0228dab03c236bc06e81e71b5a01fc0f78dc5001a36cc168806103921c6c390877724c6166439243bb87de36ba022c00d1b66033405f80cb17ce2f942f380451b5e1ee46db8db90776370c217909a8bcf00346d982d10392033406587051e6a05a4367893904e209d46d88db71b7230e46038f11054a0eac6d78db507160374040822f201a1a5c2f385991e1a372249cc00d1b660724065906f21be)) (q (ReplayFast.packedGroup 6 0xd3e0b68dc101fa00140f18db3058a40246b4827503da017404090772036166482881a71b7a0f5c0f29027264507968048d69000a078c6d9841b0f1d069e01c841f263d05b607e800503c636cc16290091ad209d40f6805d001a122c0b68e6525d603441718db50102069c80d907720a2166462b8f071b79069e0b6848b001a399497580d105d236ec1718db5201235a400281e31b6609d41a781cf083636bc4b28f91262905b60f283bb034e36fc245800d03ca0e2c1a78d371b6a078c6d9822f01fa001416290091ad209d405790290e5240ac0f983b7069a1144274816d18850e2e0d38dbf01060e2c0f283bb8b324ab21c5c0fd000a078c6d982c5201235a413a81ed0e650d3e6dd81dd039e37143c08dae83cb372400284312625069e94681e3000a37240d38dbb091603f46d982c5201235a413a81ed0b321cd420d80110b5e22347a041a787be122c00693650716371a07ecdc3262236ac23d8005201235a400693711b9203f46e2847f090637046df842f1ff62b3c1dd40fda6e237249888dab016e00140f6900921fe36f40f28dc1085e03f40d38d6683cb40246b48039016e00140f18db304ea11f420f931f1b7e1b642b0928c83c740246b481e305be36d41728dbb069e1cb20f1c1e31b82003424580d1004e4bac6e385a9086230520f1c00505da078c9908dc683c716a43ad4005a01235a46db80051b8e1b746e081e31b660b642d4875683c71b746e08db7001a1f040f1848108fa37246df82dd011603420f1c8150d9e36d41658081201235a436e8dc103ca36dc209805d03c520566dc8db7179e31623e0c6cf1b6a08bc16590091ad236e436e8dc103ca017423d8497093237146e487c124c6076c6d547c18102428c39d89388d9f40246b486cf04e234ca367c6dd1b8207946db8413001a36e440a845f134a11ec24b8491093236c46e28dbf1b9208a4041903105a61b3c5ef87c0902b36e436e8dc103ca36dc20990091ad201740068db501020b2c814905d0d9e2b9c40a80d108f6125c8518dc517bf498c80a8daa95cf36d404081e5201235a402e82dd05b637246dd8c591f81269661c8db68dbb36dc00680051b8e122c36e8db308be36d41178e651b92104c8068729205624e236ec2d90b5240022f3cc451e6e12f2297d0091e6635a2227c41f07a64c7c36c876d089d104e2cc80051b8e179c20384131b824424783848b1349104e209852f1b9216642f384071b7e40246b486dd1f2e36f236ec4850072107c3bd44138b3200146e3841317be0c046e480cf05b630146de85e70bb2101c7b286dd1b8244244d2cc4508ed1b768048d69083e43a22f3c0051815104e0028dc719be0be4209424b84e208a401b824b263d104e00285990bce36cc4d28dc1001a101c209849724ee37146df847d010607941d590091ad2017416993271b761a640ee86dc8827104c06849a58b32371c006848b134a10c4209c02708251ce61ba82bc8bcf166400682d90e724002002d0091ad24bac002859915ce36cc2f3873985b240246b487570e712b9e00292eb001a166c3ac8dc884c3098401b9350800b4bac8048d69015e00345f38be5202e001413c827f1ab236cc6d88db9207a08c41968327064634b46de84211b76372424b8491091610346e286b108e62b9a002d0171b924bac8048d69001a40bc6d9903908be03446da800505b602048148dbb20ba3fb436c8071201235a42108dbd1b8643fc9b88ee11b8940be80b8dc905b24bac006902e847b08f41365039a5d60034067902f934a4d6a80bd2eb001a1d6616e87589ab340246b4827904fe36cc77f8db09a6736dc6d88c3985ae4daa1c3c387031129de21c85a9101f345c20b47578eae12646e493530eb745743644757a02e003480046e1801a125c37082d9202e4002370c4971b6e1064016913b2645179e006901720790d3e6dc834f1b6e0b649aa80dd001a0cac6ac8dab1b82179c9288d33010e26922f3c0fb05b2003423d816f207a30e46e4434f859a0a2c040935501ba017400682ed066e0a046dc8dc726ae0d3c37085e700d51b8623d803924fe36f21a7c3ad0db20d3c3ab8387869a0e1a2f3c41b0bce37142d48bba869f02bc00686d90dbe1d5c3908a7726124cec6d64337a6aa36dc0f680af001a4c646dd83ad069e0cdc6dc832b065a0c8c6d5932f21c23c4a1a7cdbb1b6a021c6d69199069e203a19bd35503da02bc1a6830d070e1d6c0b490510dc24cbc19b8daaa02f03ec7dacdc11e6736e46acc32b064e0cb41918dab1ab236ea3c7c2c520a241743c74561893a09d416281ed00ba166400887770ac21204779cdc70b463722732cdc71b72370c22086710b461762651c3d72615311625c851309791cb66d780ad9b8605646dc40059ad203746d793291b5607b46db82d91b6609e416e8dc90b360b5c6da90291fda1b643968f3503ca3704056904d000a01bc20d8421211636f2621cf8d1b5925ae0e88ef281fb30e400680fd05ba25aa61cc0af004a006c01392eb1b8e168c218902e81fb36bc6b48db7159e11ec00680d10f7236cc07e933f08f600342a34acf85ce1ee46d9470d8102078e7da900c83ab124c96d4177891a156c2a0411182260454189410f81861042022c5b5008902c63028ace815f02c424b8dc5021e36ac23d81db091637040f280ff015e12446df80831fed) (q (ReplayFast.packedGroup 6 0x2b3e28a92ce8c8319045284aa7a3ae05d48a78a628d3b0f2c1ba89c88c8329044bb88390c8228ac11083450ae21a740d186cb13491a761ca8393096519063208a6d12ee192c92c8a6b154e1f4c77387df0ed6272434e8381144a326c31f8a628d3b1904536869d0bff17fc1d74aa78c8229b43258a4112ee2b3c2b584af154d2b3e2708aa7a2a228d24e6cf7714a119064bb8641139a138c5354a738b8a255a4e6cf890cae28ac35786ab06fa0ba41d38a5110723b943ef876b076207d42b884b3148119063208f891455269653190951391190688989770ad615bc9558839135e19048c48a6a8c8320e44bb92ab0ade15ac4d786ab0c823fcc4d28175226526be24780ac934b25dc64a856e92ef144c520496589862942365c8d90d0219fc87b86cb144a05ac52c488d874a407a40ac5cb1fb5136608e84d8833b04740ce47e78bbe2e823f1c50f08b20fcc23b47c7891e12f20dbc30d022606da3e0cac3023a23aa3dcc08120cd1e3e19e833f05ca08f2367c6cf0d5d1d6e7de8cba8eaf29445158a250e670e04840472d8986191c79447058d52389a290c1cd03fd06fe0e681be893f127c290919a8dc3195429b85eb0d551b761fa85968d9f1adc1e483c71caa1ab21aad0c70f4647ac1aa418f8312063c0f585028d930f8c20845f9805200b43dd8ccd080516be35e8ffc8b370d1479f45618caa1aba29ac4831a7d14be02e90b888c3163c2bf9174889f041c0c54413809e029a1ecc3e308290eee89a8b96871726bc2df8976870f43ac583417d8a6a05f21a7c34f1d06399c1388da8869f35fc6c5827f1cad0a0e2e28fab05ea0a0a1a0c4e50ca619e219bc133061a44fa142c5c51f561f9c142432d86f20702168c47908ea0f6423042a7843e15ca14ec64716c1097e83d836484bb12bc78f42558bfa182c3038e9c84730dbc1e441ed8bbe33c20f2c1eb237d078e1868d3083ab18ac31c833c83471af41bb8cda82eb16f453440b5892e02d20b7c11d207e13620b6c4c919b102e63ef82f517e502de0918d0c816b07c42a340b18c6e18a419d40af88fe07743bb40ad85d237fa022c467235d004e1bb83ca80231a2c91a400f81ca2ff2006c005000f03b41548d62800b003c0068db326c6001407d8dc1001a36cc00893111b5640246b48007017202d406982d5217a372403486d921be41b2006cdb9262236ac8048d69015a001406980131b6200dc00382d11b760b146db83b5059636d400880af001a0bfc15387e31b5a0d8471e90351f19004e00382d11b760b146db83b505964d0a008c007201235a40088db3058a0b4416582711b6e36ec6da8db11b720ed49a04011800e001405e90091ad2003498c8dbb058e4d847da8db6801f36dc00382c71b760b1498c8db2800f001c05b93111b56001406980c3018202f48048d69001e36cc008848108fa37246df83df1f8617e45d38dc680234c446d58005201235a46e08d4301f636bc3dc8db6801f00148048d69001e36c40088dc11a8603ec6d78db704f60cdc11c87c71b8e004c9338dc8802700140088dc101f64d62008d0091ad211fc2408dc51b9216d4370400f800a03048128dc7046209b400780451b6d003e00280c1001a05bc2da8dc8800f001c6d99319001d001e0098db7002205b40038005262236ac0e68daf1a86076c6e2800f0c1a181477980b0800f004400280d3018640246b4805d0eee406c7ee86d920ba001c038825f0836166420b416da62236ac00280d3201235a40598fc2802700449888dab000a034c8048d6901ee36bc0e68fc280234c446d5800501a6030c06080bd201235a402e82750bf209c46db8dc71b6203ec07b8dc11b5e073400887770db2004a008d3111b56001407b8daf039a0042009c00501a6030c8048d6924ca0d02007cdbb002636cc0078dbd000a030c98e41698abe0752007c16d001e000c9888dab03b2001406990091ad205a46db80fb1b82107c789806a82d305b403f8dad010236d400793111b56076400290091ad202bc00681751a8636bc1d6904d218a1c140c98169070d05d69968239000a0304364416da62236ac0ec800501a603048048d6900ba1ddc80d86d90e363fd40ba852f02da36dc6de81a718ae09ec6e390251b6105d69888dab03b2001406990091ad20174057800d1b82350c07d8daf1b6e27341d68a731b5a4cf4984416da62236ac0ec90091ad2001406980c3017a02bc5f38be50a5e36dc6dc8323065a03f46d8803704f605d421181a281fb08c46964013a62236ac6dd81d9000a034c06190091ad201748378aa704f209d46d88dc71b6e03ec6e080110eee406c7fb86d920ba004c93282651b7a16646024011800a03ec6e093111b56034c8048d690102003c6da904d04aa3cd46de86df24c900160088005092e489c6e2400582da370407e800503c636cc16290091ad209d40f286d91fda097413180070b324a345558dbf089e36f20f2c16d1b8240246b4800503c636cc13a81ed034e01c46de841b20d500460b68dc101fa00140f18db3058a40246b4827503da07946de8039083e05d40088083053907961a78db5011203f400281e31b660b148048d6904ea07b402e800d07ae079480d80831b7e124406882e31b920e2c2cc8011076f106c39a438b810636fc24881e31b66301444f859b1b8d07960f2841102da370400284992645) (ReplayFast.packedGroup 6 0x3d346d24a6d831e1422535d135170d13b60e584ec935f03e44d741038396040a534c64b231d298e04092c494bf035c94c4a5981be4aa23b8c0290ee11d5e31a87568df71a0437d4a5184ea3b8a1f6c62107d9291e07d87c6896b1af456742a7896a0a9a1a0c34906811b167f386c49483035494e4a3580664aca515c4e1246528962448cf2939b065493d49a5868a4a22339c0270ce5185632d86148dc31ad4370496580fa37324abc1e71f61250e33e84990cfe3d04640801691b33e3c083868721ee1a14043802b204638440e382db216520e621885da87430e8492a483786e648c241ac31124291f0e1ba924c8f1719448934771803a47e23abc4cb242d1bee3438c188ce7006c5e9466d8a1e3a6230ac64316dd182e2809178812b02546f945e395e22bfc28f8af88bc31cd4845847489ff03ac63541e589fe0792276c0d725cd131e0f48d36897f18ac87943ed8c5218dc31783d88733144c25781f787ea11c20b6c54f09da12742259306802b298c00a81f502d900560fb801482db298c52389c912ca19b4535816d14be291c33983990cc61f5484c8a2b03ee00540fc88d909aa04646868a4083ef19cc33684bf14d5005600a8a6902da297c2aa84a31482453c51a4015873228ac0b68a5f0c160fb40fb84c703f60052263c16d14be0e64515866d14d619cc3058a4103f223647d187db0da60bc42f1860f14c6127425189c922c628d21f6c16d14be0e64515866d14d6291c339860b148207e446c8fa30fb61e2c32285e113920de4051859d0c2a329a00ac835106e406c3b886fb0cda29ac339816d14be0e645158a471f461f743d58757002a28d42518555148227240fc88d906f2028c52881218986329a00ac66d14d619cc0b68a5f073228ac52386450836182c0fc87c307da005426381211e511f0e3368a6b148e19cc7d187d52132010c4e647578cda29ac3398a471f461f5484c91868c1705b452f8399145619b453586731f461f743d585550c8a182c7d646f983f24232339cb070cdb19cc3598a6d14c61be451a85d1134a29a42f789570bbe17043368ec68df31acc5368399145605b452f87c314d217bc2df85df0c92294428f87570df23b72336c66f0cda3b6a3e1c16d14be128c3598a6d22820fa44a146738ce6290234fc51f20a919ce53186730c7a1a7c77d89c88d3f0e64515816d14be19f4313867f14da0d2452c86750a3a1be2339ca63073228ac0b68a5f11b207e489085d112ae28d417a84a321190e660b68a5f14a20e64536851f0ce629ac5208aa71f321a762fe919a8ce729441cc87c314d90e66520839914d618f441c8a63174e145c28788d914b219cc34f8a248ce729440b68a5f073229ac0b58cd1094619cc51a44a98e3e3fd43604399a19629440b68a5f073228d48eb84a31482298c7a8863f139229642878f38873329443238399172e11ec2f58a6902ea3e8c3ea90990f46291c2618f291e92010c520841b14a205b452f8a630ef612a476f8a5887330e6416e8a4102da297c35b8a510d3a146428d86af14b218742878ba79e72272234ec16d14be294432390a903ea1a725cbc9a50be52aae35b836f1eb91b3e35b86ce9287291c4a18a5094e7147482a44a98a1e453c1fa85f309523c9a4d2ca63229e29024bbc6050765112655584488f63173c7f0475794a21d5c5358ee50fa61e643d847578eae28d452889770fda1e743d8497794da05b452f8315236a29a23d8d269148d1d5e0b68a5114be29b42518f8314d61f0c3ab87b10fdd1d5e5158a6d02da297c18a90810eae29a41be8651069243e419b826b0a8e255c061848d05ea0c0c74647c382da297c1a587c30fde0c545348fe10b96298a3e1c16d14be1ec63cf8a468b370ddc2cd46f982da297c2dd85d10b96255c51a8a6905ea128c82785df0f86183a365c26904851a7e1a38e9482db05b492c8a6a8c83085428a84e32525115632583810f62412434f41a38d7a14541bb8d0903450f96289829284ab195c8dc830d073e45320b6c9c904aa05b4536853314b2294426486470d6a19f428c8a730cba1f543d184ef14c6290431f851319363bec512816b11b105b6539816c871b14547af416d84aa1464405837d02da28941c08a2b0d7a0f9410d801306ee086c28a825512ee2724520867f05f2028c22a838d03850f96365897682db095428c8f990bbe29a4405837d0cbe1a04186816d14c627246938c4b204105b6186837306ce060c0b68a58878313147d284ef069f04648e9416d82da294212aca410782181c30585fd093a272453186410d6a29b435c8a6b0c861af4515868d0d161a0c2a58835106e20e44ab8fab1dda3e643ef837d07020e0c23f876b144a0ecc18681f501ca1be481083650ada1d8414b84a7083609542be8d271be2045401783db07ca11c212ac6070bfa17bc78d85d91d8e09540ad82a5069d0f0653186410d6a29b435c8a6b0c861af451583c1229e29a40ba85df12ae0bd46a58faa8783291c32086b914d6475c51a86b514da190c8a887db0fbe1b4c3b589a50c821ad453686b914d6190c35e8a2b0d1a1a2c344868312ae0bd47d6860f0f620ebc0fa85dd144a0df434c856d24320c34726836505ae0f024d2ca350c821ae453586b514da190c8a887d521321a2c2b28a511e920fa439a847092ef25dc4d24b0794e629aa573c3e91fb1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29923d4c7a9054d0c4618891dc8083196c0208b988ad71ad42b540418082196c97585c5161625844da8c599a6e320a4b0c9610082196c58589a3868a13840d149618b8a266c4b685c5131e171462c8ee51ac625841be830d06e629748f689a299071ad428a84e11b66360c2564c598702358a020c0411bf1204e0c08c58842f126c10b48118bda17ac068422d872e3722020cc830cb629942e2899b0b8a25841848813102216f47728fcd0faa3de483e898f00823b943ea90990c8e130c08d8f490f9e0f541168018875f353c1d74c838b8a377c701838f19064612701cddf0b8a25b42e28e071c0626d2703c373073e46e4641ca5d02ce268c641899a9c070c342e28d6319760df43ea8a5d24de1e8c4d18167133645c49794d6399761f7c3b58d631dd5380605084788fa319642dc840d0be9181e098802e8bf7181c2fd87d09bff0e540684de1898604748a34ddf9bbe37826fcc5c5135137ce2e288b69bc317144c74ddf8cb617145329183116d36b628b8dac95e7178c28e852515e537761bc8ddb8146145c0e140138d7a086c00944b58d7a3f420d1c21b1f4e068c25a4da98a2e36a26e6c23f0541372e8a58342934f0e441b786571f12432c4d38d109b0714e46c1419f833e13ca6e4c657068a1b3a6e3d2b10d5937168e780d08ad715ac3554dc38caa435431d4d8d8c0a36326a2cd45038937067c6873e9b7f04646dd4d37874a34da6ded20f067d36ee686918b12e1362e1bc8d8a8d630b9c35846f38de60ada6dcc6390d913146801820901a203bc6284cd587221adc8e38cd50d5936ce28a8db29b6f0dc48dc4db583f2415a6d9c6b51eb1319e299928b18ce141a6d8c11d220930f661e85069b5f033494d90029b5b028c68687b523f63fac0e24dab875e0a2c1768fe485c30a8c95782e10d5936a61bc80a323f6071422591bc934b032c05f83011349369610a8d0c9b17028c15e4d7f86ea0f3a6b4c5331f5e15ac6954d638c060eba6acc21f249d34ae2998d2a9a970e5c8664d45a47a071a69fc3611fa931b607b911c98c309a46a24c5d8d7a08841e44c4f84de2ee253dcd751b3615346cb4a5d86e641d252acfed0db23082526c43d0b2925c61bc80a3057d1b5636a8f48929b467c626429b8c760d8c14d463385c218ca2dbc4a314f5164e78d90f889b3160411885908953245c48785251251077662e8e46836f313c28984708257021c891407380e616dc14284d914ee164c805826904d612a4079928f060201e41d58fdb06ea00740248b0b036e05140ab8411019a122c248849703ba0e3c622818912e204aa189ca5d149a29520eec33d061a1f0a0dbc073082229dc2db85b509b2122c2488497036e3b640b091db06663b2c7278ddf1bf2077484241b7827a0ee4109833d036e0c4a37ecb0b1a4512a6805828509b229dc2c984a922421a3415f8a1489530a1478084d914ee16d403985931616441a189c12b18c2017c2548ed680e7056c0aa8345069201cc805828509b229dc2c9928f16160ae42088f01092e15b48ed8a1080e701cc3118313129a1a4c3468c9b22310c4e1a2894d201631b2039c73500e60c9c00b8323062501ce992832700e6007400d900b02aa053c14284d90d221a3c0e386fd1a7e0af48ba89f69a7f402c1a2894d0d2231b6142928f057d1bf634786250d2231b416f873514da140c6c486fc98db0d9439a8a6c982f120424384851da11f26823840289b301342168079021f0f5c216810e850b012c118828500f203040618f4b14ee41ac3e4431d89b2047418e4ac396762b0a56bc07f200d25c671d8eaf1c96376c0e9803f032e31b2424c37106c90a161188849009609b4067921b050a04a4216930514ee34fc94b862f24f9191623e84a7182e024a254cddf1db63b2c6fc8ed501b60b542544285885a08c453b82850f9208c4025826d0262095c0638cab252d0a1653b8849068208c490d90c1085a091412d80631a7e05541a2815b050a19147018e13075a3822322c42d14ee212411890c1243634fc0ad913b1c42180c7034285850a2b5c4b785c51c3d0a164b88ad90c8a0a126a1c5df137934fe92292969a6719fc6994d378d6a497a699c63b099b1334265802e9a133b043028e8e8f93012c12b857d252d04ae70b8e1d1b9638046f08e2302563862254c03b0f9107f625481fc99e7042c6938256909333cc025884899e710b47ec4cdf980e033c60c456b8d6a43c42b789af0ad5336e87791ef0b2933660288256851f08bc165828e859b0b34147406d80da28d401a800484bf097c1b64ca7892a117262cc4cd022d2e36044910094c302fc06684bc949b29842928a4c96cb2d945c64af78a3a146c57b4c578d5a39543574c43988606f2622c1bd038e14449154069806a03740344c43a06a255a61cc0810586406a60cc0fb09791f9e3f38ba4982b028c8ba4be58cae14cc87842d182ce2f9204dc09b0d260b42605cf9325292ff6078875c97e717348234be79cc63a3c1378e7697cb49b41d84bdf876242fc32f4bd3a47e46925e7c1d505ca12fa5cfc059173d2e9e0ed8e3e972f3d1c8f74b8781aa3e723e4c47d0f912dbe81f8fa49637035c0494b0783f23b223c7c6370f1d2bfe31b831123492be6481918316352bc68578014959f065476448dba306236a18ecfa1063918ce31686250c6618e480c4aa79bba) (ReplayFast.packedGroup 6 0x342694cd2921aa48025b2c181005d2b3e13d8b64951b2a3456790969c33233c08e89fc9c2f02240428f689c27402c15f4e078aee16524bacfa521a604644ba4e038112021415e4dc5a016361203ac07500b536be8a7928d073136a632d85d89b4b402c62482be9aab14cc8ac4d3f87e619b2690c58d0f6933ce4b88c6d1b1533962ec8ebe999b11042ed4c81857a45ac15f4c618f6a48a49014be3819636ba4b0cfaf12c117e601285f895f3106c57c420181ca08021c6c6bd07192f4e2c28c608ee307a469f46fb80561dc2319c6850df514e635a853884bb15fc12e435f86be18ca5c8c687057e0e2415e4b6580ba3f72297c0df0a5d04b6082812c8743032c1d045f9803e17e257fc0e32671003e0e8800e84c309c41304af988464b3217bc0df05ed08060e88200954f4b848ea4a538c5636e2524c0210142015c8ba49b99e1e11c24dbc09f00b5268625e8472933b086c28a9241020e1cfa4bac3e91b51250e32a894292d31a3415b49618a661b8435a91590bda400a182c2b10609090e14b8242928717b42dc475b8caa25822e1d17116c916f602a802e8ad70de44b882bf013a491a216c63f07c9109e0a6815307910ebe79586aa83c7078c1a1431386f232ba12ec3f30b1d089678d875a82eb3d244a040ad8c7e0fd41f282b504b901060568041072e0df42b582450b8605d42168609075d01062b585c312860894056865700824bac2dd85bd247e2bfc666813106863c6c77f84271fca0c4a2dec5c30b79250e020824f0b7b16f450d4223a4c2088c1ba83ca8b874bac056856b1c060164020863f0afa170c1f8867d240213041f4914f048a2c5c26987970f2a1d2c3ee86610c26204e18c80148fa3014402a81c68f53456c0e345c38ad6380c02c870b25d602b42b58e0300b216ec02086570e0e09a4128857d0cfa18fc1f99201241e00bc67981150b86145c0518be28b8717142e146dd86ea08b22b5c0411c2e08942dd86dd084d14de64185370ad51c1e2be83d7238912ae32b8dc70d5a0b9c1a1442d8b8a26e2213c5bd16651036098812310250a9e28a86bd1ea908362668502815b171405641119c263a3a056c9b725d612ac0208fd907e2385c02c920f0b7619642be81110c7e1c1c153923f17a634cc206820d01591036270842d00b2482467984271e1502b63d4865925d616ec20684271f16034413580ad0b710a9e70b84ab0e0e044497580411fb20fc402c920f0afa196431f85bb04a213646308e070bba250c213832f098202b428c87d0815b1384153856d027e02b41a147d19dd2330c4d047078222138497580411fb20fc402c920f0afa16ec383923f15f22f4a383d2eb1fb20fc402c920f0afa16ec3e882508957385c020857d0b76163c02c870b0b7601040888e1712d248fc255857d0b1e016497583f3241e00bc2dd8041247e1c1c6d285c38b8625d2383ccf3029e054c38349698b763392255ce17008216ec2be858f23ae339491f84ab0b8625ca255d2eb00b201041f9920f0cb200bc098833d06fa0c4414282450afa044431f8a53095605740fa82211aaa25a2255c3f30a260164679814d0d0643fc20884ab0ae11f4632c826918c21f44174833a92d3170c4b441118b8a04444ce49b98b7a25ba4cec5bd137226ac2fd899c936f16f44db4979818231aa3adc26d05b20ada189c5c50b7a2e4217ec0c1019e12ea112c5c312f104461128e03085a01041128e0307f24bac1f8920f02220bf431f85bb0cb215f42dc8943065e10348a78c811b8a133412689f685fb18fc2dd86590afa16e44a1832f081a4bac17e8c81207634cc6e24111a5d601041128e0307f20fc490783e9229e106c2be86590c7e16ec134826b005e34cc098853f1c3a1c1c90091ff02221034260920902c6456c0fa8345064e13fc6908591048a29245538e1906261a646aa875a9c3b08942148e029c3317144de4e17808215f42dd85909c0716ec83f8040844b01042dd857d0b1e0f5c32d84e7008216ec2be8e030b1e1644127923f0cb218fc97591c5005e0ffc907828514a61c1c1a2920123fe1afc77e9209044a1b22709c2811b3125a62e289689c0f15f424c8c609c0701042dd904719cb15f42c780590cb209447ca8ce49bf30ef42b84ce589b24712666d2eb0b763f8c655858e992b160413680b097fb0d141ca8b3b82660ce257cc1310cb20cfc142816305e633ca529c131067e0a1438391ff02c529261f48b3b15f2292436a8a52967732ec77487d519ca2cea4bac94f115b22b48c189749723255445c91831321236e31b862911b52b0e97585bb135f165c1f98ccc91d7146c5c8416182c62ff40b048db867e0cf426c921a844b030c06682248eb72b0c189911b11b61d6c475415f935e057a29cc657074e14e43574a5d992a297211ec50d0d2907560ea823c96cb2d945ba498d840e0f2245ac8b5131937ce05f90da9bbf014c0e34dc9811e1b12594cb290675371632c921d0e0e102c32c834326be0cba6d9c3a501a1360e1cd839d01a12a061eb91c291bb23740fc8a808b0716e424b8582936b0adc66c82ba8b9317244da4c45803a02746224d6983e2034264acc952085358e7c4849b2195353e186838f229a46126a5c3451a95087e10f80ac9907138435a8d83095a37124b0c50d1ad108e61c78238808317144cd80410b8a37cc32d898f198e)) (q (ReplayFast.packedGroup 6 0x4c41a183a524460af415b80970605090e00883f907e205944fb80410cc6045c740920f07d2195c33e87d5213218fc31d84c10779045e0bc894d13ee0de4008811702ca196c35f82430b2a3a04133862f062610f62ca85810c5218dc31a837900ea32ac098873d068606c491182bc82f327dc4a680110486165431a92ef061a01d45d18caa8023196c839894d13ee05e408b81650c7e196c3dd801106f217644ce856b22d60af2008c3790cae19f4186839f236e1f941e1928124ae02746e382bf18da0042196cf3b171905e632d811702ca01044a686bf13ee0de471186630faa42640bc83e920e505e658b90d31649045e4a68515022e19f435a831313ed045e30d894d0a2a059408b89f706f2090c74082670b2a160431486370c6a0de403a8cab024604c40bc844c80eb0274092807484cf099c112424387d2010421e8662822f186c4a681650ce627dc1b98515042a045c1218595195604941964243861a0fe47f18cab04ce090a08bc373061a05fc09181311dde045a322c0db0c89186e32d9073129a145432d89f706f2085430d85d9248d186e0928dde865b0dcc19681c702fe027465542e39c7a15d212fc657061a0e7c80f84ab1b8e04c4171825e8b27195c1b8839f0b2646da30ac6630faa42647a48a39230623e2308c4c30c3511361a192230e8e0ada1dac7c11459083e0678f8482cb083c5f98164861f0ddc1a2844c83c7255c0f14165861e352c02089f712f20e3c0b283b507d2185432e843d8faa426463543b5868a165c2ca85a10c52160418887c3010a3b420b2c979071e0e4c4fb830f04260d141078377076a0adc8aa843f087a059408c80410c2125e61a2830f250a25e46a58615008219743ea909907d231ae58b8f4916410c3e1078bf318d60c3a1dac375076a0ada3c7c6350c5e1e3a5c8c6b716673e246b18dc30a81293668891851e36370246dc595087e1642187c20f11b62fcc86586570d6e0d1495880c705ce02c419d83110b2a0c3c7f148db841e2fcc5998345041e236c4fb82f9192a2e4246dc345026e050446d924514992cce1078bf3068a01042f78b17002a2ccc308811d1d8233962ef893698d70e5c1be80410c2a19743e98ee71666385459b4b97844a02c25c8c595087a16424a6c04112732c5c00a87378c220f9e08e88fe876b16542c092228713005c1da82f2841f196c1f389f7041e41cc3dd82fb25fa3d1c1c480410e6e0d1410992108e6f0464308cb170c220052319c6630faa13e684c83bd89a62c5a1c4c3770c7e1af428a821b054e08f467285490c660e2402286f1002e023c1158fc9051a0ccc1e2872708121cdc49c420f93ee0dd44a6857d0b2a0f9c17d8c6b057a4bf417c86590c7e196c5cb87bb1e8e0a8c5c8820f230a0d1419b9211031613e41de420f868a083a763d1ff19b537068a58338929b0f9c32d89f706ea0be44ce85d9057a39442c891550c6e18a41c79185129a0d0a4bcc5950b2e168405843e787ce15f44bc837713ee0afc2ca809d0e1525e61f3857d0c7e27dc1ba82b7057e165402987bb07fe25e41ed917a9b530e5c11046cb861e1b2a672c63f0b2218bc34a445b88b6005a4cec5d920e6014c92343e7868a196c1f384e70082339202dc05b005d236e46d859089ff086c28a899d1b810f9e1f38da90b2d0f9e1f3837709690f9e35e83e7068a13fa25ac34509690f9e1f4804107ce3b1c1108397143d0f9e7a3863f0cb608f4286836f0bb2491c2c88cdd00420f9a110c221068a04da763c65f0faa42647634207840e4a1a27cc30d09f2461227fc375057e13fc1e7420f8d7a16bc8c28239041e4afa76ac3970cae1b3a768c581195602743e14ecf823a184630891150cb9398e7318d9904f63a3a766c5e5170d3b2e16990dc8de710f427342679e36099c3794dcb9b9640824bcc7c312f20a8a764cf1b1ea53b1e58b90d313e108f635e823c9d3b025c6f18f1105753a66603850124053a5e8b084789d0732ac6994e818112021405e80c723b1370e32b80cb074e371a6d9c3a71b6529b62ad84b3074a43c21f3c3e714da0624066845c85fb0bf460343058cfa370a170c3f320e501460288304847f19f411f82e09cff12b42ba4e6d898a130c4864c158a2e30526accfaf1ab238823e5c4a30a9e1f2c3074e67987a165229bc4e10a6d096614882590d5930f63f29090892b125461e477b89461dea67dccfb1f49399689e8b5a965b19fc8204ae5965a2b9271cc6b90ced08f633f823c97032e4c28f8b7096e71f9c762474f8e9e2e02535c1db1c710eee89a83bb14d6146c5b94e4da0320ae2200c6850cfe005c95b84009343021404580bd019226826c7ce4d1b1d386e0e581cd078a3f1c2044da78e1636826b8c02b0805260625189809a73386c69c8d709b47122c25e4da19b42368c20e841f1b4d368e6d184211dad395e7cd8eff078d36867678ecd08463682727c5b51acd39367368e969b0f361c73f841f1d0113e627c863a880311e42004e4b8b4e1b22582c2a51fdd2bde2458c1895e70f8c11b86c88bc72bcc2f18af71609001601a8033000938fe06e82028d8b1b141e34e3d891a15ba71dcbbb1ace4622633c50d18cd389e2e58fe09c4719fc2888cae9c4314e432b850d1c3e14cc6958c3d092a1174633802b0311387e1cf8be49c3b195c6954d598a721b8469b84b31ab2) (ReplayFast.packedGroup 6 0x31a47f2414b821a1ed41f9851714d2048c263410d842a052c05b82110b42084410a814b247e043470f414b8a2e4bc2086c21102c637e410280b70146145c1bc863f02460714086817f022a06040898c81196e3054781801707ea162c77b863b0296199c0b0416384220854051851706f2052c0b18149038a145c97880b7014633cc6058f931e3a0604230414b842a145c97880b701460de40a581c519e63c742cd818102fe30541fa914319be033c8aa8fe482c708442f382150a2e4bc405183791c3e048c0e28181021a30540b183f509cd179e05b82150a2e4bc410885a199e6166e051851706f2163478e923b182908461088205042a02dc051851706f218fc015825d07e615fc3f191fb0b2a3fec244872b0b423bdc2cd86bf0bce0a5408b45e7842a1afc0158d45026a052c7928657074a1ac419c45a18d0235140a582f28b3702dc2e891431a4233ca263c0b71e3a33ca05bc213016d12c656b87e316c902de4d38dab06f2376c05b858d0f6a1cac8fd84890146145c258834b0ba245bc35d859b0d8912c605189a71b5634341bc8ddb020e3c743f1824f049a02dc2c691fb0f6a122431f85e7229e12c426385a117fa4982263c3791bb63f9426392848bcf47ec1bc8ddb0c16343408387b5091217642cd8fe51832179c5b5915298331a048b38f8e8b37498460c81e90d7a166a4d3cdab01460de41098d0d1bb6041c4d38cab0b2a0fd428b8c6c816f02dc6d5c08b017a03247d3920323f60fd425e40b7842602da1a9c2450ed636fa168c2d10232425c3a08f79208a1d946d5835285a3145c05183791a1a07140fa82d086ab14740b5835487ef45841fb8c609ea7037456a48f195d228c408e88f09ad30f4c29a91e3012112362468d6897b702045ed49cb89d214fa468c8d113951f463e882509ea3435c89742e18cb60b840084c919922325a7a3c3770c7e19f435b8ef69e7f0a5414b86a109663182799d12915e93cae12290728473194c35d834704723dc233ac6510ce91cce93987329daf3b5c4f14f298dc214e469b80d09e4f1dac3a58755151928865108a269e3b093c126802e9e2704048444005800a01aa22ac51f08a9365606e80709ae70b1483c422984524af413792c898c71a3417f873108be0af25b5c681246e318a14fc299053d29a6042808b08e91d3e6ca8d9b09d635ca2e1c74f0b862daa26dc4c30c92147c53487ed0f3a136a788c735255a3e5c2384f0f8d7a3bc631f8ef09e170a941294f078b46359a780c47d0f7d3bf607a80e908e53bce3b690d09ddb02047eb4e43807201ac96380dd1c851d3e2e1874e917f0bd445f49dd92820bd44ee4ee3819e3eda770d01322fd35c600e8d709dbb0b6c4244e3985b63d925e6c6531c71291e5238bcc9db72eec6b386aa9db31a2c78e4b738bde14fc1dd8b729d3b018474e4ec58a7e17bc87485e31d8932de65b8747057519d62e586749daf0bd44a34ed5980e3f922c2c2970b093b461be80169d3b08bc16587b89d03160464040b784ba02dc70f4e3d86f2028c5334e23a43644ec7b248fb8a3a23ea70fd23f005e093c4d7401f803e093c05087c29c2b17447ed45818b0209342ca469d8d3a4442707c67f0a1e45ba6fdc6b50a72387c12f4df98c7a19f43598efa9bbf2eec946841507c2140a6e1d28d255a3e5c9834dc18f32137a6dec269099936e608e8fa51ece3dfa0b6c3e902d9132e22c84ca868317441a04dad8a3e33fa6a7c3ed1f2e163a67fc54f19fe413a6a5c04b028a36f2533c51720b524be7b886bb1a960f22336c92f0cda299a6a5c14126012d4e1f983fb241d19b608e8b528997132c336850f0b56140a694c2ff1616176c72e4a4d926a04745ac49ff871e293432c8d4e932b04744ca48d193fe04744684ce986ea3b520eac6530c7a075419c4c959ac615047c4498d86ee0e544c64239861a0e3c96e8238934f0ddc10989a6990b0c341b88ef5073e371a636c7350bc211da5c0cb81174931ae042808706ee145c0e24c63861a34a2303c659241e487419e82690c0d311614b92c294db14e432b8a6c97c743d48774ba38036009c2019248971b033c2084b3b874e2cea59ec04d08050fde28b809f07ed12c62588f80965b10d42dc4ad7a2e63e3210bc6b706ee0e441d18ef5238e085c3564a6b95ae29ac6fd4ad783a6075c7074a398466318a516cbd51a9230324d3c125217526760169130869f425c1a7926a8e7707ac5f1428f8e760a3a4bcc8cf1d9e27f247dc51f1219113600888fb089a28f24abc11d167925363ea87df1ef2431c3b58a8c8d970de46d645858b0a1b2a3f2c6bd1bf1088e05e82228f5347443d4429b9ffe0a6a39ec9a723091a7e1bc8c448ce7074c56b46338c961a7a30dc37525de08b230ac36f246e08b22b5c011165d11368c18b12887b496c58943f98bb6348a1decc8519d10c4617483ca8487021c045850682f30ddc5964011802215f44fb859507d22fcc020817904860de430a8b1684871eec64080530e1508361bc8e2282f300442be859500821a041868d2709820fa43194165818636e208bc373236d01d6914820c802325344fb8379002205940bc81170486099c2ca85810c6e0de4740865700ea10f4655812302620c441a183a524460adc74e8302848700441fc83f102ca05e44fb894d06f2045c740920f0cae099c12185811956))) (q (q (ReplayFast.packedGroup 6 0x390400080e91ba60d440cb819b1c52379c0898049024d025e182825d1c82075c0498e75012e03cc7358f810c0a39f43828e6f026e0eb4558829b886e39da04bc0971c52064c1828e7100020974720833303ae024c73a80d31b0a390c01c8bef0db21b7c8298dd301761c8407681ff1cd6152c1d68f3b1cde13a41988173020a381204bc193060a39c4000825d1c820ccc31b862d0c72075c0498e7501a6030465e83531b0a01747218bef20a2374c0768097013239ac14d90111cd239cc23e8c3886a7064c1a8c3051ce2000412e8e410666024c73a80d301e603a47358dd322161bac39086051cfa1c141758e6e8667073c0e68e6f065f0cc47024305a1fe39da0c1c19b03050aee0818e28855304ec73b425d8186030405f8c7704ba374a151c4e921a239ca147cd8503ae29046ca8dd301da3602146c47d1ce5060e0c18de68003000473b428b889e38a2087c37d075a2bfc09b8856800300040498e75018632f465f828b1cf6043c6e980ed03031834735410f997e32f40618001051639ec0498e75030239ac0798d85021e180473e828d23261a9c786428d812639d400081d701a632f465f832f0b6213ec739847d094e152c6f986a90675060600080931cea32fc65e80c303020a2e21a8e4b177500060498e75018632f465f8e79000215347208e7701ee39ac14584351c96105a145c0931cea06063068e7a826b04d4702410f8f0e075c8288a40801f181473e40019cf200040078e73021e374c076828b1cd5043e73c8001001e39cc0eb810f0dd241441458e6b01e60602087ce790002003c73983df017a043c6c280f301e239ac72082c9058639f47348ca71e824434832850f1ca6379c95d82330b79043e0498e7508fe075c069810f0e4a1b8a087c1d71481003e0498e7508fe075c00787870f0a41440f99033021e39ac07680f30302374a087c1d7012639d416382c9058639bc73e8e69051a374c1518e7119460a3c0878d848547434488584e909d6064c3b88e28851f294451a428d83ae03a46c2828d14b239ea146ce7d012639d4651935d1ce1003e0eb80931cea034c2534001812639d473c80011ba603a407680eb1b0a39ac00786050c1a0a2c73e8e7b1ce6328c7808e70801f361472080931cea075c069800380ba1e1c3c19051001e000c035428b812639d4302860d1cfa2eac73d40018002390412ec0f11b0a00cc0eb80d31e89000603e80931cea39e423f81d703ea0974007800105161914739428b80ba36140498735251a10dc21c856d1cf6224c020889684bb075c0498e7501a62a6a108cc731ced075e73b80931cea030c0eb8e7b083a08420ebc41b1e0e030c73e81d7042331cc73841d7812639d420f8d8501e607163028e6a82ef0514702409382ee39f407d8e6b01ea36140778dd301262e1c528803301a601ac20d8f068307064c0cb8e29020e42920bbce77030639e494f8e7101f639ac0778dd3018602fc217841102ee1cd41e884e91ce61214229818d0dda30fa0c1c0f91c8207440778dd301ea361424380fb1cd60b2494f8e7100ba31520c0ca411b09024e36d903301ea36140778dd30066034c049417b986230bc34a400b8b96002a0b1c63f1ded05860e2828b06b1052e18486631f9e41841a987de821b1334905802e811f194c8fb40458b0248fc2e887ba807b09341278e828017194c31e867f2282453c2be83fb16a618ec69984d90ead00263178df1016e00242c8858f07ea002c816846b20161bd4381860d06a1002e343800b00f24bfc06087d70575002e33f8f41002e372419382f280131a1433f800b00121634155810c80131a040059119016e1a1c33f862f0b2a0fd41f98da5254215243738061008a0afc1e6808f007a118c8ab80090e061c9c0eb8eca808b11ac15487030dea18148678726801718bc343867f00160af42ca82b7008a11ac6248fdf002e023c37887010a921d340a5837d06660a34115854518e21024167805f0f71002e342867f0b1a002c086cf4108ed002e2c6867f0cfa02dc816810d02c23ee43958f05002e1bdc95086f10e021c24692800b07a614d4373828f0efd043605b810d02c319fc342858d1e8211c20a5ce1b087504368168fb90e56005c95086f10dea10ec3808d250396038c393800b090a3a7437340b78c7e0de405180b7021a34346ed81070296407477d820d14ce48ac91080cb019a10041518ed48297043468683791bb6041c04380b70146052c6c58fe5049e093478e8c610e621f8c6038f7d1f19052e0a58683021a34341bc8ddb020e021c051863f02c23c741f987e323f6404c1b191671a6105860868d0d06f2376c0838087016e25c40b186a1195616541f9802f052e05820b1c97105ae0de40868ddb02961a0c05b863f03063a6480c414b8d06043468683791bb6041c043863f0c5618a46f8814b135e165433283f507e648042ec41618e623e320a5c14b021a34341bc8ddb020e021c0518f1d07e61f8c8fd816122ce3e320b0c10d1a1a0de46ed8107010e3c7412e866501461f8c126814b0c5237c4316862b016e18fc14a817b1e7e0fdc35f83050bb1052e3148df10c5a043468683791bb6041c04380b70146362c7f2824d1e3a1cc463087e3180e3b747c6410d816e028c28b8379040a043435187b51bca29a41f9814b038a33cc1268f1d02fe06042589169019e) (ReplayFast.packedGroup 6 0x4140ab8d84812739dc738854b1cea39040498d85010e043c7394093886e1cd40bb8e711cea39cc072854b009e379c0e690851ba606dc0c985210e3a07cc9ae4087a58e1d0c7804057a53e39d2027ce7700ae013c08580871ce20f5c92b808d8a2631b2043c08700ae05446c2804f1ba600cc06a854b012639d42b3855b1c8239e40e880bb1ce6120c1e981071c52042471f808d031a1bb458d408d875639cc046845309d2113c0f48e6f075a3f4c735410980661c748198b1a820f065c6b440bb82161cd2049c10b02a23614084847d0291021e0278dd302a236140438149012639d402b808d02a236140278dd30066152c23e86450212106c2118e711cf602ec8f7409380ae02340a88d85009e374c019854b197a159c2b1855b0aca10bc7208e7903a22f1c64d81971c521cd45d6810707c2063a027c00100ae02340a88d85197a32fc8d584130126394c01b804f1cea159c2ad84652106390473c8e7305660ab406e81d10906020c7358e6905862b3a027c49d00ae000404684130a26013c238810f89c21cd2027c093011a013c1eb842923de3e5c05d87c88127015c000808d0826144c8d581511b0a32f465f902d05560ad40878b7d1cd639a48418e790ad235dc73a847f1c8204240498e7108462e7c73d410f8aae15745be410b89c2015a084c0570a96041696387430f7d023602b854b032602346e981b30352390471481cb020a39c40848e7501ca07fc38f9051258e042a084c08d1ba606e40c14105811a374c0dc8057029a000408293171b0904160468dd3036639040d48e290396015c2a581931cea03940ff87230ec21c7c82881b90a2a32fc03181051b2a4a9c729915f021201446c0842b17f50426233828d094d04161eb808d1ba606cc72081a91c52072c02b854b032639d407281ff0e4206e40278085083604b42118e7b1cee157492b8b9f0176376c0b9802e811b015c28a8193011a043c73881051b0a044c72081351cea042420d83d70bc2495a09ac1351c5206ac0c1c057029b32f465f90831ced04d60898e41020a361401980d500ae064c2a58bc309d904b628a857521fe3fc2089c10503260694714813514f2361406a86e51a81043e08980d501ae043c6c2411380ae39dc1548e0502a200fc0c9854b1b0a2fbc73a85671c822f0c290410b820a3612043c41b1e99015e73b8087085e015a037cd8500de29046c08273205a374a043c0871ced0426072803317d5000e0e880e50f0e1e2400190510e42290403892a71c7e374c1778e53205a39aa043ce7500ae05340a8813b1c82361470284291ce24b1c36c876d021639e408480871c51042e96386e30ec2153423f87be8213125c0f281eb265639ca043c7e1258d015e73b8057029a390202bc0870f9a2eb473b8087027638140e681511b0a015c7388e75258e1b647e2810906b6481a084ce711cea4b1c36d90331882374a043ce7702a2361402b8e710326021c73a810917de374a084c113032606a4714807f0396054407280011b0a017401c92c720a61b6436f83ab0e4207fc250877705820bc41818e6a810f00046d1405780ae32f465f87e9010e47bc7cb857d23fe19448c040bb821604241eb8cbd197e02ea043c05707ae0ffc3f4851725e2048c02b83d7005e39dc02b87e907ae0ffc05b8193010e38a487f81510276053473c8a6b1b0a381472080dd025a05cc5cf8f9709ce194438341738dbe1bac06e805d00fe000472985f914be077c6518dd31cd639f42358ced0602305c1608bf6810f015c3f48087020e32ac66d805707ae0ffc28b81a90bc1052639a8e728227107c0a88d84821f052472040f782ae39da078c4431ced03ae3008e7c81d310a473b400f9cd6328c00740bb9e621052057c1411c09025e240847f1cfa395473c4001800203a46e9409380ba07442a6847f14c630e4390905104060bd46ca4001812e39e412e8e4103a2024c73a854d08fe075c06984a70f121c840ff80af1bce09747208001017e064c0cb828a815f024c73a80971cf20974720854d08fe075c069803b0336479404840559cde0d7c7344001812e000431c80af017638a428286930a1e03a46e98197033239046f380f101ee03ac02a8e59057e24f2075c001015e02ec71480e91ba606646f38109155d03a600080bb1c5202bc0c980eb1c8206546f38109240d02ee0578193000202fc089830d031102be0578dd3017639040788d8503ae352205dc0af1ba6024c73a80971cf211fc0eb80d30a9a02ec0748e70820b054473b40e98186084205dd1e5221502be0498e75012e39e423f800103ae034c07480ed01d636147358e4100ba153405d83311cde04dc1d682c704021c6c08780af0ae6217205dc0931cea025c73c80eb1c8215340768e6b01d236140eb80d301863814290871f20a2390c14786051ce230142d18e7c812f00040eb80931cea034c12e8e4106660c1473883511b0a390c01c86d90db61b7c05d90330e42062c71480972216414c0ff8dd30a9603b479d8e6b09d20eb40b98e6f020a0cba04bc1831ba60974720818b1c5206546f380010212025c903418b860a39c40eb809304ba0d446c28e430db21db404b80011cea02fc089818b210e0a8a0c1c3051ce2075c049825d06a2361472186d90eda025c72080011cea02fc0cb81831c5239cc089818b09d243421a8c09704ba)) (q (ReplayFast.packedGroup 6 0x2f9470e85330d6a45f429c8faf0a1a085424a821e80db03545f4806c81ef144c64d40f1804a006c7df825081d70c346e540e9855e002465740e187da1652050c1f913b500be1b882bf12d2028414b802e81b714043af40d783f649c42aa40af8c7e143c2d791851a220e3c0c38185052a02bc05dcaa707e6132a057c02107f602846f88e1f1d2e15f42ec40a7816e0c3422b40a585ce0ce2046c3751f9608b2037cb4f008201bc5b4808d0029025e02183d50d861bfc04b408d942a0464663808d1255025e78984de811b0104323865d06f2028c0908d0d042a2e2a037d14900dd022e08e892280df1cb4527406b898a25d2034c0410cc5017e28b8379014605846c5405780823bac32f87df0ed617fa027c42b1f2d006676b8a1700ae094c17f86630fbe1dac02f89e321560ecc00c85d31d263a6c0a9814702b637ac7048d910d821bfc79a902b0dbe01a46bc89c51e36091c1668e848033166402f8057142e198c3ea89fb128e09244e2881f104228140279149048e191c261831702361f3c1ea801880bf3b5c02b825305fe34a472e84351cb5015e0208a16809f285c36a8a048077003c1044027869249e2007c5331a560ba4878400381820b7496b40019cee000420d803b1b0a000c739842f085239d473880e107a6417a000c00f1cea013c0138e4100020fbc73b400f800639cc0078e7107a600ec6c280e1083e417a027c00f1ce200ec6c280031ce6122c24b8e751cf2107c963808715ea1b6428d8ef2801f39dc1eb800f0822470c7cb80271c82050424b8e79253e39d473e847b0b32381402b804f0389015e0ed803b1b0a038473e805d000639cc0418e69059e40547fc876f03e617a42928450809f39f424b8e791c0a076c01d8d85009e379c01a805d004e390402b8e6f05aa001c86e8dd280af033c5eb400fa53e39d402b8ca31cfa0f5c01d8d85004e39040018e730822125c73c8e7700de050470281db025e003c16a8ee3077239ba02bc0571cf600ec6c2842315e9015602089b28077009c07b8e40804f009c73a803b0bfa39f201dc03b1ce20154540403b80aa009c01d8dd300be39d42a680031ce6021c6e2405580be009c73a854d000639cc0748e71010e0a6c6c240279cee10bc73b802700be07440018e73009e379c04680551ba6035c83290850dd21b9428d8ff512d6489402e806b1c09015604580551ced02360458e77000639cc94f8e71009e379c02f8483011a374c02ac003000232f465f8054811b0f4c83291e308a501565d683e1004200ac2458d5f08da426c34681af00a9022e0018e73253e39c41e9805f009e379c71484eb139a1c3c0c6853480ab063c64d80a4804f00040138d8501e23742013c08b253e39c465e8cbf004e108473d848b082e168c2d38e7d0d920b541678054804f018c160804f00be07d4000848b175a009c068815d000639cc0f39283020d022e2178e7680d705146c2405f9cee017c73c403b809e379c0cd803a80bf000c739800121fe39c41e9805f1cea0394035841b086e417c6c2406b8002017c0468497082200845dd800100be39d487f84e71ce200048a080791b0a107c584405f892e156c6004003809e379c73b805f1c82000c6e9819b26de00ea001c05f1c82025c73c81d100d6119473a80970116064c03584651cea017c72080971cf2153423f80e51cee0edc39a84a7086e000c6c2409780be390473b804f1bce1cd461a841b086e38a46c2810309d23d02045c05f1c82039473c808b0a9a07fa035c49100d6017c7208e77009e379c1db8f430e6a404427484371c52040c6c2406b80be39040358e7501ca000473c81d10a9a022c0ff8193014d022e0828e711cee1c7c82892c712b63612035c05f1c8201ac73b405f9cee000402f8dd30116122423280ba811704147388e770116000473a80f71b0a038403784910e6a10d473d81411c0a025c06881c91e31025e0458e771cea03dc2488735086a050470281051ce236149639051019639d46c280e100ba00040578e6f03b2036c04b845f266e39a206dce7b030239d2057ce7b1cea0ba4075406f809e379c08080ae80bf0edc0278e77020a379c02f8e290332055c6c28e7100861ef202fc05f26de39da02fce77028238140b48e7903b6013c6f3805f00fa04147388043000239d401d80db032611fc24887350256106c21b843505823ea40374105820a39da083c04f1bce07840f382bb1c81038e1bc8c42807739dc0838e75009e379c01d81091b0a1ef420d842307ae43fc73d8e79194602345cf84150822139c07191890b963ecc77185c31c1e0ff2084c10702ae39040a28e05039a39d40278de721fe39e42a69084820f39d40278de71ce22fbc8858d850dd23fd473b8157028a39043608e04820b10a439a40e39b0a39642f840bb8ace12ea035c489000201ac6c28443097101ae244804f1bce000406e806b0dbe1c8405d81930336374c053c0a70042117205dc489000212ec2a5855b03fe074473c406b81ba013c6f3803509120004035841b0971024e07182ea811b024c1eb8e7501d21044066808d017639ea046c093173e39d41eb80e9238639f47cb8411092e033c0008cbd197e18147358105011a0ff400885cb166904161eb805307fe144c3f2830281774bac000860d0c0239ac3ac8e7c812739dc738854b1cea024c2af8e7908fe) (q (ReplayFast.packedGroup 6 0x147c43f41b59142003492c81b483fb1a0431d83672026045426741b5836a0ab414c41b583fa06d412c82ad04820d2403f8083010238d474391651d420e044144241855a205a0dac259036a1464156824083fb0ab440c41b5810206d40fe83491d11090603f80811032205c41490c90c96206a0fec259055a20a440e851f103506d60da82ad0c7a3ffc0fe85010ca637320dac2ad036a0a4415681b50ef20a7c15080cf005a09043c5928c836b01fc04089651c62289471681b5056a38ba0dac2ad0c7a20744b28c6500fe02042a681b51c490ad603f80810cde38aa12cc2b5055a01fc0408259069238aa12cc6b30c9e096215ac6b30c9e0ab412c82b50d6619f431e81af03621a5215ac07d01020d246ea42ad90da02dc44e42a9a20620f20fed16722d23e32006c00d114202ce2718f70815743dc632400d80f60aa4156800d056a21441b7822d05520ab400688a711020ab4154800d0576020c03f888f10ee31fc3d187af0f4e1c641d580ab016601f43259145234e46b441d8c9703f90ad6041807f05520ab4006888f10ee31fc3d3875505690aee15482ad001a223c28d8880856b440c41d42b38ea2440a006c07b00fe01f41a582b3106221c40068e95108e440c3a98717192e221c4338f47100100367b8887110f60d2c35d863d00fa0204448853f0a3e1e7c43387530fde440c840884706fa0dbc80e83c7084e200408e800d1bd10ace1a586bb0c7a01fc03e82af0f4e1c643aa82b322060ad415d886f192e219480e87fc857701ec1a586bb055e1e9c3aa9103056a3a541b787a30f5e01fc15d8879077a478215dc51b09920d2c35d82af0f4e1d5488182b50e321e943ce807f010601f489c8c9707d20aec7ba889e857718f48a08805203a21aa159c2af0f4a1e74417882d0a3641641598832856b0abc3d2879d1086211428d905910960ace33a889e855f01fc0418c7f1dbe21ba156c2a91132221443e84c900fe020c27980150f4e1d54881823915490aa645082390552205c707884085531aec31e887302f2005403f807d22061d4c38b8c970ff2383c3f942a39eee211214dc65b00310a3e1c98dfe83cf079c00a428da13e0afa145c31f002909ce11f839f0d5909761798f0900f109466fe81c2849349d46294247988a0a62121cb9d166a02dc50e4223984a309c34a421f846233620f2c4a90a3e0792108c735175a11ca104c0c12159016e14b800700b5080e499811d16ad00ee01d89248403177c26d41fb9c22315a0f9c65706e246e41cf91b722fa07ac19686ac83cf425c55241e58a3624820f0c0c71b8d07662d18bb72311075e17a89e683730b7471c41b38d9a365a0d5c5d111c502865a680a1118906a683e8aa4832b06a40ca8b7f02d633442fe8cf0835306540d481b7173a341c5698e0f142906560ca8341035206548a781b71742177c26d81b716b106560db851f032a128c0c7854f0f5e3de40d5801524b641f4122929116a906ae7bc801524b62d620cac1a9032a0e040db851f0c961a5c0d587eb0d362adc587881521d106ae0d48195070206dc7bc87a30eea06ac92d8ab315d22bbc70789ea83571e8c3ba81a9032a06dc1a681ab144106560db851f0c9642043f587ef1ef2431c1aa87ab0aa218cc68184a3032a289c0d5ca371462383c4df4195a4d6065484b41a98356341c0d441ab837206ac0d981c589ca3dc20d9cd07157506ae584851f0946153c3d78f79087a28f20d4c1b9032606a455f8815035506a60dc81a9036638546838abc836706e40eb81c521021fc43b581b3160e2ae20e2c3811c2a2ae20dcc1b7037207140d48ba11632075e28f864b03961ebc3f59176839742645738f48838b06dc28f854b15ca153c3d78f791486496c58c41b9966206de28f85fb0d3906a62ef83150fda429c0d484db1632177c26d8341162506ce70a8b12835706ac0d98ae1062a1fac7bc8a2f24b62b720d9c1ab0a3e128c0c7854f0f5e3de451f925b162906ae47e818f11d906a632585fb0cb906961bc919481b3317c07380d91ad9068e2518cfe83370d1c1794197874a12aa0c8c5150625063e2518dac82e7188c0b94093839e024a0c6c0611dd905a63148168817f1af405f418b8d0233da074c61f21ee1a1c342868324421f44158905b03d219fc0c8825701d248e20c1c63f1ccd060631f8e8282fb10fc6d241778836369a0b9c63114a505a6310878e80eb090c03a416186463b2205fc0bf044505361a28ebe82930d2c27181a2826b02dc584412f92e62c244be894f127602dc456412d806e29546b9412b9d9e2d32090c34719d1044e2e5912080d742643d1806a821f172c976410b8d66193c642410987e23f62083c1672619041631f8f388207312c60d40d59bde19c46fa403b823a2d32007c03b1ab2003a01dc0d5001e35542f685330d6a158437086551f5e258401d81030c7205f40688321066203d40ae4103801e3ebc4b0875b14da040c007896101aa35542f685330d6a158437086551f5e19fc6338ee103d21a446284103801e14cc4b08d550bda3ebc35a85610a1a141c0f480d50caa1b8401d80d11bc612cc4fb40d5801e35542f685330eb63ebc286853901aa12cc2568e2102a604ec09281030e6a140a081cdbd097d035629986b5001e15843708d551f5e087c927400f8cae03549278d2b091e003c2f98d2a81ab) (ReplayFast.packedGroup 6 0xc5c03482e10fbe1dac5a6832d14fa257454784a31b6a191c0db8f4f14e24bdc54b432d80d20b841918b4d0fbe1dac196832f9b6a264a196c2e113fa0b8443a8323169a0cb45ad8195167d0cb636e8ac086472424170c57d064209142ca83fb07d20c5c170801500d21f5484c80411d9e0c8a04dc00f0dc210b429c8d371e520dec259809a864715f431f84d31e92130473687ff0cfe4802190c01500d21f547bc907d15e20c7a18bc5cd0afa163c1f48015034201a43ea8f79048a0c6430c914f09f10c161278df100210bc607282d485df086c1bb82a7038248843e840978c7e3b1a006c00d012d0bae00692f485d300347a942d5801a2b52167c00d0a5d0b360068fc0858700343be42bb801a3fda15ac00d17ed0ace0068776855f003480d42ad801a1b1a151c5b715490a762e981c50ba90a46004845a84e70d8462142558ba20fd42c786290cf108fe345867a8397496409089a5192905fe17a895082132d148c18918804f2e1400a8a0d052208fc0bf8027053a0a8c56f83710022385c127824d0396195c1cf91b7061a07cc41b829505561a2c084826d0b2604fe1a18139027e071a0e5c27306e2195c1cf825501d6198c0b087d51692072c59042a3853a0dc405b82a3229e195c1cf91b71e3603aa151c015016e0a8a14ec015053a02dc02f429d802a0044122829d0cc21f547bc907d15110a763238b2084e71714139405f923a460c5a44027804e005414e82ad00be04bc122829d055d0a8632e87d51ef241f415042af808219743ea8f7920fa2a7a097c6b50c7e19f40d080110c6e18a42bf839923760eba02fca7f025e0c242e28fab1ef61f5408c8f79218e0c64122801100be23c2156c63f06e24be4123c6b50cfa195c29c839f061a36dc80f80eb0ebe16cc6fd417f970a2834148823f002a2c24123817e853f03040619004848f091c5918a9d15962d145af8db1053e2462123c8890d6a0dc459183e50a26189430e8ef50a6d05fe584823f002a2b2c5918b5f055a0dc44448ee50fba1f7c3d5876b055e0e7c8db830d1b6e091c14a817e855f2dd448c81f922590ab654e8b4523062464591829f8082052a11fc23f06ea2224116423f8c36005411f829f11c202dc544423f802a186c57e823f048a41f43a587df055a25fc7a38272855b1714331423f8d6e18fc1ba8bf3034218d4314823f056e0be41cb8dc685472ba447891488543238414fd18315210a4e02f86d71b750a465c28027170505fe1d1817f07ed09ce45991831315009e0138afc84d71a944ef42598ba644942ec42178a1e1a520dac99512b106868928010833f1adc35688110bb102ae329912a8103471c66a836f1b1101fe10d85150d7a1cfc39d84fe80fb028c920407b80c20174143400d801a01ec44e88a519761f5403e886c80f702043ea90c70156227431f80810faa1c4c03d882506e201fc14988951912201c05b886c815f0c348db811706da1a346258560810719f42be863f0cae033c13589430b9a1b2203dc00d00f601a203fc7a300fe222c287886c80ff01fc04190fc80fb21cc041807f0f4631fc44590c70e2601f400a80ab192e029c403407b80f6217a055c1a1002901ee00a87d5113a18fc3d190c72206067c0da836f104a01ec44a823d015501ee34b87a3001a196c03d807f010613c443680af111506d686381a1a206213a0cfcf17109e18fc03d836f061a34448c2838f114a1adc86586571f123bd4958857d104a085c081408180d2003612c800d101a0a84006819f103a322438b87691b69003600a81b5033e228404081a1001a0904139811d19820acc423427390e22d3442c82af0f4232220dac081033e22840d081b500fe020c40087fb18fe1e9c3aa91030fea090635981f2833f49644504081834206d403f808300fa0204448880910f231fc3d38719055902060cf8081054206845a6888500fe020c03e8c7f0f4e1c6464b80148103068404080ab80fe020c44584f510fd020644e87a70eaa228435c81b50156003403f808110be338442783711de221b20cfc1b5100e00340d0807f010601f4120889110c207e40cf84c9110509060d0807f0106090464487111ec213c444542418342003403f808300fa20ac42d84f10f4e1c6412041a1802a0684139800d10c20aec148889b19121c5443c8791023a3ddc4414291853e06844298371114206d4055829084e70a7c450863d036a02ac007864f0d660a8c5528371237246dc1cf830d22fa13f4081829504e6023c2d68dc685470aec14f800d056a20fc4218c89023a1c543c882a2856b2284359863d05690aee14f81a1114218f40da88090fea1acc15ac37119360aa68dc84f722f90a7e14f82a1836a201a14fc29f00fe01f4154800f002a0a845a642a9834201fc03e887905521d4c38b82ad992e20f2154c1a105510a7e0d0829f114201fc0408c890e224114881835706fa20f464487190f6e45b428c8550853f06d4006807f00fa0a7c3fb42a19922440a14fc82b22061d4c38b8241992e21620d0c00d048206d403f807d0102201c427885f19c21d4c38b81a100290906120886c852314348af4259801a217a120c00d10be228428781b501560dc48af824104b2201c44a81f919121c4438c87171dce1edc3b4869b12ee154a12cc649113e228403d800b1139090628788a1036a02ac1b8915f112a))))) (q (q (q (ReplayFast.packedGroup 6 0x45c18683a301b2164c94082ab04be09b4345813e80d72cbc046800f00de43ec03487d5169e01ac5bf406f80822cbc00a8aa902962b4a007ca15001a0a6403487d5002a05347bc89d520fa09140418a1b13fa1f4c50381710aee03fa006c65700de00341bc8f2f015a31640b186250a72145435a800f0a6e138412f888d074a0b9c0cb8d1d03c647020b1c06f001a19f428a86b51df102b6037800d06f2010433e85150d6a0c4c32d8b09015a176c97c83791e5e145410a86b50cae356c0a98de302c502b61bc8f2f083619f435a8657015a348c0f9839f061a067c36441f38d6a14e420d800f053e058e7948eda815b19f428a86b50626176a006c06f0d6a003c03487d50f4600348be8373237214640b3867d015a27c40b18a0a815b4674277400d802a02b403487d30f321f5484c8f79001e07cc4ea89fd1046425c08d84c50106281c50d81830c8e03fc7ba8579001907ce0078a0c815b023414d406f80de1ad404680ad0cfa07cc778837b22fa146404180690fa61e6402081fd0432271c82c89c084333b3c4669059118d07f605689fc80df01bc0f9c0ad13ed04be1708014815b195c02081e501b224e405686b51db502b600780ad025d07960378b2e818f144c5d184af14d1029635a800f0cae091c1b8839f25d21a3c1d086ad033e03ac6418e4e814312843bd409b81363dc433e80a102820e5c86580a503a902867b88671014103164c0897a8137026c7ed85a52195026e7b88347072e050419c408d811a026c06283750d6e195c1cb90cb01b2031c6e3408d8136031404681050ab23e220e9c65b002206a612c8590811b026c04686b701062cca0c1ca0d21a627f2062c09b13ee06a4062817182e21642062c09b0afa358c1cb90cb018a060a0d4c2450c2a026c4fb8f470641067e357849b0d5902fe158856a8137026c05f8183811a2e4204dc0bf013503164558220817f0e5c50a80bf018a1b7205fc6550d6e1ab450a83751f96204432a86b70d5a17ac2b0808d017e15020bec6b7078e3c8436740c785ba0c4204dd0cb1ac622ac6d4408d8136023450a809b81360dbc1c883690459026e04d8397010605340638104829b01a43ea8f79002209144e4907d13a1026e007865b0136139c35b914f068a195c1cb90cb1b8e0b9c19c81411ac622ac09b409b8d6e05342dd809b0b9a0e5c33187d51ef20d1432b90cb1b8e0b9c058833b03420c1c1228812818f1a4c35b86571b8e031c116409b829a1adc31f81790cb6026c1c883691ffa195c357853d09ee067c10e8aaa8137196c04d85d8829b01040a6417592f200520b8c65b010609620b2c1e5095223ec48a40ff8c9a184207ec15b1a9502be0d48014814f05f48058e8081430d2c4714093839e0b1c04987210569020e04180a10a26036400a8659065a1a0431f857d061a18ec05389e1015e0dcc10a8eef0fa2060a057c01501b201040578ecf119d02be06c89fc814f029c8d940a181b2005432c832d01fe1a0431f857d061a18ec03487df0ed61f547bc8041002209144ec831f02322c5c7678f9518ea133c52e88c2810703644fb8659065a036407f8317002a1a0431f857d061a18ec26080690fbe1dac3ea909901fa0e7c04180af0532323c2ca83e909a605d44ed80a120ad03f6340863f0afa18ec260865b0d7e40747bc865b01fa0fa483982451c320c7a07fc345231903f684c84d313f22d340db8a0081b319642be8305065a4bbc31f830d02ca34cc1b886810c76130418b801500d21f7c3b587d52132010406c80b701fe3c3c1f2851303e6086407e837d073a0e6c0e9875f096605c479e83e9201e3c7a07ed2ef06e21a04186863b03fa408442480eb022a403c07e8476843324dc7678b5a83e702dc18686810c7e18ec26080690fbe1dac3ea9099008216540c183e9022a40dc1be817103a6134c5ad41d3901614945a48ecf11ce3e7c459417189a607cc4824165849a161207fc65b09ce02dc186837100d2010407f816502e2074c0f98905121a23ec8f441f39d9e2cfa0e9c12b121d05c648a91831681059629f8681016e025c31f830d0c7613041a680690fa61e643ea87a30082191c0b28b8503e6137475e8df709de04040e98167068a40dc82687c106fa1bfc10c8fe902e107ce28d81f282cb02dc02081650a3e07ce09581e482cb1a0431f830d0c76130466140ff816e0dc4340863f061a18ec1cf91b903e607f408a875f0d1630f4530847081b30c5c1a88ae30cb215f4196863f061a1a0418b863b19ba16a400a8011201e0a9432c857d060a0cb4977863f061a0934340831706e218ec020865b02ca1d741a980d921f24724192883681b31964186868107860d846c1847b092e3cb427384b71bae361c6c78329058a03645798d3901fe19cc5d382ba86a71cdc58b43518cb215f4196830d0c7e1a041828011049a0c5c31d836b022a2bca132cf9104c90d3e7bc90970232145c86383771e1e490410d84671da20d3a196c0150646026c05b832d00d21f547bc907d0afa09142ca83e9213227f47a48a0682eb05d449f432d81360c8c05b89d48647005403487d51ef2004412282e1a0fa2a2a04dc01500d21f547bc804101360044122907d150e3b3c46f409b802a0b8443a8323065a2a5404d89fd0667144c00490948137026c0348ac10faa3de43ef876b218e2a345ad432d8646) (ReplayFast.packedGroup 6 0xc00286210c3a006c03791c517ba008478a401b800e00146b340078006001431f863d000e175c1c38bdd1ab6056c691400780de000c002863f0c42187431e85b9000e2c2c5ee400781e601e401080728007001404280fb091612e4002808525aa122c95680fb0036188430e80070602435c00140078c7e00140428bad133a4b5431e873500164a7c04784e7161632c43478c6d000e33bc1158567191a03742ad8d6103a2351c241808907a20084015848b01f6017400d86910d1247ec093817b010e04fc090408799de0034691814718a6040415682c317b60b042fa8d64810b001439a868f010e0214636408780de001439a8063001618fc31e83fd1b42139c2a58b0b1a8e35440438d3c812b176c6a8408f9a7610846ad4089807200dc65240859afa11c2037c00525a90096002863f0c7a2c2a002c0050037006c0448025010a3e1c79040058296001421a83451a39006631f863d107100160b1868f0d121cc400282d90032138473f40198296001416c8c070c7a058c20d868f0c7e439c2e983030dde1694069801900de4c1404a8b2e803318f431f801905b21bbc77190e7180e023c072815302722ffa0a9c3270656054c6148c7d179249d462341399e9a2f12072cd2f064e3472047c0e5048a18f431f837d011e04e459840e58d1e18f407241398d1e18f422680e588f21bcc6068f4d17a9023e16c868f0d22023c3d4406f98de32745da8ca917e232cc195832700ba290461d8ca120a207341664005800a003409c4005829601bc6038163083618fc31e90e70ba60c0c377859901a628ac6f9817101ca00145d88bb917b22f445de81d100c211fc165870c800b18fc87a817d000a332c6758177181d05f66628ce3181205de11782cb04ca2902002c0050a9a05da002c47f002a2d3400281779e9a2fb2002c05d03a200141748d4917ea0b2c5fc4005832604748778c1d183e00140c686d882e301bc37790e7083605c45da8f4d17e105c6037830301a618f40a5863f0ba6166477190e70836188430e81710bea2cb20b8cbd504c23322037c2ff0d22189416d82d706ca0b7430e86890d5a1884067873102c6052c347863f0c7a188c2e98839165a15d4215840b0a8e0d0c098813900de2cbc0c489b882c7058c63482db05b21874312885482db111c68e416387720efc30e862525ba34720a5c63f0c7a052c5ce41218e62188430e86890c7a0c0c77182db05ba000c35681208297106c34786910d120104691813502b605640a98147191a2f74124817a827f04fc0a5414d8c7e18f4496414b82560be4068839504161a44344909c827f0bec09541398c7a18fc5ce41358082356a095c63f0c7a285a090c7e71ac9044e31e8b9881cb18fc78540a19aa22f740058543083e34f2047c12502460b6494781930d22301c3778e5104d231840478153145a106c96a8176811f1874312833d0276347202dc15102ae402c6e7400b80b64964584808f014227b402d83490016023c0508aeb01ca3b1402d808f16022bec51988630396090455a8a831b722dbc57088f502320a4a072c05b0692002c04780a115f62bac5198b0110c6093407288e303960904711858d156a2a0c59d91171b722dbc1d28ae111ea046436540e58142002c02d83491d89028602d800b0ca620548a092910b96043c4bd834901564bec38385e3050a3b0c6cd82811d223b8c835400b80b6002c58486b30226002c584805b0d660284106897b011e2c045198aeb0242042c47a8ab5150604740fc82f5226d028602d800b16121acc04783490cea27b2005c05b0692016c58480a122824a4433a80590d1648b4005870a81432c34047cae300b62c24047801501ca23dc4f783750d76028431e80090666085c5818afd15da147408e8cfb209d023e07280a113de166402d801511ee2adc08b8a85061a25ec825837d10923c6c04740e593de04d457140a19622028407289d70142039402d8599021629bc5138b0915822bd4882811d11ca02dc55840e580b625ec2e0859905ea2b8c09587650f361f144f7810b1bf23e7c82b837d039e3d948b685dd0a32183c072925911ba2bd41bf864d027207e4581413991aa23cc47784a1220a130c17584dc825727bc571805b0b32042c00a805b1bf23de447b8a8524b62bb2050c05b0c9e16640508377068e0e5c090817c8143016c2cc80a102431acc3278121072e0782050c12b0d261a5c050412b937e016c0c5805b001e2bd44e78db11181045e8f98f270fe1028602d83470ca62c441cb817c80b72c3c4f7801516122b8c03487d5213202dc47b8f3315d900f6262851d02da434a009c3330d7a08340c8801300a20a42007c9fd10ea0482006c117001a003c017d1830029003603487df0ed600340468ac1001e0cbc5a6400f801e0054484800f008225e400786570c7e01a43e987d5014204ac1cf830d25d20dc42c98db7027e21240b0829701d62ca41a18187027200f40c0844d00420fec02d802e827f0dc4645412b9ef24524095824503a615dc578893101fe244a095d07d15e1045e007892b002a460c04680690fbe1dac0068b4d158236d44c740ad802a04ac49140a181060792035c54f01423042007c06b001e02dc008824500d21f547bc80ad21f604ba056c06b001e02dc008824500d21f547bc812f073e01ac00780b7002209341bc800d0cae)) (q (ReplayFast.packedGroup 6 0x1c30e8625086e2eec0ad8151004a29dc19f402580320014003861d0b060a14805804c803300643448031000e1a3c0ad81550ade213200cc031000e10cc00c8007006203d4222872b000e000c347863f0d22402c03c82bf009201340ad8155004a303401a8c86809b000c34882bf000e1a3c31f86891a3a088c5ff815718f200d60e392d2806300c401a8037886e001a01ac0070d1e1a2431e84e702ae15c2018c00500063574682801b8c0a3532002c005000e056c018801b000e10e46ad40318036001c21980031a0a18346a640258062001a00dc00700061a440128e13003500969688006803704ac002800702aa006c24d800d00061a4401a80f1004a4b8a01ac01b006a046401b8005068a001c03b814302b6177428c80411f32126c006861d0c4a2efc1a182e701a207ac95c83b5000634bc68283ad190d00de00d8519001a177431f800b006e3ba42e44037800a001c001863f0c7a056c6828d5b0bae402c96885990b4a30346568229199100d601b8035000900de01b800480370014003801b0063056c01a401b8036001c34786910232071c8058005000e056c20d801b0326000c0188d05190e355c6a680e703a211fc88781ff0e4a1c8a018c007088a04d200dc007003600c42228443026900c6002800702b60014018800d0bba000c01a8d05190e355c6a680e708fe443c5a68015023a200c49480931dd500d6616814f000d006e018800d000a001c347863f0016006c01b8d571a9a00d48878d3b169a00540268d71080647bc0168c2d00ea04740b2403782b6001a01ac63f1a9a443c20e80ac8037006c0034031800a001c347868902b615ba00dc0f50f8d0016003863f00363464002800b006210749298d148063001431f863d07f10016003800502da348a00cc63d0c7e1bf2003c031000e000c31f863d006a166402c805500322f0466b8cb925b240a47f686d900e2106c87185db1a15006631e805500b200d42cc8031000e000c31f86910032094c4da822700da4b6401b8cc525923fb436c80710836438c04a403780064b64042860d00061a4431f8253136a089c2cc80710db23fb49648036810b18fc31e841b0bb62be2036c035000e01b202ac0350062001c0428055050209d401b8cc4810b000c31f80310c7a32e40698d0b0bb6000c04740598062001c00180850466316c02c8087011234045e08cb919fa034c20f8d0b0016023e21a8d048113021c31f80350062001c31e8089050209d46628ccf0bb618142d184351ab902260038087006a00c402acbd11772034c02a4087810a403c003823318b6016434784790c7e260a042c031000e000c31f863d003234045e08c991972021468590e3049502160018019193200c465c8bc1000e4b6431e80350b3218fc2ed841b04c1006601a8007003201b65e8860d00ab18145ee85a317c1006601a8031000e0064662860d006f181466785a319a5006601a863d006201b402a80370b32001c31f92cb0e523fb481986d91842106c87185db1aa200640d38d7d1a7901560038ca90c1a181402a8cb080db01b40428bb504ea324a042c27b189d01b60018bc1193209c465c40558b4632ca01ac031000e000c31f863d0ba62e645ee8d0b1aa2333c13a86051aca028420d8055006a403c60985e51469015631e863f1732174c0018d0b04ea0b1496c8cef045e4cd201ac12d196100c6001863f0d2218f401885d317323c6c5ee8d0b006a32c415b827b128d00d6001863f0d2208c40434031806a00c400385a90b6a35443028d64806b00c400185a91a1500c60018031000e340430085b51a1d00c600386030c1a16d46a9400780622f5401880031a0a001c140863f0c7a0152018c0070c7e18f42178b0a800f001c21780070862356a00cccb10006342c8868c12800f18fc31e80310032001c001868f0c7e18f401a805d0bb6342c658827b01be260c11d8ba303be166424580031a161b6436d8fed20664b2c8868ccf18260b942da80ef254a35940688d470592072463d40358c7e18f42ed8bdc8033006401a8bdd08824b5201ac019085e00d400c92d51a46000c6858d35058e056464683ad05ed00d600c80070c7e18f46668cb08063176c6ad40198032356a012c6910c7e18f40638f2f089a228a003c02500da00c41be80070112021420d801b085e18f431f8b990b3218743128343006a2f52036c00702320224001868f0c7e1a4431e823104a6087c53289b505be01045a8811d029a122c3d44031800e046404480850836006c001863f0c7a023c1939305043e33e45e4803118060a0403680410369023e0038089010a006c31f863d011e03745cc81470836166401a40dd86522f22069c00304f209dc5e0408f8c3a18941a180070232022497585bb010a188430e808f0b7210bc0af4007811218fc31e8b99010a000c2178d05010a10bc5ea80850836022421780d3000e166431f828114b21b647f680dd1472339a06ed0291991001e2cc80031752308c6158c1d0072001a069c0030c7e16d49608c330c06308a047c0890c7e044a044c085086210bc6ad4087936a094a01ac03500060cac66480071a09021631f8073891601be4ce8410804b0164001863f0d22094c4ce8c5b080a11ac146401b8c7e18f40028d230bb6110468e400784ea0b148478c20800b000c3048cf48007009400280071c9e) (q (ReplayFast.packedGroup 6 0x15e0068b370037015c4fb801b03ca144c03a84af1e8207da03ac51303ca020c788401b803601d4072844c80eb015c0f280751f2a020c20a40759b5e27da02bc01b0082197c3ea8f7903ca015c199807480af0794056801b001a010432f80d901be144c3ef876b0fb61b4c02b8ac11cca0bd482b8f990c1e07d428c849d0ae63c4202bc1e500360364020801500ae3b3c4744057802a006c020865f0fbe1dac3ed86d3216e152c00680ad05ea015c82b807b070a0e0c8c189311226339488f860f0a560bc206fc0410cbe1f547bc80758022091458b828b07ce005200dc1e5015a006c03a800700220de412285150326010432f87df0ed61f6c85b87d50f4642647bc854b025e0a2c08c8abf05ea015c82b838314ba2c5c144838503ea037c0028527078101d64fb801b81ce002c0f280b701ca1454020865f0faa152c056865b003601d44ea801523ea0d3c795401b800a064c020865f0fbe1dac3e98ee70faa1e8c84c801b03ae27f44f383b320c607d44ea83730781006e00280e90d32149c29480410cbe1f7c3b587db0da6208c0eb89e70c1e0ecc1c1801a81d3010432181d70da2279a073c1e5016e0394002800d0732453c22580e70a4a281a073c0410cbe1f543d18ee918223992072c1e51b5e079428680831bbd02e602080b90cbd037e02e82e8815b02b400689bc815b264c4c3802f136202b405b88ba815b02b40db8940815b02b445d802f132502b64d880ad016e261a05fc0b7064502b649e89ad1b5e020c32d85d91a9d028e056800480ff140c00240138d060c3c03f867f000a0ddc10980e5014602fc06f8013078a1c24275874481bf0ddc1098685017e07040a781511a3d02fe1bb807f04260394051862f000e02fc80581c511b60d1406f8c9e817f3f1c7dd867f0cfa004c0ae8709069602fc1dd40e58d0a1a046409221038501fe3428377042601fc341830e80ff0ac407481c280b33e9c14740138cfe252c1c4400784361af428a83770292004c0038b31068a12d44c680bf00b1004e4d186bd1f4e145484a80b7041a01d403f8013013a0d1412e40df848a15ac5ce40dda0860012069c11d26190136289804c81a33ab475384eb1c65000e00182ee818f000c53340ad800605e2050c0030479025600183d88127000c726408f80063cc2046c003054d0226001873c810f000c19a40858006406203ec003203901de00186c880eb000c2d74071800608d2036c0031df5017e001883480b3000c82d40558006326a026c0031e6d012600183e2806f000c34a4035800618ea018cc6d0916472a013d0990305009628780048037129416a40078006145410d86bd06ea001c03e8efb0146377411e8a492442095c640401980060d1c35d898d042638f2007c5bf001500165bf8a0d000a02dc5924005800a003c92c8019141d003e00c8005001e1ae45c1400f80320014007800700362c9a007c01900362a8400c8a5b123e003c84b874916c61e547bb8b4a803749640024019923a00bc5a440058036001400c8a2911ce29d4560811d220a2b1200cc0190036009446b8a231496065401384a302fe1be2012c01b003200944708035121a00c422a4035803600640128b85006a003448f4035803600640128027170a246408786b30c9e106c76d402583f2009401384a30df2155417a87af1ef2257c92d898a804b07e401a8037004a2a8201bc3811a2600dc5ef800e806f01045c1403583f22a7c39983090702045c6898f6b023a09145af9291168d00665ba801500362a9448b803516ee0c245ae8b4d02de0fa400c40358b3200145648015122e006c5528037170a043c01a8b7a806f0c2408b894d16ee01a45bd9291228209141f4831d1699006e00d891c80630bd4459401b80622de400d8037170a2dfc506804906fa2e0c001830d10920a5c810914b25de0dc4340865301d60cf40b092911a4e450408a8d2c809307e41d887631dce46a201bc0030cae0e7c00d830d0d0201245bd8f6522da00dc5044049803600c448e81f91706000c34b80270946195c1cf830d0d0200147b2916d0a32154c3db876b076609ac01bcdb7109203ac08585ad020500c60028acc8037001400d8b79159a1a5c01380690fba1eac251855503f2247200dcb79170a06dc5b04005803600144e14007800603da002c005068a27fa002c00700620ccc51d80051706001c199844d048a02345c2864300820a82018c03114ad001e0038b78806b2ddc0418b74806300140848b82800f006c0034025836e2a6200dc00500be2e0a003c005170602340038b84800b005492c8239000a006c48b8aa51b622d7200dd259038a002c7ed85bb068e009400d8b84804b358c7c490cb072e3c9428c85dd026e0bb43e5401b838a002c92c8239000a006c3d78f79004a068c018891b102a2462018d0991ef2047492d8f771531009634b81650a3e496c54c401ba4b21a5c0e2800b0946424c2a74005838a002c0028b4c803304747bb8de10f1a091470380fe801f04745a54007836e292a002c34b168a2ce47138b47001e063c5c240038c7e18f400185db000610e40034003800a000c00c8037004a357200cc019000e051431f863d0069006631f863d0032006c01880359616356a018d2d50037001400c8d5d000634140038031088a006a018c019000a357400180259a0a180c6ad40198032) (ReplayFast.packedGroup 6 0x20c04740a581963dca007c4d51f42079a005cf490ee6003c005408d83e230da004c0090113034405c874e80d726d4118896880b31cd4018847080a70d2417980591b3a448434583490156238c7ed92590ca61cd40188eb901723abc63983d71f2e03240294059a2421a2c1a480ab11c63f6c179865325d601640358d970e6a02bc6c98c7307ae014c7cb406ba5d6448434583490156238c7ed8653015a02c47548c7307ae105439a805389322f4c035847500a61fa490782370c0e1f242be8035022a083c807836b18e901ae5e5929107f90166890868b24b200c601884b6809b2db429288ea808302244d8402f8472008a00ecdd91c6e06646f7401780d201ac1284009817e3aca001c01701660074001804d005e0052001c0030166002200ec0030166005c052804d0011005e31385310045000e08c86bd0a2a490410d83771f4e001c0e080590ae203bc020808d1ffe3ee47c78017003a02a425984af05b6402c001922e80b3046401180590ab6190202cc21b0a2a0ddc0e081eb0d7a0b8c02c83cb11b2023202cd241071a03bc35e851504360b8c02c40bf9d6e13ac71b400b884a002a05dc4a5001502e620f800a80cb0194005406780ce002a058c423001502be20e800a815b108400540a18946002a044c5c70015020e27484ce810313a47c640058a12001203dc50b000901d622c800480d714ec00240698a22001202bc67f000901562e781d8808709bc965404183d23d4201ec345125d00ee08e8f6e805f0474056402780760052011c06900ae00140118089007a009c03d806b008600bc35f850f008201541c0807480f700bc0358057000a1434040807b00ea0c34021804106fa40dc4248185052a12cc69f8aa707f63802020c083007a01047ad87910f66005405884d706360c7c1f486170c2609142cb90710b7602e4057859c80f7005401e802700460224050808301623c9c3cb8f7700f5015e03480bb00ea020c0358043002a131402b80bf1eda010601180890ece010205fc05706e20c341be836702ce01ec01e80270a4a3d8c97940419f3e010205dc0bb014200f4013802301120e0403582d1002902ee041803d004e008c044838102d6034c00a40098012234205cc009174102c60048a4c815f00243f340ad80122c62052c0091201028600489348113002456c408380122d62040c009114501ee0048b7080eb0024556402780122e92011c00900d2008c0138b92804700240178022804f002403583331739008e49a8027155a00f40118ba480d7002459a4027801246140b3838f061a009c002806906ea00f45d2834518ba2dc45c08b730c96196419e81292359009e0048b9d0012009c59a4057801202dc526402780d2009c01e9185030a344414b838f06ea02841a280bb049e37c41fd9071172d009e004806906ea00f4556802f126a02840134041801226ea01ec009005e010456c803d155a0224004804300822b64082803d155a195c1b780570d6e0c341548080807b002401e404380122e72020c009002a01041cf830d00d240840b3802f126a015c5c981f916b2067438b8769008501a60048a1c80af0024020802f014a2872021cdb5137501060048aad007b00540178b59149a44145b8402f8012090a013c009174a2e4c011c19516e1007e14280fc80371a0418680348023255c488400d85ea2792004c1e50106003400880091a223c6c1c781e5015a0d14058833900362c1409b8141027a487a00dc65b03521132006c01f001a006c5a68b5b036e2cfa00fc1e5001201a43ea8011002a01047678f7911fe4524578907d048a46cc1ba801f1c06020c0e98cab068a04c40b4401180120d14004801b03ca0034017802300f60042011c02b003a008c014851123e21bec0868493016e151c86b8206802300bc03487d51ef2079402b8027000a003400d80690fba1eac3ea87a3213207944fe8a1f18ea13143218011034215dc01e87cf002a0c24552402f801a006c03487d5213200240f28075000a01ec01380bf13fa00bc50f90d30232010c0358245002206843508c6b195501ae03487d52132434c3ee87ab0f463de4057851d00d501ee004801b03ca0a64688838f016e4a141528010804f002c0068005003601a43ea8f7903ca009c12280af2186287c05b8a44804f196c03487d503ca004483980b707d2009a03ac009001a006c0f2808300ea287c03487d31dce284c50d8315140d01d68f380be80af02dc0088245025d00be4fe914900290026006801b00122b6c56881b7158d002632d8015005e003400d86bf00d21f7c3b581e5015a3e7c1be805700ea002403d8927172a2534552837101b20c348108cb5171e059c00281ed16cd01ee00d80690fbe1dac0569057001a079401780570fa63b9c0fc893701b246c203ac8ff1b6a2caa02bc65b0d7e010410680b7000a2cdc595851d0d3a2c82017c01b03ca00bc4fb801513ce015c8a78a1b00ea275414c91b280eb01a43e98ee723e5015e4fe865b002a006c8a4811b023e279c03487df0ed61f743d58a1301ae209c4fb802f0faa42640f28041015a002c02b824520e60fa45a9818309a619fc2608d270bb205d420689ae80af0104509849f0c8642647bc83190c320c2c26980b907d60e0c1c282c300c20a0a017c00d143d006e006801b143e015c00d81e5001a02dc5ad802f126d)))) (q (q (ReplayFast.packedGroup 6 0x40058027018611ec24b875d1d6e365c0298b9f1d5200e400e82cf1dc63a3200eceb503b6074400e40278032009c0478416804f01bc005401d9c1a050472340198016006401182850b52014a00ccf4b019e105a005c02300060064948800b1d1a3b8c20b400b8016398413e826f04f63ae40008a771b2d002e4cf802300324a4475a84e3003a2d344d5800b07d2038200ec003004e00744aa896f132242d445c80b71309009e01180031d6a138c17f8e8d13ba25144a4801d804602bc71d89bc8033398475a801d1d1a009c6ec802f0032365a017c27b1d99009e8058d9703be09ec36c8fed004e166401785a900860002017c0411d71009e2ea838b1d710076001801d1bb2402c0768027036627a400040278006008c75a84e30dde06e405282db05ba3a8c4de401d9cc200746cb8ecd04fe06cc75c80010b52175200eceb5003305140a881571c1a07746f7401380461acc3288f0700aa1aac356840f011900465e68022801f000c0118ac124b22d344c982f5001e0d045a7400f81421be2003d2590045000e0118347004600440598019000600cc5a684c30472003a001c019004600440e280030026001c4c880af132d001e0118011003a08e40e280030026001c00a8027015e22e492d8962804f22f492d8966803b008c3a487ab0022004c0e280a10a9e147c4de40198046004405981c5000e00544cc88b11312047411c8019005d0046011801d038a009c0508023038a08e400c8fdb0ca600740088003000e3dc406a8d1b027605a404b402f8046071401780a11bdd00be01181c50006001c3e68414804f008c00a823901662d3455281e716de1d2402b879509aa130c58e802522de280a00ec023002202cc0e280030026001c00a86bb005e0dd411c801d16da080c013864b0a3e028482a803f06fa395c01e401d804600740598007124e008c00881c5005e007411c801906ea000c00980070d76028401f8d1b1cae32bc01e837d008a00d448580bf004a240a022c0a1001202bc539802511f1007601181c50166005408e8b4d01423dc40178fdb0cd20dd408c80110006001c35d82390032346c01f85891cae017c5fe818900b600748d1902d1d1900fe01186bb06ea006468d8caf1fb6000c05381b300023c6c11287390b0211bc022402f8046005411c803f023a00ba01fc007118a008c00980b3169a27e4500819513a500be01180b30006004c00388c5119a231c464820111a50046001829d0159000e01180031c4e26c2001c0231c4e1ec40098007005e006401f80510cda004400180a11cc2008c28f8eb71c4e1ec44ce8bb68007000c00a808b1699014601187b1005e006401f805d014201440598b4c80bb008c7f08e27000e39845f180d480a3008c00a803f005e389c18f87490f2a1ec400c8fa500ae135426180cb00a245bc0128b1e80a3094c50880a11cc100fe01187b1005e00647138245007e014405080b3171501460118fe11ee203540a881b30b52000201fc023002a00bc7138013000e000c3368011007e04745a68195152500fe01180071c4e24aa008c011002900d6009800725be0052019c003000e22d400a401980463dc400c856701f2368a00cc0230166008c25b801908d23d5c2358a61000e194c7ed8033033645bc01f858716a600d40288115031100fe0038d71031200fa028c007007e161c04b8dcf119d00fe0038d7123de373c46540339f26006657b80230032389c24e80130d7635fc09b837d143228443198a048033122c57b84071db202a2009c019142a004c0114019804606ac7138e3a80270dd435d809b072e0f22003c213000d0026324864b16d9001e00c80b1019612dc065802306ee1aec1e78019000e0144058872f03263dc41d58009018a365c7238dd9006606fc0098e0c8013008c05883770d760f3c003872f0012365c032806700ba00640288dd91c8e0f2416d8193007e3aa439a80ad1d664094783809107a6000475d86e505a612143b682b312d6114c0e48eb7092e30da01fc0230032001c058803e8013008c00c80070162002401fc3fd0b1a3f6a004c02306ee1aec1e78019000e0144058872f07920b6c0c98f71015a0024009c13b0472310a004c0230e6a1aec8128f07000200245dd8bb720d22672004c0610012019c05c8e451d4e382c7588ead090a0734169854d05a900266ba8d931ad635bc53d803f039a2f1a003c02301a202c400c80c7000e12dc1bb86bb00260f24042809d006e028c0d881bb02ba034c098802306623f6c024800881a70ffc1ee83db010d021601180d10162006406383770d76004c1e480d3024600bc06b916f035a02143dd87c2810b008c1bb86bb079e031c05180d10162006400384b700260f2416d8f711fb6002433480490c72021206bc0c706ee0af2069c1c7037a057413981a481a3008c1bb86bb079e031c17d80b107923dc40a8900b00f203440e3869f06c20692063c01913ea008c713802306ee1aec1e78fb30162105a004cbbb080e002200cc0230d760ddc1e483cf05b6006418090d70132031a051c0230d76028a068d00b2409006600c8022819702cc01140bf8142146c32687ad24d102be28f80ae8163071401140af814233fa056cfdb004502ae52380228153473425b408f804619442e58707228101fe011841907c24a3421c823f00fd012601186510092) (ReplayFast.packedGroup 6 0xf8433e859f010e1cd40038013074a0df400c800d03f602ac079815d001611cc3e6801505460de40838016801b00041d2839f0cfa006404940098002019405f839f00360ae450a40058002025c783808c8003000403780028003000c004801f000a02140068043000226f40178953133622dc02e8011135100060048003010a007c0068043001e000457b80731cb1000600080090006021400f800d0016168c6cf8d8d0006021400f8735000a0bcc00c80c70186151c03b8c7302e60c346bd8028801f00240018085003e16a400640018012000c042801f001a010c2d48003010a0004138800f0046002c05c841118e6267472f4023801e2bdc25b84bd1cb203bc4ce8baf0421003e0008275018e39645d78e8b0172122c0054005803e00240018085001a00cc0218023000a0494012802d1546000c09d8009010a007c006804305e6006439a85a90b4602d425f8071001e07a4014c02900f5003e000806100124644005801f0b32014405682c11c9239641318ed3137a417400780bb055d00b625b820914c201f402840258006008c002813b0012021400f80250019008e0048003010a007c0068141004600962d480a88047009410280030012021400f800d008600cc179806d00fa28440288209004500960048003010a007c0068043096e002c06285a900720b6c5c6899d1cb100160018085003e003417980090032057409880050662012403b80dd01a5001600f8009000602140068043004a06f4002924b154500160048003010a007c0068043000a12dc28b809f007500160018085003e003400487350b522d0c00280298006021400f87350016272c0444025803e000c042800d00660bcc01281b1035e00da012c01f0012000c042800d008600941fe8d0d142900960ae8003010a003400c8029004a00fc2d4837921f2310a014c00302ba3c8c0988133010a003402180330a2e343403e8253010226dc23b80750c0d00960ae8003010a00340218019096e002c06285a91cb243e4071825280430ae4018401f8006021442680090016007c0508b8a803f035c142808e8037006488c833f06be0ce2007c5230a5a2662004c003010a003c0068009009e0fb42ca85d4801f002400180850032018c0a28157201605440b4801b0d020c3419b809b067e0cf42608bcf04b6345c78d921b06fa4004014802d01e6020c15c80dd003e009401083e9167a17e45618033001e00dc269835d0f26016c85b88a901b20a1a010c0f51dfa465c06d8f3c803f0ae400180850061006e0018145010a006c40780a88037000c04280d3082d0026001808500320084004814500f20a140b4803d0672006c0514009803e0914001808500320bcc006858d0b12105c783809517764ab406780cd061a002c0208051025204ec0228035002a0a8c0048ded1d3e2c5c590907d09a237043a04045a55a002c1798019012a0c345dd87351e22370c0128c4d0111010600c803d016e006c0284039803200e400140218006021401084148073050401c401f800602144ce80190af6007c2ea800c807b2f3c7a584be806b00d45ca403b8fd2016201ac4b7004500c625b800b014227ca008c1f90075001603480048007004400140238142002a00ec0c5096e002a001c00300be022c01a80410d1600740118d090062002a011c0030116010402f8035018e2bdc005802301e61cbc80580d0804741ac029401d8006168c04540039a3e029c0018ebd1be6029405780452142029c6f980a525ca16ac24681ef016d000e05385190046038400180c7003a011c01e800b012202cc16d80d51d4a2e6a01ecb6d093a012c01e84488097029c5c4851f1735011e001801d018e029c011804d0a3201fa00ec0c7082d000e07080a700462db406f8e8f00060074023806b243e03d485040479e36011c142925c808f04447318ebf1e96015c06080cf097a002a00ec0e1014e008c5b680df0a32012c02381111cc63afc7cd803d1d4a0072023c02316da029c070804b1e36037c7478003050a0ae44b4804701ca019a025ce8f014e037c000921f17ce09dc0258ebf01cb2ecc85040e1814e17ba06fc9bd0a3e26aa035d21f0eba2f9a011c0a70bde008a00ec0a7003a006401a401d8d1a3c6c50c801d1dfe01aa011cec100463afc28c80a7003200d434680e1082e106406f803d005a267490d801d1d4a2862070c0c70916428206fc0a7082e106401e8439133a48346a140238b76008a057c0a50bed015e02780539d5602e46cc4039867e0ce418680ae801f015c007890b120e412c0174023803200e2006c0530045000e001800c81b3000c45f40d7a522008a06ac2550045034e001820e80ab015401140d18006318a065c0030ddd031e0018ee28187000c39840bf8cea008a05bc1d5004502ce00182fc816338ec01140af800647f2056c0030e8d02a69808022814f1f6401140a38006484a04ed1890045026e8d08022812f238c01140918006301a046cf650045022e4498022810b1394011406f89c6008a033c67b00450196359802280bf1944011405d800625b202bc0031581014600183a8808b000c18140438b96008a020c5cf004500fe00182fe807b174401140398cf2008a01ac677004500ce3358022805f003c45740278692008a00ec00304cd006632980228017008c00584e51d69002e00180230032)) (q (ReplayFast.packedGroup 3 0x25c032867d003200141d383a5016201542cf85a9081e02fc01583e1010e36cc4ce800d0012046400781fb01e60572007c005000202c404b85a900aa0f8433e859f010e00441d383a5081e01940158db3017e26740068735000e003c77e8020802300041cf801a801f000400283a7074a025c05885a900aa103c032802b07c219f42cf80871b6602fc4ce800d00120464783809d0e6a001c72c815d0f0211cc00e400d800e402c07780cb18ee3964005815d018a0264903400980020194058809700aa001405f899d07c219f42cf8087001a00fc004400d80020194058809700aa103c002839f017e26746d98f07013a) (q (ReplayFast.packedGroup 1 0x2140008065000e02fc7cb8004800f001c0028c730005001e002800321fe000404b91df013900160038005017a03244d084bd0016028443440058002) (ReplayFast.packedGroup 0 0x270006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33586 : (runProg 6 (evenMask 217) (s33586,get4 s33586 0) p33586).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h56 h64 h76 h84 h90 h91 h99 h106 h107 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u27 := (R u91 Z1341 91)
  have u35 := (R u99 Z1765 99)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have good : Claims4 f s33586 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4091,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z782,(R (R Z5276 u22 22) u106 106),Z782,Z782⟩,⟨Z1761,(R Z6064 u28 28),Z1761,Z1761⟩,⟨(R u56 Z2884 56),Z7186,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4615 u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z989,Z5525,Z989,Z989⟩,⟨(R u7 Z1987 7),Z6320,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7623 u44 44),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z5010 u38 38),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5688,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2339,Z6514,Z2339,Z2339⟩,Z3425⟩,⟨⟨Z632,(R (R Z5141 u38 38) u84 84),Z632,Z632⟩,⟨Z1557,(R Z5827 u50 50),Z1557,Z1557⟩,⟨(R u121 Z2542 121),Z6805,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4231 u22 22) u50 50),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u76 Z803 76),(R Z5328 u90 90),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1834,Z6124,Z1834,Z1834⟩,⟨(R u121 Z2951 121),(R Z7289 u44 44),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z292,(R (R Z4715 u53 53) u117 117),Z292,Z292⟩,⟨(R Z1074 u117 117),Z5564,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u56 Z2038 56),Z6366,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z3243,(R Z7735 u28 28),Z3243,Z3243⟩⟩,⟨⟨(R Z461 u12 12),Z5035,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u91 Z1368 91),(R (R (R (R Z5721 u38 38) u53 53) u107 107) u117 117),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2409,(R Z6560 u28 28),Z2409,Z2409⟩,Z3472⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5164 u84 84) u107 107),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1594,(R (R Z5864 u53 53) u117 117),Z1594,Z1594⟩,⟨Z2643,(R Z6859 u44 44),Z2643,Z2643⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4379 u38 38),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z856 65),(R (R (R (R Z5369 u38 38) u53 53) u90 90) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1861,Z6188,Z1861,Z1861⟩,⟨Z3018,(R Z7413 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z321 71),(R Z4925 u22 22),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1129,(R (R (R Z5613 u53 53) u106 106) u117 117),Z1129,Z1129⟩,⟨Z2083,Z6416,Z2083,Z2083⟩,⟨Z3318,(R (R Z7765 u28 28) u44 44),Z3318,Z3318⟩⟩,⟨⟨(R u76 Z579 76),(R (R (R Z5064 u22 22) u84 84) u107 107),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u91 Z1392 91),(R (R Z5760 u106 106) u107 107),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2449 u107 107),Z6656,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3563⟩,⟨⟨Z701,(R (R (R Z5199 u22 22) u90 90) u107 107),Z701,Z701⟩,⟨Z1650,Z5986,Z1650,Z1650⟩,⟨(R u56 Z2673 56),Z6896,(R u56 Z2673 56),(R u56 Z2673 56)⟩,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4467,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z941 u27 27),(R Z5402 u90 90),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R Z1923 u117 117),(R Z6256 u28 28),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7526 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),Z4971,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1169 71),(R Z5658 u38 38),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u76 Z2286 76),Z6472,(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3357⟩,⟨⟨(R u76 Z595 76),(R (R Z5109 u50 50) u84 84),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1487,(R (R (R Z5792 u53 53) u107 107) u117 117),Z1487,Z1487⟩,⟨Z2489,Z6702,Z2489,Z2489⟩,Z3613⟩,⟨⟨(R u71 Z736 71),(R Z5240 u22 22),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z6026,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u56 Z2831 56),Z7051,(R u56 Z2831 56),(R u56 Z2831 56)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4119,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z788,(R Z5285 u22 22),Z788,Z788⟩,⟨(R u99 Z1792 99),Z6082,(R u99 Z1792 99),(R u99 Z1792 99)⟩,⟨(R u56 (R u54 Z2891 54) 56),Z7246,(R u56 (R u54 Z2891 54) 56),(R u56 (R u54 Z2891 54) 56)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4628 u50 50),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z996 u28 28),(R Z5534 u38 38),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u71 Z2007 71),(R Z6336 u44 44),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3200 126),(R Z7649 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5017 u53 53) u106 106) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1242 57),(R (R (R Z5694 u50 50) u53 53) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2346,Z6524,Z2346,Z2346⟩,Z3443⟩,⟨⟨Z646,(R (R (R Z5148 u84 84) u106 106) u107 107),Z646,Z646⟩,⟨Z1577,(R Z5838 u50 50),Z1577,Z1577⟩,⟨Z2590,Z6816,Z2590,Z2590⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4251 u22 22),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z814 1),(R Z5344 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u99 Z1846 99),Z6134,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u121 Z2955 121),(R Z7322 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z296,(R (R Z4904 u22 22) u84 84),Z296,Z296⟩,⟨Z1105,(R (R (R Z5573 u50 50) u53 53) u117 117),Z1105,Z1105⟩,⟨Z2057,Z6382,Z2057,Z2057⟩,⟨Z3257,(R Z7743 u28 28),Z3257,Z3257⟩⟩,⟨⟨Z493,Z5041,Z493,Z493⟩,⟨(R u91 Z1373 91),(R Z5731 u38 38),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2417,Z6572,Z2417,Z2417⟩,Z3500⟩,⟨⟨Z683,(R (R Z5172 u50 50) u84 84),Z683,Z683⟩,⟨Z1603,Z5958,Z1603,Z1603⟩,⟨(R u99 Z2649 99),Z6883,(R u99 Z2649 99),(R u99 Z2649 99)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4392,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z878,(R (R Z5381 u90 90) u106 106),Z878,Z878⟩,⟨Z1870,Z6200,Z1870,Z1870⟩,⟨(R u57 Z3029 57),(R Z7450 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4930 u22 22),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1139 7),Z5625,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2095 57),(R Z6434 u44 44),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3322,(R Z7791 u44 44),Z3322,Z3322⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z5068 u22 22) u84 84),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u91 (R u76 Z1430 76) 91),(R (R (R Z5764 u53 53) u106 106) u117 117),(R u91 (R u76 Z1430 76) 91),(R u91 (R u76 Z1430 76) 91)⟩,⟨(R Z2453 u107 107),Z6668,(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3569⟩,⟨⟨Z705,(R (R (R (R Z5204 u22 22) u53 53) u90 90) u117 117),Z705,Z705⟩,⟨Z1655,Z5994,Z1655,Z1655⟩,⟨Z2686,Z6900,Z2686,Z2686⟩,Z3830⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4528 u38 38),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u91 Z958 91),(R (R (R Z5408 u53 53) u90 90) u117 117),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1961,(R Z6280 u44 44),Z1961,Z1961⟩,⟨Z3105,(R Z7568 u28 28),Z3105,Z3105⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4987 u53 53) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1175 71),(R Z5664 u106 106),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2295,(R Z6480 u44 44),Z2295,Z2295⟩,Z3375⟩,⟨⟨Z606,(R Z5115 u84 84),Z606,Z606⟩,⟨Z1497,(R (R (R (R Z5803 u50 50) u53 53) u107 107) u117 117),Z1497,Z1497⟩,⟨Z2499,Z6713,Z2499,Z2499⟩,Z3618⟩,⟨⟨(R u71 Z745 71),(R Z5246 u22 22),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1712,Z6036,Z1712,Z1712⟩,⟨(R Z2851 u53 53),Z7115,(R Z2851 u53 53),(R Z2851 u53 53)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4165 u50 50) u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u76 Z795 76),(R (R Z5292 u22 22) u50 50),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R (R u99 (R Z1813 u67 67) 99) u107 107),Z6092,(R (R u99 (R Z1813 u67 67) 99) u107 107),(R (R u99 (R Z1813 u67 67) 99) u107 107)⟩,⟨(R u57 Z2940 57),Z7262,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z269 u38 38),Z4647,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R (R Z1047 u22 22) u53 53),(R Z5543 u106 106),(R (R Z1047 u22 22) u53 53),(R (R Z1047 u22 22) u53 53)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6348,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u126 Z3206 126),(R Z7694 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5023 u50 50) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5704 u53 53) u117 117),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u126 Z2384 126),Z6532,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3451⟩,⟨⟨Z651,(R (R Z5152 u84 84) u106 106),Z651,Z651⟩,⟨Z1583,Z5846,Z1583,Z1583⟩,⟨(R Z2608 u118 118),Z6837,(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3710⟩⟩,⟨⟨⟨Z35,(R Z4283 u90 90),Z35,Z35⟩,⟨(R u65 Z840 65),(R Z5355 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u99 Z1850 99),Z6164,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u121 Z2959 121),Z7340,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4912 u84 84) u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1114,(R Z5587 u38 38),Z1114,Z1114⟩,⟨Z2069,Z6394,Z2069,Z2069⟩,⟨Z3263,(R Z7747 u28 28),Z3263,Z3263⟩⟩,⟨⟨(R u91 (R u76 Z522 76) 91),(R (R Z5047 u53 53) u117 117),(R u91 (R u76 Z522 76) 91),(R u91 (R u76 Z522 76) 91)⟩,⟨(R u91 Z1379 91),(R (R Z5741 u38 38) u50 50),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2429,(R Z6588 u44 44),Z2429,Z2429⟩,Z3512⟩,⟨⟨Z687,(R (R (R (R Z5179 u50 50) u53 53) u84 84) u117 117),Z687,Z687⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5970,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u99 Z2656 99),Z6887,(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4415,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R (R Z5386 u53 53) u90 90) u107 107) u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1895 u38 38) u53 53),Z6224,(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,⟨(R u121 Z3046 121),Z7490,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4935 u22 22),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u7 Z1146 7),(R (R Z5634 u53 53) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2145,Z6444,Z2145,Z2145⟩,⟨Z3333,Z7834,Z3333,Z3333⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z5080 u84 84) u90 90),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1464,(R (R Z5777 u50 50) u106 106),Z1464,Z1464⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6682,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3593⟩,⟨⟨(R u7 Z714 7),(R (R Z5224 u22 22) u38 38),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1659,Z6010,Z1659,Z1659⟩,⟨Z2706,(R Z6936 u28 28),Z2706,Z2706⟩,Z3854⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4559 u106 106),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z973,(R Z5511 u106 106),Z973,Z973⟩,⟨(R Z1971 u118 118),Z6296,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z3117,(R Z7589 u28 28),Z3117,Z3117⟩⟩,⟨⟨(R u71 Z365 71),Z4994,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u56 Z1191 56),(R Z5672 u107 107),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6488,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3384⟩,⟨⟨Z620,(R (R (R Z5123 u53 53) u84 84) u117 117),Z620,Z620⟩,⟨(R u126 Z1535 126),(R (R (R Z5812 u53 53) u107 107) u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2504,(R Z6760 u44 44),Z2504,Z2504⟩,Z3635⟩,⟨⟨(R u71 Z751 71),(R (R Z5260 u22 22) u38 38),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1741,Z6046,Z1741,Z1741⟩,⟨(R (R Z2873 u117 117) u120 120),(R Z7134 u28 28),(R (R Z2873 u117 117) u120 120),(R (R Z2873 u117 117) u120 120)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4203 u22 22),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z799,(R (R Z5302 u22 22) u50 50),Z799,Z799⟩,⟨(R (R u99 (R Z1817 u67 67) 99) u107 107),Z6112,(R (R u99 (R Z1817 u67 67) 99) u107 107),(R (R u99 (R Z1817 u67 67) 99) u107 107)⟩,⟨(R u57 Z2947 57),Z7281,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z288,Z4667,Z288,Z288⟩,⟨Z1060,(R Z5551 u107 107),Z1060,Z1060⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6358,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨Z3231,(R Z7727 u44 44),Z3231,Z3231⟩⟩,⟨⟨Z440,(R Z5030 u50 50),Z440,Z440⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5715 u38 38) u106 106),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2401,(R Z6550 u28 28),Z2401,Z2401⟩,Z3458⟩,⟨⟨Z657,(R (R Z5158 u84 84) u107 107),Z657,Z657⟩,⟨Z1588,(R Z5855 u50 50),Z1588,Z1588⟩,⟨Z2613,(R (R Z6844 u28 28) u44 44),Z2613,Z2613⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4300 u53 53) u90 90) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z849 65),(R (R (R Z5364 u38 38) u90 90) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u99 Z1854 99),Z6176,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u121 Z2963 121),(R Z7359 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4916 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1125 u118 118),(R (R Z5598 u38 38) u106 106),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z2079 u120 120),Z6406,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 Z3302 126),(R Z7761 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z5059 u22 22) u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u91 Z1388 91),(R (R Z5753 u106 106) u107 107),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2437,Z6600,Z2437,Z2437⟩,Z3522⟩,⟨⟨Z695,(R Z5186 u84 84),Z695,Z695⟩,⟨Z1640,Z5978,Z1640,Z1640⟩,⟨Z2661,(R Z6891 u28 28),Z2661,Z2661⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4431 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5393 u53 53) u90 90) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1902,Z6240,Z1902,Z1902⟩,⟨(R u121 (R u91 Z3059 91) 121),(R Z7512 u28 28),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4948 u53 53) u90 90) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1161 71),(R (R Z5648 u53 53) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6452,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3351,(R Z7849 u44 44),Z3351,Z3351⟩⟩,⟨⟨(R u76 Z591 76),(R (R Z5086 u84 84) u90 90),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R (R Z5784 u53 53) u106 106) u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2484,(R Z6692 u44 44),Z2484,Z2484⟩,Z3608⟩,⟨⟨(R u7 Z722 7),(R (R Z5236 u22 22) u38 38),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1692 65),Z6018,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6996 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3861⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R Z4587 u106 106),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z980,Z5520,Z980,Z980⟩,⟨(R Z1976 u118 118),(R Z6310 u28 28),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z3121,(R Z7594 u28 28),Z3121,Z3121⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z5003 u38 38) u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1210,Z5680,Z1210,Z1210⟩,⟨Z2328,Z6498,Z2328,Z2328⟩,Z3390⟩,⟨⟨Z626,(R Z5133 u84 84),Z626,Z626⟩,⟨(R u126 Z1546 126),(R (R Z5819 u53 53) u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2522 57),Z6793,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3663⟩,⟨⟨Z774,(R (R (R Z5268 u22 22) u106 106) u107 107),Z774,Z774⟩,⟨Z1754,Z6054,Z1754,Z1754⟩,⟨(R Z2877 u117 117),(R Z7168 u44 44),(R Z2877 u117 117),(R Z2877 u117 117)⟩,(R Z4079 u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4093,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z783 u12 12),(R (R Z5278 u22 22) u107 107),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1762 u106 106),Z6066,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u56 Z2885 56),Z7200,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4619 u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z992 u28 28),Z5527,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u7 Z1992 7),Z6328,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3195 126),Z7632,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z5011 u38 38),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5689 u53 53) u117 117),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2342,Z6516,Z2342,Z2342⟩,Z3427⟩,⟨⟨Z635,(R (R (R Z5142 u38 38) u50 50) u84 84),Z635,Z635⟩,⟨Z1562,(R (R Z5833 u53 53) u117 117),Z1562,Z1562⟩,⟨(R u121 Z2547 121),Z6807,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4237 u22 22) u53 53) u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z804,(R Z5332 u90 90),Z804,Z804⟩,⟨Z1837,Z6126,Z1837,Z1837⟩,⟨(R u121 Z2952 121),Z7290,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z293,(R (R Z4716 u53 53) u117 117),Z293,Z293⟩,⟨(R Z1075 u117 117),Z5565,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u56 Z2047 56),Z6368,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3244,(R Z7736 u28 28),Z3244,Z3244⟩⟩,⟨⟨(R u76 Z467 76),(R Z5036 u50 50),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u91 Z1369 91),(R (R Z5726 u38 38) u50 50),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2411,(R Z6562 u28 28),Z2411,Z2411⟩,Z3475⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5166 u50 50) u84 84),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1595,Z5868,Z1595,Z1595⟩,⟨(R u99 Z2645 99),(R Z6874 u44 44),(R u99 Z2645 99),(R u99 Z2645 99)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4383 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z859,(R (R Z5371 u38 38) u90 90),Z859,Z859⟩,⟨Z1862,Z6192,Z1862,Z1862⟩,⟨(R u57 Z3019 57),Z7418,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4926 u22 22) u38 38),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1132 7),(R Z5616 u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2086 57),Z6428,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3319,(R Z7766 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z5065 u22 22) u84 84),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u91 Z1393 91),(R Z5761 u106 106),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2450 u107 107),(R Z6660 u44 44),(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3564⟩,⟨⟨Z702,(R (R Z5200 u22 22) u90 90),Z702,Z702⟩,⟨Z1652,Z5988,Z1652,Z1652⟩,⟨(R u56 Z2683 56),(R Z6897 u44 44),(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3826⟩⟩,⟨⟨⟨Z141,Z4496,Z141,Z141⟩,⟨(R Z942 u27 27),(R (R (R (R Z5404 u50 50) u53 53) u90 90) u117 117),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1951,Z6260,Z1951,Z1951⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R Z7527 u28 28) u44 44),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4975 u53 53) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1171 71),(R (R (R Z5659 u38 38) u53 53) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u76 Z2287 76),Z6474,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3359⟩,⟨⟨(R u76 Z596 76),(R Z5110 u84 84),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1490,(R Z5794 u107 107),Z1490,Z1490⟩,⟨Z2491,Z6708,Z2491,Z2491⟩,Z3614⟩,⟨⟨(R u71 Z739 71),(R (R Z5241 u22 22) u50 50),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z6028,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u56 Z2832 56),(R Z7058 u28 28),(R u56 Z2832 56),(R u56 Z2832 56)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4121 u22 22) u84 84),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u76 Z790 76),(R (R Z5286 u22 22) u50 50),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u99 Z1794 99),Z6084,(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R u56 (R u54 Z2894 54) 56),(R Z7249 u28 28),(R u56 (R u54 Z2894 54) 56),(R u56 (R u54 Z2894 54) 56)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4635 u53 53) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1023,(R (R (R Z5538 u38 38) u53 53) u117 117),Z1023,Z1023⟩,⟨(R u99 (R u71 Z2010 71) 99),Z6340,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u126 Z3202 126),(R Z7689 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z5020 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1244 57),(R Z5696 u50 50),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2347,Z6526,Z2347,Z2347⟩,Z3445⟩,⟨⟨Z647,(R (R Z5149 u84 84) u106 106),Z647,Z647⟩,⟨(R Z1578 u27 27),(R (R (R Z5839 u50 50) u53 53) u117 117),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2596,Z6817,Z2596,Z2596⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4263 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z817 1),(R (R (R Z5348 u53 53) u90 90) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u99 Z1847 99),Z6138,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u121 Z2956 121),(R Z7333 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4907 u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1108,(R (R Z5577 u53 53) u117 117),Z1108,Z1108⟩,⟨Z2058,Z6384,Z2058,Z2058⟩,⟨Z3258,(R (R Z7744 u28 28) u44 44),Z3258,Z3258⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R (R (R Z5043 u50 50) u53 53) u117 117),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R u91 Z1375 91),(R (R (R Z5734 u38 38) u53 53) u117 117),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2418,Z6580,Z2418,Z2418⟩,Z3501⟩,⟨⟨Z684,(R Z5173 u84 84),Z684,Z684⟩,⟨Z1606,Z5960,Z1606,Z1606⟩,⟨(R u99 Z2651 99),Z6884,(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4399 u50 50),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z887 u22 22) u50 50),(R (R Z5382 u90 90) u107 107),(R (R Z887 u22 22) u50 50),(R (R Z887 u22 22) u50 50)⟩,⟨Z1871,Z6212,Z1871,Z1871⟩,⟨(R u57 Z3030 57),(R Z7451 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4931 u22 22) u50 50),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1141 7),(R Z5626 u50 50),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2126 121),Z6438,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3324,(R Z7792 u44 44),Z3324,Z3324⟩⟩,⟨⟨(R u76 Z584 76),(R (R (R (R Z5069 u22 22) u53 53) u84 84) u117 117),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u76 Z1439 76),(R Z5766 u106 106),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2454,Z6672,Z2454,Z2454⟩,Z3570⟩,⟨⟨(R u7 Z707 7),(R (R Z5206 u22 22) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1656,Z5996,Z1656,Z1656⟩,⟨Z2694,Z6915,Z2694,Z2694⟩,Z3831⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4531 u38 38) u50 50),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u91 Z961 91),(R (R (R Z5413 u53 53) u90 90) u117 117),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1963,Z6284,Z1963,Z1963⟩,⟨Z3114,(R Z7578 u28 28),Z3114,Z3114⟩⟩,⟨⟨(R u71 Z362 71),Z4990,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1177,(R Z5667 u106 106),Z1177,Z1177⟩,⟨Z2310,Z6482,Z2310,Z2310⟩,Z3376⟩,⟨⟨Z609,(R Z5119 u84 84),Z609,Z609⟩,⟨Z1498,(R (R Z5806 u50 50) u107 107),Z1498,Z1498⟩,⟨Z2501,(R Z6721 u28 28),Z2501,Z2501⟩,Z3619⟩,⟨⟨(R u71 Z746 71),(R (R Z5248 u22 22) u106 106),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1714,Z6040,Z1714,Z1714⟩,⟨Z2868,Z7126,Z2868,Z2868⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4167 u50 50) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u76 Z796 76),(R (R (R Z5294 u22 22) u53 53) u117 117),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z6094,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u57 Z2941 57),Z7263,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4648,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1049 u53 53),(R (R Z5545 u50 50) u106 106),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u71 Z2018 71),Z6350,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3209 126),(R Z7695 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5025 u53 53) u107 107) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1279 121),(R (R (R Z5711 u38 38) u50 50) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u126 Z2388 126),(R Z6536 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3452⟩,⟨⟨Z652,(R (R (R (R Z5153 u53 53) u84 84) u106 106) u117 117),Z652,Z652⟩,⟨(R u91 Z1584 91),(R (R Z5848 u53 53) u117 117),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2610,(R Z6840 u28 28),Z2610,Z2610⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4291 u50 50) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z843 65),(R Z5358 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u99 Z1851 99),Z6166,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u121 Z2960 121),(R Z7354 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4913 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1116,(R Z5588 u106 106),Z1116,Z1116⟩,⟨Z2071,Z6398,Z2071,Z2071⟩,⟨(R u126 Z3291 126),(R Z7754 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u91 (R u76 Z525 76) 91),Z5050,(R u91 (R u76 Z525 76) 91),(R u91 (R u76 Z525 76) 91)⟩,⟨(R u91 Z1384 91),(R (R (R Z5743 u38 38) u53 53) u117 117),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2430,Z6592,Z2430,Z2430⟩,Z3517⟩,⟨⟨Z689,(R (R Z5181 u50 50) u84 84),Z689,Z689⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5972,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2657,Z6888,Z2657,Z2657⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4419,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5389 u90 90) u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1897 u53 53),Z6226,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z7491 u28 28),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨Z334,(R Z4936 u22 22),Z334,Z334⟩,⟨(R u7 Z1148 7),(R (R (R Z5639 u50 50) u53 53) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6446,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3335,Z7836,Z3335,Z3335⟩⟩,⟨⟨(R u76 Z588 76),(R (R (R Z5082 u50 50) u84 84) u90 90),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5778 u50 50) u106 106),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6686,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3595⟩,⟨⟨(R u7 Z716 7),(R (R Z5225 u22 22) u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1666 1),Z6012,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6961 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3858⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R (R Z4575 u53 53) u106 106) u117 117),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z974,(R Z5512 u107 107),Z974,Z974⟩,⟨(R Z1973 u118 118),Z6300,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z3118,(R Z7591 u28 28),Z3118,Z3118⟩⟩,⟨⟨(R u71 Z366 71),Z4995,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1199,(R Z5673 u107 107),Z1199,Z1199⟩,⟨(R (R Z2320 u46 46) u61 61),Z6492,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3385⟩,⟨⟨Z621,(R (R Z5127 u38 38) u84 84),Z621,Z621⟩,⟨(R u126 Z1536 126),(R Z5816 u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2505,(R Z6769 u28 28),Z2505,Z2505⟩,Z3653⟩,⟨⟨Z754,(R (R Z5261 u22 22) u38 38),Z754,Z754⟩,⟨Z1744,Z6048,Z1744,Z1744⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z7136 u28 28),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,(R Z4055 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4219 u22 22) u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z800,(R (R (R Z5303 u22 22) u53 53) u117 117),Z800,Z800⟩,⟨Z1818,Z6116,Z1818,Z1818⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7283 u44 44),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z289,Z4671,Z289,Z289⟩,⟨Z1070,Z5559,Z1070,Z1070⟩,⟨(R u71 Z2023 71),Z6360,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7728 u44 44),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z450,Z5031,Z450,Z450⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5716 u38 38) u106 106),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2402,(R Z6552 u28 28),Z2402,Z2402⟩,Z3469⟩,⟨⟨Z663,(R (R (R Z5159 u50 50) u84 84) u107 107),Z663,Z663⟩,⟨(R u91 Z1590 91),(R Z5856 u50 50),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2620,(R Z6845 u28 28),Z2620,Z2620⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4307 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z851 65),(R (R Z5365 u38 38) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1857,Z6178,Z1857,Z1857⟩,⟨(R u121 Z2964 121),(R Z7360 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4917 u53 53) u84 84) u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1126 u118 118),(R (R Z5602 u38 38) u50 50),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z2080 u120 120),Z6408,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3303 126),(R Z7762 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z5061 u22 22) u84 84),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u91 Z1389 91),(R (R Z5754 u106 106) u107 107),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2441,(R Z6614 u44 44),Z2441,Z2441⟩,Z3524⟩,⟨⟨Z696,(R (R (R Z5188 u53 53) u84 84) u117 117),Z696,Z696⟩,⟨Z1643,Z5980,Z1643,Z1643⟩,⟨Z2666,Z6892,Z2666,Z2666⟩,Z3787⟩⟩,⟨⟨⟨Z87,Z4439,Z87,Z87⟩,⟨Z917,(R Z5395 u90 90),Z917,Z917⟩,⟨Z1919,Z6244,Z1919,Z1919⟩,⟨Z3071,(R Z7518 u44 44),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z338 7),Z4966,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1163 71),(R (R Z5649 u53 53) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2210 u35 35) u44 44),(R Z6456 u28 28),(R (R Z2210 u35 35) u44 44),(R (R Z2210 u35 35) u44 44)⟩,⟨Z3352,(R Z7851 u44 44),Z3352,Z3352⟩⟩,⟨⟨(R u76 Z592 76),(R Z5102 u84 84),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1475,(R (R (R Z5785 u53 53) u106 106) u117 117),Z1475,Z1475⟩,⟨Z2485,(R Z6694 u44 44),Z2485,Z2485⟩,Z3609⟩,⟨⟨(R u7 Z723 7),(R (R Z5237 u22 22) u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1694 65),Z6020,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6999 u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3862⟩⟩,⟨⟨⟨Z194,(R Z4591 u107 107),Z194,Z194⟩,⟨Z982,(R Z5521 u38 38),Z982,Z982⟩,⟨Z1977,(R Z6312 u28 28),Z1977,Z1977⟩,⟨Z3123,(R Z7595 u28 28),Z3123,Z3123⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z5006 u38 38) u50 50),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1222,Z5682,Z1222,Z1222⟩,⟨Z2332,Z6500,Z2332,Z2332⟩,Z3415⟩,⟨⟨Z628,(R (R (R Z5134 u53 53) u84 84) u117 117),Z628,Z628⟩,⟨(R Z1547 u90 90),Z5821,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R (R Z2530 u50 50) u53 53),Z6795,(R (R Z2530 u50 50) u53 53),(R (R Z2530 u50 50) u53 53)⟩,Z3665⟩,⟨⟨Z778,(R (R (R Z5271 u22 22) u50 50) u106 106),Z778,Z778⟩,⟨Z1757,Z6056,Z1757,Z1757⟩,⟨(R u56 (R u54 Z2879 54) 56),(R Z7178 u28 28),(R u56 (R u54 Z2879 54) 56),(R u56 (R u54 Z2879 54) 56)⟩,(R Z4083 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4099 u50 50),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u76 Z785 76),(R (R (R Z5279 u22 22) u50 50) u107 107),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1763 u106 106),Z6068,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u56 Z2888 56),(R Z7217 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4623,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z994 u28 28),(R (R Z5528 u53 53) u117 117),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u7 Z1993 7),Z6332,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3198 126),Z7641,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5012 u106 106) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5692,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2344,(R Z6518 u44 44),Z2344,Z2344⟩,Z3428⟩,⟨⟨Z641,(R (R Z5143 u38 38) u84 84),Z641,Z641⟩,⟨Z1563,(R (R Z5834 u53 53) u117 117),Z1563,Z1563⟩,⟨(R u121 Z2548 121),(R Z6808 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4239 u22 22) u53 53) u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z808,(R (R (R Z5336 u53 53) u90 90) u117 117),Z808,Z808⟩,⟨(R (R Z1839 u35 35) u44 44),(R Z6130 u28 28),(R (R Z1839 u35 35) u44 44),(R (R Z1839 u35 35) u44 44)⟩,⟨(R u121 Z2953 121),Z7295,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z294,(R (R Z4719 u53 53) u117 117),Z294,Z294⟩,⟨Z1103,(R (R Z5568 u53 53) u117 117),Z1103,Z1103⟩,⟨(R u56 Z2049 56),Z6370,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3247,(R (R Z7737 u28 28) u44 44),Z3247,Z3247⟩⟩,⟨⟨(R u76 Z477 76),Z5037,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u91 Z1370 91),(R (R (R Z5728 u38 38) u53 53) u117 117),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2413,(R Z6564 u28 28),Z2413,Z2413⟩,Z3489⟩,⟨⟨Z679,(R (R (R Z5168 u53 53) u84 84) u117 117),Z679,Z679⟩,⟨(R u91 Z1597 91),(R (R Z5871 u53 53) u117 117),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2646,(R Z6878 u44 44),Z2646,Z2646⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4387 u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z864,(R (R Z5372 u38 38) u90 90),Z864,Z864⟩,⟨Z1863,(R Z6196 u28 28),Z1863,Z1863⟩,⟨(R u57 Z3020 57),(R Z7445 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4927 u22 22) u106 106),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1135 7),(R Z5617 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2089 57),Z6430,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3320,(R Z7767 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z5066 u22 22) u84 84),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u91 (R u76 Z1426 76) 91),(R (R Z5762 u50 50) u106 106),(R u91 (R u76 Z1426 76) 91),(R u91 (R u76 Z1426 76) 91)⟩,⟨Z2451,Z6664,Z2451,Z2451⟩,Z3566⟩,⟨⟨Z703,(R (R (R Z5202 u22 22) u50 50) u90 90),Z703,Z703⟩,⟨Z1653,(R Z5990 u28 28),Z1653,Z1653⟩,⟨(R u56 Z2684 56),Z6898,(R u56 Z2684 56),(R u56 Z2684 56)⟩,Z3827⟩⟩,⟨⟨⟨Z157,(R (R Z4519 u38 38) u107 107),Z157,Z157⟩,⟨(R Z943 u27 27),(R (R Z5406 u50 50) u90 90),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1954,Z6272,Z1954,Z1954⟩,⟨Z3102,(R Z7529 u28 28),Z3102,Z3102⟩⟩,⟨⟨(R u7 Z343 7),Z4979,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1172 71),(R Z5661 u38 38),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u76 Z2288 76),Z6476,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3372⟩,⟨⟨(R u76 Z598 76),(R (R (R Z5111 u53 53) u84 84) u117 117),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1495,(R (R Z5796 u50 50) u107 107),Z1495,Z1495⟩,⟨Z2497,Z6710,Z2497,Z2497⟩,Z3615⟩,⟨⟨(R u71 Z740 71),(R Z5242 u22 22),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1703 65),Z6030,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u56 Z2833 56),(R Z7072 u28 28),(R u56 Z2833 56),(R u56 Z2833 56)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4123 u22 22) u84 84),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u76 Z791 76),(R (R (R Z5288 u22 22) u53 53) u117 117),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u99 Z1797 99),(R Z6086 u44 44),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u56 Z2897 56),(R Z7252 u28 28),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨Z247,(R (R Z4636 u53 53) u117 117),Z247,Z247⟩,⟨(R Z1044 u22 22),(R Z5541 u38 38),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u71 Z2012 71),Z6342,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3203 126),(R Z7692 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z5021 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5698 u53 53) u117 117),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u126 Z2377 126),Z6528,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3446⟩,⟨⟨Z649,(R (R Z5150 u84 84) u106 106),Z649,Z649⟩,⟨(R Z1579 u27 27),(R Z5842 u50 50),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2602,(R Z6829 u28 28),Z2602,Z2602⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4275 u90 90) u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z821 1),(R Z5351 u90 90),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u99 Z1848 99),(R Z6154 u44 44),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u121 Z2957 121),Z7338,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4909 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1110,(R (R Z5582 u53 53) u117 117),Z1110,Z1110⟩,⟨Z2061,(R Z6386 u44 44),Z2061,Z2061⟩,⟨Z3259,(R Z7745 u28 28),Z3259,Z3259⟩⟩,⟨⟨(R Z515 u12 12),(R Z5045 u50 50),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u91 Z1376 91),(R Z5736 u38 38),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2420,Z6584,Z2420,Z2420⟩,Z3503⟩,⟨⟨Z685,(R (R (R Z5174 u53 53) u84 84) u117 117),Z685,Z685⟩,⟨Z1614,Z5964,Z1614,Z1614⟩,⟨Z2652,Z6885,Z2652,Z2652⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4405 u53 53) u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z897,(R (R Z5383 u90 90) u107 107),Z897,Z897⟩,⟨(R Z1893 u38 38),Z6216,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u57 Z3032 57),(R Z7483 u44 44),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4932 u22 22),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1143 7),(R (R Z5628 u53 53) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2128 121),Z6440,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3325,(R Z7808 u44 44),Z3325,Z3325⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z5072 u22 22) u84 84),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1447,(R (R (R Z5770 u53 53) u106 106) u117 117),Z1447,Z1447⟩,⟨Z2463,(R Z6674 u44 44),Z2463,Z2463⟩,Z3589⟩,⟨⟨(R u7 Z710 7),(R Z5222 u22 22),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1657,Z6000,Z1657,Z1657⟩,⟨Z2695,Z6920,Z2695,Z2695⟩,Z3833⟩⟩,⟨⟨⟨Z164,(R (R (R Z4539 u38 38) u53 53) u117 117),Z164,Z164⟩,⟨(R (R Z966 u67 67) u84 84),(R (R (R Z5414 u53 53) u90 90) u117 117),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1965,Z6292,Z1965,Z1965⟩,⟨Z3115,Z7586,Z3115,Z3115⟩⟩,⟨⟨(R u71 Z363 71),(R Z4991 u38 38),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1182,(R (R (R Z5668 u53 53) u106 106) u117 117),Z1182,Z1182⟩,⟨(R (R Z2316 u46 46) u61 61),Z6484,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3380⟩,⟨⟨Z615,(R (R Z5121 u50 50) u84 84),Z615,Z615⟩,⟨Z1499,(R (R (R Z5807 u53 53) u107 107) u117 117),Z1499,Z1499⟩,⟨Z2502,Z6726,Z2502,Z2502⟩,Z3620⟩,⟨⟨(R u71 Z748 71),(R Z5253 u22 22),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1735 u38 38) u50 50),Z6042,(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,⟨Z2869,(R Z7128 u28 28),Z2869,Z2869⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4176 u53 53) u84 84) u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u76 Z797 76),(R (R (R (R Z5299 u22 22) u50 50) u53 53) u117 117),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R (R u99 (R Z1815 u67 67) 99) u107 107),Z6100,(R (R u99 (R Z1815 u67 67) 99) u107 107),(R (R u99 (R Z1815 u67 67) 99) u107 107)⟩,⟨(R u57 Z2945 57),(R Z7268 u44 44),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z286,(R (R Z4659 u53 53) u117 117),Z286,Z286⟩,⟨Z1051,(R (R (R Z5547 u53 53) u106 106) u117 117),Z1051,Z1051⟩,⟨(R u71 Z2019 71),Z6352,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R Z3210 u118 118) 126),(R Z7708 u44 44),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z5028 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1280 121),(R (R Z5712 u38 38) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u126 Z2390 126),(R Z6538 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3454⟩,⟨⟨Z653,(R (R Z5155 u84 84) u106 106),Z653,Z653⟩,⟨(R u91 Z1585 91),(R (R Z5849 u53 53) u117 117),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2611 u118 118),(R Z6842 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4297 u53 53) u90 90) u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z845 65),(R (R (R Z5359 u53 53) u90 90) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u99 Z1852 99),Z6168,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R u121 Z2961 121),(R Z7356 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4914 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1119,Z5593,Z1119,Z1119⟩,⟨Z2074,Z6400,Z2074,Z2074⟩,⟨(R u126 Z3293 126),(R (R Z7759 u28 28) u44 44),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z5052 u53 53) u117 117),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u91 Z1386 91),(R (R (R Z5748 u38 38) u53 53) u117 117),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2431,Z6594,Z2431,Z2431⟩,Z3519⟩,⟨⟨Z692,(R (R Z5182 u50 50) u84 84),Z692,Z692⟩,⟨Z1637,Z5974,Z1637,Z1637⟩,⟨(R u99 Z2658 99),Z6889,(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4420,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z913 u84 84),(R Z5390 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1898,Z6232,Z1898,Z1898⟩,⟨(R u121 Z3055 121),Z7499,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4940 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1149 7),(R (R Z5643 u53 53) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6448,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3337,(R Z7838 u44 44),Z3337,Z3337⟩⟩,⟨⟨(R u76 Z589 76),(R (R Z5083 u84 84) u90 90),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R (R Z5779 u53 53) u106 106) u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6688,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3596⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5231 u22 22) u53 53) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1669 1),(R Z6014 u44 44),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6972 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3859⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R (R Z4576 u53 53) u106 106) u117 117),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z976,Z5513,Z976,Z976⟩,⟨(R Z1974 u118 118),Z6304,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z3119,(R Z7592 u28 28),Z3119,Z3119⟩⟩,⟨⟨(R u71 Z367 71),Z4997,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u56 Z1200 56),(R (R (R Z5676 u53 53) u107 107) u117 117),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R Z2321 u61 61),(R Z6494 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3386⟩,⟨⟨Z623,(R (R Z5128 u84 84) u106 106),Z623,Z623⟩,⟨(R u126 Z1541 126),(R Z5817 u50 50),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2506,(R Z6783 u28 28),Z2506,Z2506⟩,Z3656⟩,⟨⟨Z758,(R (R (R Z5262 u22 22) u38 38) u50 50),Z758,Z758⟩,⟨Z1750,Z6050,Z1750,Z1750⟩,⟨(R (R Z2875 u117 117) u120 120),(R Z7163 u44 44),(R (R Z2875 u117 117) u120 120),(R (R Z2875 u117 117) u120 120)⟩,Z4067⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4227 u22 22),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u76 Z801 76),(R (R (R Z5308 u22 22) u53 53) u117 117),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1830,Z6118,Z1830,Z1830⟩,⟨(R u121 Z2949 121),Z7285,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z290,(R (R (R Z4679 u50 50) u53 53) u117 117),Z290,Z290⟩,⟨(R Z1072 u117 117),(R Z5560 u50 50),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2030,(R Z6362 u28 28),Z2030,Z2030⟩,⟨(R (R Z3233 u61 61) u64 64),Z7732,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z459,(R (R Z5032 u53 53) u117 117),Z459,Z459⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5718 u38 38) u107 107),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2404,(R (R Z6554 u28 28) u44 44),Z2404,Z2404⟩,Z3470⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5160 u84 84) u107 107),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u91 Z1591 91),(R (R (R Z5858 u50 50) u53 53) u117 117),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2634 u35 35),(R Z6846 u28 28),(R Z2634 u35 35),(R Z2634 u35 35)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4311 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z853 65),(R (R (R Z5367 u38 38) u50 50) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1858,Z6180,Z1858,Z1858⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7367,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4920 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1127 u118 118),(R Z5603 u38 38),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z2081 u120 120),(R Z6410 u28 28),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3306 126),(R (R Z7763 u28 28) u44 44),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u76 Z577 76),(R (R (R Z5062 u22 22) u38 38) u84 84),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u91 Z1390 91),(R (R (R Z5755 u50 50) u106 106) u107 107),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2443,Z6622,Z2443,Z2443⟩,Z3545⟩,⟨⟨Z699,(R (R (R Z5189 u53 53) u84 84) u117 117),Z699,Z699⟩,⟨Z1646,Z5982,Z1646,Z1646⟩,⟨(R u56 Z2671 56),Z6893,(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3789⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4443,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z938 u27 27),(R Z5396 u90 90),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z1920 u117 117),Z6248,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7520,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),Z4967,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1165 71),(R (R Z5653 u38 38) u106 106),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2212 u44 44),Z6460,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3353,Z7852,Z3353,Z3353⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z5105 u84 84) u106 106),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1476,(R Z5789 u107 107),Z1476,Z1476⟩,⟨Z2486,(R Z6698 u44 44),Z2486,Z2486⟩,Z3610⟩,⟨⟨(R u7 Z725 7),(R (R Z5238 u22 22) u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1695 65),Z6022,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2825,(R Z7031 u44 44),Z2825,Z2825⟩,Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4595 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z983,(R Z5522 u106 106),Z983,Z983⟩,⟨(R u7 Z1981 7),Z6314,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7596 u28 28),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z386,(R Z5007 u38 38),Z386,Z386⟩,⟨(R Z1229 u84 84),(R (R Z5683 u53 53) u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2334,Z6502,Z2334,Z2334⟩,Z3422⟩,⟨⟨Z629,(R Z5136 u84 84),Z629,Z629⟩,⟨Z1553,Z5822,Z1553,Z1553⟩,⟨(R u121 Z2535 121),(R Z6796 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3666⟩,⟨⟨(R Z779 u12 12),(R (R (R (R Z5273 u22 22) u53 53) u106 106) u117 117),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1759 u106 106),Z6060,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u56 (R u54 Z2881 54) 56),Z7179,(R u56 (R u54 Z2881 54) 56),(R u56 (R u54 Z2881 54) 56)⟩,(R Z4087 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4107 u53 53) u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z787,(R (R (R (R Z5281 u22 22) u53 53) u107 107) u117 117),Z787,Z787⟩,⟨(R Z1764 u106 106),Z6080,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u56 (R u54 Z2890 54) 56),(R Z7244 u44 44),(R u56 (R u54 Z2890 54) 56),(R u56 (R u54 Z2890 54) 56)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4627 u50 50),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z995 u28 28),(R (R Z5532 u38 38) u106 106),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u7 Z1997 7),(R Z6334 u44 44),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3199 126),(R Z7646 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z5016 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1235,(R Z5693 u50 50),Z1235,Z1235⟩,⟨Z2345,(R Z6520 u44 44),Z2345,Z2345⟩,Z3441⟩,⟨⟨Z644,(R (R (R (R Z5144 u38 38) u53 53) u84 84) u117 117),Z644,Z644⟩,⟨(R Z1574 u27 27),Z5837,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2589,(R Z6814 u44 44),Z2589,Z2589⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4240 u22 22) u53 53) u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z811,(R Z5340 u90 90),Z811,Z811⟩,⟨(R u99 Z1845 99),(R Z6132 u28 28),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u121 Z2954 121),(R Z7297 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z295,Z4731,Z295,Z295⟩,⟨Z1104,Z5571,Z1104,Z1104⟩,⟨(R Z2052 u38 38),Z6380,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z3254,(R Z7742 u28 28),Z3254,Z3254⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z5038 u53 53) u117 117),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u91 Z1372 91),(R Z5730 u38 38),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2415,(R Z6568 u28 28),Z2415,Z2415⟩,Z3498⟩,⟨⟨Z680,(R Z5171 u84 84),Z680,Z680⟩,⟨(R u91 Z1598 91),Z5956,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u99 Z2647 99),(R Z6879 u44 44),(R u99 Z2647 99),(R u99 Z2647 99)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4391,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z866,(R (R (R (R Z5378 u53 53) u90 90) u106 106) u117 117),Z866,Z866⟩,⟨Z1864,Z6198,Z1864,Z1864⟩,⟨(R u57 Z3021 57),(R Z7448 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4928 u22 22) u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1137 7),(R (R (R Z5621 u53 53) u107 107) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2091 57),Z6432,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3321,(R Z7768 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u76 Z582 76),(R (R (R Z5067 u22 22) u50 50) u84 84),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u91 Z1427 91),(R Z5763 u106 106),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2452 u107 107),Z6666,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3568⟩,⟨⟨Z704,(R (R Z5203 u22 22) u90 90),Z704,Z704⟩,⟨Z1654,(R Z5992 u28 28),Z1654,Z1654⟩,⟨(R u56 Z2685 56),Z6899,(R u56 Z2685 56),(R u56 Z2685 56)⟩,Z3829⟩⟩,⟨⟨⟨Z160,(R Z4523 u38 38),Z160,Z160⟩,⟨(R u91 Z954 91),(R (R Z5407 u50 50) u90 90),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1957,Z6276,Z1957,Z1957⟩,⟨Z3103,Z7566,Z3103,Z3103⟩⟩,⟨⟨(R u7 Z344 7),Z4983,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1174 71),(R Z5662 u38 38),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2289 u106 106) u107 107),(R Z6478 u44 44),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,Z3373⟩,⟨⟨Z599,(R Z5114 u84 84),Z599,Z599⟩,⟨Z1496,(R (R (R Z5798 u53 53) u107 107) u117 117),Z1496,Z1496⟩,⟨Z2498,Z6712,Z2498,Z2498⟩,Z3616⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5243 u22 22) u53 53) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1704 65),Z6032,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2842,(R Z7097 u28 28),Z2842,Z2842⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4136 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z794,(R Z5290 u22 22),Z794,Z794⟩,⟨(R u99 Z1803 99),Z6090,(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨(R (R u56 Z2903 56) u64 64),(R Z7254 u28 28),(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨(R Z268 u22 22),Z4643,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R (R Z1046 u22 22) u53 53),(R (R Z5542 u106 106) u107 107),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R u71 Z2013 71),Z6344,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3205 126),(R (R Z7693 u28 28) u44 44),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z5022 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5703 u53 53) u117 117),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u126 Z2382 126),Z6530,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3449⟩,⟨⟨Z650,(R (R (R Z5151 u50 50) u84 84) u106 106),Z650,Z650⟩,⟨(R u91 Z1580 91),(R (R Z5843 u53 53) u117 117),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2607 u118 118),(R Z6835 u44 44),(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3708⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z4279 u90 90) u107 107),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u1 Z823 1),(R (R Z5352 u38 38) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u99 Z1849 99),Z6162,(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨(R u121 Z2958 121),(R Z7339 u44 44),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4911 u84 84) u106 106),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1113,(R (R Z5583 u53 53) u117 117),Z1113,Z1113⟩,⟨Z2067,Z6392,Z2067,Z2067⟩,⟨Z3260,(R Z7746 u28 28),Z3260,Z3260⟩⟩,⟨⟨(R Z519 u27 27),(R Z5046 u50 50),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u91 Z1377 91),(R (R (R (R Z5739 u38 38) u50 50) u53 53) u117 117),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2425,(R Z6586 u44 44),Z2425,Z2425⟩,Z3505⟩,⟨⟨Z686,(R (R Z5178 u50 50) u84 84),Z686,Z686⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5968,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u99 Z2655 99),Z6886,(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4407 u53 53) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z909,(R (R (R Z5384 u50 50) u90 90) u107 107),Z909,Z909⟩,⟨(R (R Z1894 u38 38) u53 53),(R Z6220 u44 44),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u121 Z3045 121),(R Z7484 u44 44),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4933 u22 22) u53 53) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1145 7),Z5631,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6442,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3326,(R Z7813 u44 44),Z3326,Z3326⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z5076 u84 84) u90 90),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1461,(R (R (R (R Z5775 u50 50) u53 53) u106 106) u117 117),Z1461,Z1461⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6680,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3591⟩,⟨⟨(R u7 Z713 7),(R Z5223 u22 22),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1658,Z6008,Z1658,Z1658⟩,⟨Z2700,(R Z6922 u28 28),Z2700,Z2700⟩,Z3835⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4555 u106 106) u107 107),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z971,Z5509,Z971,Z971⟩,⟨Z1968,Z6294,Z1968,Z1968⟩,⟨Z3116,(R Z7588 u28 28),Z3116,Z3116⟩⟩,⟨⟨(R u71 Z364 71),(R Z4992 u106 106),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1187,(R Z5670 u106 106),Z1187,Z1187⟩,⟨(R (R Z2318 u46 46) u61 61),Z6486,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3382⟩,⟨⟨Z618,(R Z5122 u84 84),Z618,Z618⟩,⟨(R u126 Z1530 126),(R Z5810 u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2503,(R Z6754 u28 28),Z2503,Z2503⟩,Z3633⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5254 u22 22) u53 53) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1739,Z6044,Z1739,Z1739⟩,⟨(R (R Z2872 u117 117) u120 120),(R Z7132 u28 28),(R (R Z2872 u117 117) u120 120),(R (R Z2872 u117 117) u120 120)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4199 u22 22),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z798,(R (R Z5301 u22 22) u50 50),Z798,Z798⟩,⟨(R (R u99 (R Z1816 u67 67) 99) u107 107),Z6108,(R (R u99 (R Z1816 u67 67) 99) u107 107),(R (R u99 (R Z1816 u67 67) 99) u107 107)⟩,⟨(R u57 Z2946 57),Z7270,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z287,Z4665,Z287,Z287⟩,⟨Z1054,(R Z5550 u106 106),Z1054,Z1054⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6356,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨Z3211,(R Z7723 u44 44),Z3211,Z3211⟩⟩,⟨⟨Z436,Z5029,Z436,Z436⟩,⟨Z1296,(R (R (R (R Z5713 u38 38) u53 53) u106 106) u117 117),Z1296,Z1296⟩,⟨(R u126 Z2394 126),(R Z6548 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3456⟩,⟨⟨Z654,(R (R Z5156 u84 84) u106 106),Z654,Z654⟩,⟨(R u91 Z1586 91),Z5852,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2612 u118 118),(R Z6843 u28 28),(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4299 u53 53) u90 90) u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z847 65),(R Z5361 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u99 Z1853 99),Z6172,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u121 Z2962 121),(R Z7357 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4915 u50 50) u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1124 u118 118),(R (R Z5594 u53 53) u117 117),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z2077 u120 120),Z6404,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 Z3294 126),(R Z7760 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z5053 u53 53) u117 117),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u91 Z1387 91),(R (R (R Z5749 u38 38) u53 53) u117 117),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2435,Z6596,Z2435,Z2435⟩,Z3521⟩,⟨⟨Z693,(R (R (R Z5183 u53 53) u84 84) u117 117),Z693,Z693⟩,⟨Z1638,Z5976,Z1638,Z1638⟩,⟨(R u99 Z2659 99),Z6890,(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4423,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5391 u50 50) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1899,Z6236,Z1899,Z1899⟩,⟨(R u121 (R u91 Z3057 91) 121),Z7500,(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4944 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1158 71),Z5645,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6450,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3341,(R Z7844 u44 44),Z3341,Z3341⟩⟩,⟨⟨(R u76 Z590 76),(R (R (R (R Z5084 u53 53) u84 84) u90 90) u117 117),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5782 u106 106),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2481,(R Z6690 u44 44),Z2481,Z2481⟩,Z3606⟩,⟨⟨(R u7 Z720 7),(R Z5235 u22 22),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z6016 u44 44),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R Z2716 u84 84),Z6987,(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3860⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4583 u106 106),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z977,(R (R Z5517 u53 53) u117 117),Z977,Z977⟩,⟨(R Z1975 u118 118),Z6308,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3120,(R (R Z7593 u28 28) u44 44),Z3120,Z3120⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4998 u53 53) u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1203 u22 22),(R Z5679 u107 107),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2325,(R Z6496 u28 28),Z2325,Z2325⟩,Z3388⟩,⟨⟨Z625,(R (R Z5132 u50 50) u84 84),Z625,Z625⟩,⟨(R u126 Z1542 126),Z5818,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2507,Z6788,Z2507,Z2507⟩,Z3661⟩,⟨⟨Z768,(R (R (R (R Z5264 u22 22) u38 38) u53 53) u117 117),Z768,Z768⟩,⟨Z1751,Z6052,Z1751,Z1751⟩,⟨(R Z2876 u120 120),(R Z7167 u44 44),(R Z2876 u120 120),(R Z2876 u120 120)⟩,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4229 u22 22) u50 50),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u76 Z802 76),(R (R (R Z5309 u22 22) u53 53) u117 117),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1831,Z6122,Z1831,Z1831⟩,⟨(R u121 Z2950 121),(R Z7288 u44 44),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z291,(R (R Z4695 u53 53) u117 117),Z291,Z291⟩,⟨(R Z1073 u117 117),(R (R Z5562 u53 53) u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2035,(R Z6364 u28 28),Z2035,Z2035⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7733 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z460,Z5034,Z460,Z460⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z5719 u38 38) u50 50) u107 107),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2407,(R (R Z6556 u28 28) u44 44),Z2407,Z2407⟩,Z3471⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R (R Z5161 u53 53) u84 84) u107 107) u117 117),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u91 Z1592 91),(R (R (R Z5859 u50 50) u53 53) u117 117),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u99 Z2642 99),(R Z6847 u28 28),(R u99 Z2642 99),(R u99 Z2642 99)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4371,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z854 65),(R (R Z5368 u38 38) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1860,Z6184,Z1860,Z1860⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7392 u44 44),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4924 u22 22),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1128 u118 118),(R (R (R Z5604 u38 38) u53 53) u117 117),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z2082 u120 120),(R Z6412 u28 28),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R Z3315 u120 120),(R (R Z7764 u28 28) u44 44),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u76 Z578 76),(R (R (R Z5063 u22 22) u84 84) u106 106),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u91 Z1391 91),(R (R (R (R Z5757 u53 53) u106 106) u107 107) u117 117),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2448 u107 107),Z6628,(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3547⟩,⟨⟨Z700,(R (R Z5196 u22 22) u90 90),Z700,Z700⟩,⟨Z1649,Z5984,Z1649,Z1649⟩,⟨(R u56 Z2672 56),Z6895,(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4455 u53 53) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z940,(R (R (R Z5399 u53 53) u90 90) u117 117),Z940,Z940⟩,⟨(R Z1921 u117 117),Z6252,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7523 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4968 u38 38),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1167 71),(R Z5655 u38 38),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2213 u35 35) u44 44),Z6464,(R (R Z2213 u35 35) u44 44),(R (R Z2213 u35 35) u44 44)⟩,Z3355⟩,⟨⟨(R u76 Z594 76),(R Z5107 u84 84),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1484,(R (R Z5790 u50 50) u107 107),Z1484,Z1484⟩,⟨Z2487,(R Z6700 u44 44),Z2487,Z2487⟩,Z3611⟩,⟨⟨(R u71 Z733 71),(R Z5239 u22 22),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z6024,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u56 Z2830 56),(R Z7032 u44 44),(R u56 Z2830 56),(R u56 Z2830 56)⟩,Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4607 u53 53) u107 107) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z986,Z5524,Z986,Z986⟩,⟨(R u7 Z1986 7),Z6316,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7608 u44 44),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z387,(R (R (R Z5008 u38 38) u53 53) u117 117),Z387,Z387⟩,⟨(R (R Z1230 u84 84) u120 120),Z5686,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2336,Z6512,Z2336,Z2336⟩,Z3424⟩,⟨⟨Z631,(R (R Z5140 u38 38) u84 84),Z631,Z631⟩,⟨Z1555,(R (R (R Z5824 u50 50) u53 53) u117 117),Z1555,Z1555⟩,⟨(R u121 Z2541 121),Z6804,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3668⟩,⟨⟨(R Z780 u12 12),(R (R Z5275 u22 22) u106 106),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1760 u106 106),(R Z6062 u28 28),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u56 (R u54 Z2882 54) 56),Z7185,(R u56 (R u54 Z2882 54) 56),(R u56 (R u54 Z2882 54) 56)⟩,(R Z4088 u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33586 ok33586)
