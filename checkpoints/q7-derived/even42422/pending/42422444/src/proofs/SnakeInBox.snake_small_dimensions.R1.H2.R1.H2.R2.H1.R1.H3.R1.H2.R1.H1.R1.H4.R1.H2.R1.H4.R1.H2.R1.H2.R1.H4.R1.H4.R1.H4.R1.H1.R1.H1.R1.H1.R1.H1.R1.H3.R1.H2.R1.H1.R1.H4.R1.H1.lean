import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s32770 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 327691) (lf 90117) (lf 90117)) (node (lf 11476983971) (lf 14227767336) (lf 11476983971) (lf 11476983971)) (node (lf 12175328513094792527882) (lf 8486511185782886891584) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2007253) (lf 134703329247300) (lf 2007253) (lf 2007253))) (node (node (lf 109960357789828) (lf 1026930672914726923) (lf 109960357789828) (lf 109960357789828)) (node (lf 1351139264859291660) (lf 900814489246040108) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 52232641470487) (lf 128657491050586) (lf 52232641470487) (lf 52232641470487)) (node (lf 3260681) (lf 5903624713299868942348) (lf 3260681) (lf 3260681))) (node (node (lf 46732801122309) (lf 1035953267949748324) (lf 46732801122309) (lf 46732801122309)) (node (lf 9076653869361651925158) (lf 1026930672914726964) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 140202699612319) (lf 1144050653250650198) (lf 140202699612319) (lf 140202699612319)) (node (lf 3359031) (lf 7010501420816051503126) (lf 3359031) (lf 3359031))) (node (node (lf 88521223397517) (lf 981870486714236956) (lf 88521223397517) (lf 88521223397517)) (node (lf 5570601027) (lf 8265096208204882935862) (lf 5570601027) (lf 5570601027)) (node (lf 66527500755045) (lf 1103466581033435156) (lf 66527500755045) (lf 66527500755045)) (node (lf 3539307) (lf 8191246172719034187814) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1597573) (lf 139646432772107) (lf 1597573) (lf 1597573)) (node (lf 125905692565667) (lf 119852807929896) (lf 125905692565667) (lf 125905692565667)) (node (lf 1695947) (lf 954873077937373256) (lf 1695947) (lf 1695947)) (node (lf 17114783927) (lf 5460866824533992112136) (lf 17114783927) (lf 17114783927))) (node (node (lf 95118293049477) (lf 15033491552) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449468967) (lf 8412670155297269645356) (lf 7449468967) (lf 7449468967)) (node (lf 1549304248956272712) (lf 139653681234026) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 3277077) (lf 7231817308207136849932) (lf 3277077) (lf 3277077))) (node (node (lf 10671546515) (lf 1144000075715117084) (lf 10671546515) (lf 10671546515)) (node (lf 104466222563498) (lf 1117009263874179124) (lf 104466222563498) (lf 104466222563498)) (node (lf 1859683) (lf 8634103170363527299168) (lf 1859683) (lf 1859683)) (node (lf 3227973) (lf 828750302701420570) (lf 3227973) (lf 3227973))) (node (node (lf 8117414157133615939724) (lf 9372062967922403770396) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 11953868501719538221060) (lf 8634058111277509328950) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 61030076604459) (lf 1103473178237517846) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539321) (lf 882809987549134910) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1409392645) (lf 9328836660) (lf 1409392645) (lf 1409392645)) (node (lf 100617059360931) (lf 1117018059967332392) (lf 100617059360931) (lf 100617059360931)) (node (lf 6107619411) (lf 8634058121173113978952) (lf 6107619411) (lf 6107619411)) (node (lf 1711434936395595868) (lf 5903651732698609958920) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1302667) (lf 981901276328181844) (lf 1302667) (lf 1302667)) (node (lf 3557187603) (lf 8412724198492798189612) (lf 3557187603) (lf 3557187603)) (node (lf 122610245001371) (lf 8486511196778003169364) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522845) (lf 7453250294686092181516) (lf 3522845) (lf 3522845))) (node (node (lf 87970997764232) (lf 1144000075715215388) (lf 87970997764232) (lf 87970997764232)) (node (lf 12953575607) (lf 1035953265466703924) (lf 12953575607) (lf 12953575607)) (node (lf 1876069) (lf 1103458883646619656) (lf 1876069) (lf 1876069)) (node (lf 3539285) (lf 7305658340891777351716) (lf 3539285) (lf 3539285))) (node (node (lf 12819112095) (lf 426024) (lf 12819112095) (lf 12819112095)) (node (lf 1630279) (lf 7822320312737077985344) (lf 1630279) (lf 1630279)) (node (lf 69826438291535) (lf 1103472079396962336) (lf 69826438291535) (lf 69826438291535)) (lf 3539327))) (node (node (node (lf 1105927) (lf 1008906378532012043) (lf 1105927) (lf 1105927)) (node (lf 90068884478223274941366282) (lf 1116987273641361452) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6241820693) (lf 123159530176596) (lf 6241820693) (lf 6241820693)) (node (lf 140204243140798) (lf 855785093397463048) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 5570207763) (lf 139646433148939) (lf 5570207763) (lf 5570207763)) (node (lf 11437512784544503578646) (lf 1008906378532012084) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101305045) (lf 1117012562409111638) (lf 15101305045) (lf 15101305045)) (node (lf 3162411) (lf 6125039689778361270292) (lf 3162411) (lf 3162411))) (node (node (lf 14698143899) (lf 8486403079600620503068) (lf 14698143899) (lf 14698143899)) (node (lf 9371810785588483047582) (lf 900819986804178998) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 61029942616135) (lf 1103463281961631756) (lf 61029942616135) (lf 61029942616135)) (node (lf 3375461) (lf 999889284209819684) (lf 3375461) (lf 3375461))) (node (node (lf 10805829789) (lf 1053942375476805672) (lf 10805829789) (lf 10805829789)) (node (lf 57729259987013) (lf 8412670166292385923136) (lf 57729259987013) (lf 57729259987013)) (node (lf 2007267) (lf 1103490771363348516) (lf 2007267) (lf 2007267)) (lf 1026906486276390940)))) (node (node (node (node (lf 155655) (lf 116557561364520) (lf 155655) (lf 155655)) (node (lf 15235113123) (lf 15301640232) (lf 15235113123) (lf 15235113123)) (node (lf 129207314768067) (lf 9371972915721065496640) (lf 129207314768067) (lf 129207314768067)) (node (lf 8121147479) (lf 16443179112) (lf 8121147479) (lf 8121147479))) (node (node (lf 352267) (lf 1053952273028038728) (lf 352267) (lf 352267)) (node (lf 11611234445) (lf 116559775957036) (lf 11611234445) (lf 11611234445)) (node (lf 6510272597) (lf 126458870415456) (lf 6510272597) (lf 6510272597)) (node (lf 3195149) (lf 828743704692031500) (lf 3195149) (lf 3195149))) (node (node (lf 14295408787) (lf 1117019160754192486) (lf 14295408787) (lf 14295408787)) (node (lf 9076653868811560468630) (lf 704564) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9371954918371161129118) (lf 9150593986731289870426) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3244351) (lf 8191102048734865047574) (lf 3244351) (lf 3244351))) (node (node (lf 121506572230805) (lf 1116978477548617756) (lf 121506572230805) (lf 121506572230805)) (node (lf 14161584323) (lf 9150539923744552026166) (lf 14161584323) (lf 14161584323)) (node (lf 66527500754985) (lf 1103473178103300116) (lf 66527500754985) (lf 66527500754985)) (node (lf 3309935) (lf 999890383721447462) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1597575) (lf 11543863340) (lf 1597575) (lf 1597575)) (node (lf 1026915284114751620) (lf 136347495612456) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14966972619) (lf 8634031099575349706824) (lf 14966972619) (lf 14966972619)) (node (lf 1693419988264583272) (lf 7305541231908302716936) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 94568470126730) (lf 15301959780) (lf 94568470126730) (lf 94568470126730)) (node (lf 1564847) (lf 9371900847131911159852) (lf 1564847) (lf 1564847)) (node (lf 52232909840411) (lf 1026937269984608340) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277079) (lf 6051252709085342334988) (lf 3277079) (lf 3277079))) (node (node (lf 819742003734659206) (lf 8043555121041219354652) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 104465551409306) (lf 125351037157428) (lf 104465551409306) (lf 104465551409306)) (node (lf 6913024067) (lf 9371981940512506298464) (lf 6913024067) (lf 6913024067)) (node (lf 3211591) (lf 720660609754202138) (lf 3211591) (lf 3211591))) (node (node (lf 2214846491) (lf 11543085096) (lf 2214846491) (lf 2214846491)) (node (lf 125907571876035) (lf 8486511180285328752694) (lf 125907571876035) (lf 125907571876035)) (node (lf 129207851638955) (lf 1103489670912180246) (lf 129207851638955) (lf 129207851638955)) (node (lf 3391869) (lf 104460987465790) (lf 3391869) (lf 3391869)))) (node (node (node (lf 4630814725) (lf 125353654517812) (lf 4630814725) (lf 4630814725)) (node (lf 1035923583015338118) (lf 1144042956669141032) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698586323) (lf 8486511190180933402696) (lf 14698586323) (lf 14698586323)) (node (lf 16376365244) (lf 7305631303900850290696) (lf 16376365244) (lf 16376365244))) (node (node (lf 1433735) (lf 1053958870366240852) (lf 1433735) (lf 1433735)) (node (lf 12282388627) (lf 9371954890327439704108) (lf 12282388627) (lf 12282388627)) (node (lf 990912328639266970) (lf 8486529211176512684116) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3277089) (lf 8191264172823892541452) (lf 3277089) (lf 3277089))) (node (node (lf 101165808386184) (lf 819740899860201500) (lf 101165808386184) (lf 101165808386184)) (node (lf 106115691372719) (lf 1144040757645852724) (lf 106115691372719) (lf 106115691372719)) (node (lf 107598678076773038304280644) (lf 1103469878763061256) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227993) (lf 828755800930730020) (lf 3227993) (lf 3227993))) (node (node (lf 14966579355) (lf 125351036878888) (lf 14966579355) (lf 14966579355)) (node (lf 98531217821732469624815622) (lf 116561118134336) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1007735) (lf 1103486373048336416) (lf 1007735) (lf 1007735)) (lf 85771235426332))) (node (node (node (lf 581639) (lf 12886007872) (lf 581639) (lf 581639)) (node (lf 129204361732267) (lf 7822239236948668891180) (lf 129204361732267) (lf 129204361732267)) (node (lf 117112149942421) (lf 136353669906516) (lf 117112149942421) (lf 117112149942421)) (node (lf 3227907) (lf 8191210127429340741640) (lf 3227907) (lf 3227907))) (node (node (lf 10134659219) (lf 1053962168901124186) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957911) (lf 900825483422728244) (lf 101717107957911) (lf 101717107957911)) (node (lf 1826911) (lf 1053965465221333078) (lf 1826911) (lf 1826911)) (node (lf 3375405) (lf 7305631310497920057364) (lf 3375405) (lf 3375405))) (node (node (lf 18143888236565) (lf 119857237147676) (lf 18143888236565) (lf 18143888236565)) (node (lf 21475368992) (lf 9150485880549023481910) (lf 21475368992) (lf 21475368992)) (node (lf 61029808136231) (lf 1103472078054785036) (lf 61029808136231) (lf 61029808136231)) (node (lf 3506533) (lf 882806693175001126) (lf 3506533) (lf 3506533))) (node (node (lf 15100813469) (lf 1008911876090232872) (lf 15100813469) (lf 15100813469)) (node (lf 57729259986953) (lf 981890277923536960) (lf 57729259986953) (lf 57729259986953)) (node (lf 2023635) (lf 134701181157412) (lf 2023635) (lf 2023635)) (lf 1116978478823964700)))) (node (node (node (node (lf 286739) (lf 123151745089547) (lf 286739) (lf 286739)) (node (lf 55528894275619) (lf 17046683688) (lf 55528894275619) (lf 55528894275619)) (node (lf 8634058124478159274122) (lf 13422477384) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8523800631) (lf 134703328591940) (lf 8523800631) (lf 8523800631))) (node (node (lf 1400971) (lf 1144024264971190283) (lf 1400971) (lf 1400971)) (node (lf 11611185293) (lf 125355869110316) (lf 11611185293) (lf 11611185293)) (node (lf 8120967255) (lf 126459138850916) (lf 8120967255) (lf 8120967255)) (node (lf 3162383) (lf 7453151215494289850380) (lf 3162383) (lf 3162383))) (node (node (lf 117108525670533) (lf 900805692213231644) (lf 117108525670533) (lf 117108525670533)) (node (lf 16711688377) (lf 15435874356) (lf 16711688377) (lf 16711688377)) (node (lf 6510338141) (lf 9150612001129799385178) (lf 6510338141) (lf 6510338141)) (node (lf 3408193) (lf 8191246163922941165590) (lf 3408193) (lf 3408193))) (node (node (lf 121506840682645) (lf 9150593952646429409308) (lf 121506840682645) (lf 121506840682645)) (node (lf 15235342531) (lf 1026920777310191670) (lf 15235342531) (lf 15235342531)) (node (lf 57731139051561) (lf 1103489670777962516) (lf 57731139051561) (lf 57731139051561)) (node (lf 3424627) (lf 891806191687614506) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1335443) (lf 1035922481624170540) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 1035947767908483112) (lf 1368103) (lf 1368103)) (node (lf 1843407) (lf 1008916274136924232) (lf 1843407) (lf 1843407)) (node (lf 16712106168) (lf 5903624711100845686792) (lf 16712106168) (lf 16712106168))) (node (node (lf 385041) (lf 15704612970) (lf 385041) (lf 385041)) (node (lf 12953444525) (lf 1053936877918928940) (lf 12953444525) (lf 12953444525)) (node (lf 104576584825608357357895706) (lf 1144030862041071700) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3195163) (lf 7231844329804901122060) (lf 3195163) (lf 3195163))) (node (node (lf 10805764233) (lf 864776894657495068) (lf 10805764233) (lf 10805764233)) (node (lf 12953559213) (lf 139646433148980) (lf 12953559213) (lf 12953559213)) (node (lf 15369789635) (lf 9150621013826612281444) (lf 15369789635) (lf 15369789635)) (node (lf 3342663) (lf 6125057710773940551712) (lf 3342663) (lf 3342663))) (node (node (lf 2080595991) (lf 1008900880973791272) (lf 2080595991) (lf 2080595991)) (node (lf 125907571875973) (lf 8634103147273783115830) (lf 125907571875973) (lf 125907571875973)) (node (lf 129207784521898) (lf 1103469879971020826) (lf 129207784521898) (lf 129207784521898)) (node (lf 3506557) (lf 909835983762571334) (lf 3506557) (lf 3506557)))) (node (node (node (lf 13221568645) (lf 139646432870411) (lf 13221568645) (lf 13221568645)) (node (lf 57727112241189) (lf 900814488306352172) (lf 57727112241189) (lf 57727112241189)) (node (lf 14698569875) (lf 8486529204579442917448) (lf 14698569875) (lf 14698569875)) (node (lf 14093884496544902529118) (lf 738665112659066888) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1695919) (lf 119856096297046) (lf 1695919) (lf 1695919)) (node (lf 1387172460461703188) (lf 9371981911925203976236) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6241869909) (lf 9371981933915436531796) (lf 6241869909) (lf 6241869909)) (node (lf 3211559) (lf 6125012668180596998164) (lf 3211559) (lf 3211559))) (node (node (lf 10404368998033136959498) (lf 105563585773596) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 140200686117023) (lf 7379562420672666271798) (lf 140200686117023) (lf 140200686117023)) (node (lf 107598678076773038304034852) (lf 134702523547656) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3440987) (lf 999900283352629284) (lf 3440987) (lf 3440987))) (node (node (lf 8191210140627843104918) (lf 900819985864507432) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 127007486189767) (lf 125357211287616) (lf 127007486189767) (lf 127007486189767)) (node (lf 1007715) (lf 1103503965234642976) (lf 1007715) (lf 1007715)) (lf 954848892238331932))) (node (node (node (lf 1630343) (lf 1116998269764829248) (lf 1630343) (lf 1630343)) (node (lf 11745452195) (lf 9150404810258172526636) (lf 11745452195) (lf 11745452195)) (node (lf 1098995421161226388) (lf 15301640278) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3318163) (lf 8191246156226359771144) (lf 3318163) (lf 3318163))) (node (node (lf 10403111059) (lf 1026943869671735392) (lf 10403111059) (lf 10403111059)) (node (lf 101717107859607) (lf 1026926274868150324) (lf 101717107859607) (lf 101717107859607)) (node (lf 69825364451415) (lf 1053967664244621398) (lf 69825364451415) (lf 69825364451415)) (node (lf 3506477) (lf 738671709728833556) (lf 3506477) (lf 3506477))) (node (node (lf 51129505521685) (lf 128653330300956) (lf 51129505521685) (lf 51129505521685)) (node (lf 12953575585) (lf 123157516910646) (lf 12953575585) (lf 12953575585)) (node (lf 127008828350631) (lf 1103486371706159116) (lf 127008828350631) (lf 127008828350631)) (node (lf 3424615) (lf 101166210678822) (lf 3424615) (lf 3424615))) (node (node (lf 1335331) (lf 13422362664) (lf 1335331) (lf 1335331)) (node (lf 7047028745) (lf 1116998268757917760) (lf 7047028745) (lf 7047028745)) (node (lf 1728691) (lf 1103490771497566246) (lf 1728691) (lf 1728691)) (lf 9060122664)))) (node (node (node (node (lf 1106053) (lf 126452897726504) (lf 1106053) (lf 1106053)) (node (lf 29140078338053) (lf 1035944469373550632) (lf 29140078338053) (lf 29140078338053)) (node (lf 7449731147) (lf 126457259802696) (lf 7449731147) (lf 7449731147)) (node (lf 17114800375) (lf 134703462858822) (lf 17114800375) (lf 17114800375))) (node (node (lf 24740957921293) (lf 704523) (lf 24740957921293) (lf 24740957921293)) (node (lf 3154468903) (lf 139649520484396) (lf 3154468903) (lf 3154468903)) (node (lf 8120868937) (lf 128658296356966) (lf 8120868937) (lf 8120868937)) (node (lf 3326223) (lf 6051225687487578062860) (lf 3326223) (lf 3326223))) (node (node (lf 10256777031044682629126) (lf 981870486713860124) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12685041819) (lf 116554004594740) (lf 12685041819) (lf 12685041819)) (node (lf 15101321437) (lf 9150639022727563657306) (lf 15101321437) (lf 15101321437)) (node (lf 3522881) (lf 82470754910230) (lf 3522881) (lf 3522881))) (node (node (lf 121506572181645) (lf 9371972895929856196636) (lf 121506572181645) (lf 121506572181645)) (node (lf 1613893) (lf 1144014369366655030) (lf 1613893) (lf 1613893)) (node (lf 13282196222757233557544) (lf 134700107366420) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3408249) (lf 108864000032838) (lf 3408249) (lf 3408249)))) (node (node (node (lf 872488965) (lf 425995) (lf 872488965) (lf 872488965)) (node (lf 88858040197222780681601030) (lf 1053965465221333032) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5839167571) (lf 1117002666804428872) (lf 5839167571) (lf 5839167571)) (node (lf 1007725) (lf 666607518621007880) (lf 1007725) (lf 1007725))) (node (node (lf 647179) (lf 16644137080) (lf 647179) (lf 647179)) (node (lf 12886327468) (lf 8412697176895033917484) (lf 12886327468) (lf 12886327468)) (node (lf 122610379350171) (lf 8634058127770183745620) (lf 122610379350171) (lf 122610379350171)) (node (lf 3391773) (lf 738667311682322444) (lf 3391773) (lf 3391773))) (node (node (lf 12416458901) (lf 981870486713958428) (lf 12416458901) (lf 12416458901)) (node (lf 69823350956087) (lf 1026943867054456884) (lf 69823350956087) (lf 69823350956087)) (node (lf 15504007331) (lf 9371999958209550696550) (lf 15504007331) (lf 15504007331)) (node (lf 3277139) (lf 8191246169420499304480) (lf 3277139) (lf 3277139))) (node (node (lf 6375596055) (lf 1144008871808172072) (lf 6375596055) (lf 6375596055)) (node (lf 1026930679425286276) (lf 9150639002936354357302) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315693613) (lf 134702523695130) (lf 7315693613) (lf 7315693613)) (node (lf 3408255) (lf 111058057232458) (lf 3408255) (lf 3408255)))) (node (node (node (lf 11074183301) (lf 954863182198259723) (lf 11074183301) (lf 11074183301)) (node (lf 10920940888539839889416) (lf 981879282806980652) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 51132995625029) (lf 9150639012831959007304) (lf 51132995625029) (lf 51132995625029)) (node (lf 17114775774) (lf 8191102041038283653128) (lf 17114775774) (lf 17114775774))) (node (node (lf 2214731785) (lf 126452897726550) (lf 2214731785) (lf 2214731785)) (node (lf 30239992635415) (lf 12214255668) (lf 30239992635415) (lf 30239992635415)) (node (lf 6241820701) (lf 1008926169741606998) (lf 6241820701) (lf 6241820701)) (node (lf 3326247) (lf 7305604288900155785236) (lf 3326247) (lf 3326247))) (node (node (lf 120407060603027) (lf 109961632350236) (lf 120407060603027) (lf 120407060603027)) (node (lf 17114325167) (lf 8265006136212335362102) (lf 17114325167) (lf 17114325167)) (node (lf 1099004218327990436) (lf 1103492968507588616) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3318163) (lf 8191210142822503530532) (lf 3318163) (lf 3318163))) (node (node (lf 53330676293661) (lf 981884780365135912) (lf 53330676293661) (lf 53330676293661)) (node (lf 1035941177416278150) (lf 139650862661696) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 811059) (lf 1103475378200330276) (lf 811059) (lf 811059)) (lf 981870486713761803))) (node (node (node (lf 79791760605864921497911300) (lf 109960223178824) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1417261) (lf 8412580083304722071596) (lf 1417261) (lf 1417261)) (node (lf 5839151127) (lf 17046683734) (lf 5839151127) (lf 5839151127)) (node (lf 3383707) (lf 999873891047030792) (lf 3383707) (lf 3383707))) (node (node (lf 1220629) (lf 1117015861950873696) (lf 1220629) (lf 1220629)) (node (lf 105015642841239) (lf 954873077803057204) (lf 105015642841239) (lf 105015642841239)) (node (lf 123710025195679) (lf 1117019159478976598) (lf 123710025195679) (lf 123710025195679)) (node (lf 3424565) (lf 7305793440084505690132) (lf 3424565) (lf 3424565))) (node (node (lf 10478164982626875817996) (lf 8265096193911231774748) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 869299194305118368) (lf 136351656640566) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 127008761233574) (lf 1103503963892465676) (lf 127008761233574) (lf 127008761233574)) (node (lf 3359083) (lf 855775195645329446) (lf 3359083) (lf 3359083))) (node (node (lf 11208532131) (lf 1026930672914726952) (lf 11208532131) (lf 11208532131)) (node (lf 13490495625) (lf 8634058116775067467840) (lf 13490495625) (lf 13490495625)) (node (lf 958549) (lf 134702523826218) (lf 958549) (lf 958549)) (lf 100059182333963))))) (node (node (node (node (node (lf 155653) (lf 1138728) (lf 155653) (lf 155653)) (node (lf 12013854883) (lf 704552) (lf 12013854883) (lf 12013854883)) (node (lf 99740291233317385788735498) (lf 9371954901322555981888) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023543) (lf 134703463465030) (lf 2023543) (lf 2023543))) (node (node (lf 1138699) (lf 1026930675532202056) (lf 1138699) (lf 1138699)) (node (lf 11068532857727317475340) (lf 8265042159511796252716) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 47834326425623) (lf 136354072559706) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293449) (lf 6051198665889813790732) (lf 3293449) (lf 3293449))) (node (node (lf 10182981046450943836164) (lf 1053967666459263076) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9076653869361651925142) (lf 1035937872303685684) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1144037465621479630) (lf 8412724223781565628506) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3408183) (lf 738672809240461334) (lf 3408183) (lf 3408183))) (node (node (lf 121506840682651) (lf 1008892084881113116) (lf 121506840682651) (lf 121506840682651)) (node (lf 5033746499) (lf 8412670160794827784246) (lf 5033746499) (lf 5033746499)) (node (lf 57731273498697) (lf 1103469879568367636) (lf 57731273498697) (lf 57731273498697)) (node (lf 3162479) (lf 891803992664358950) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1138823) (lf 94561490010123) (lf 1138823) (lf 1138823)) (node (lf 125905692565637) (lf 123151745466408) (lf 125905692565637) (lf 125905692565637)) (node (lf 1695943) (lf 8265096218100487585864) (lf 1695943) (lf 1695943)) (node (lf 16577781943) (lf 5682227753418909384712) (lf 16577781943) (lf 16577781943))) (node (node (lf 774704907278172292) (lf 15033171979) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7449600047) (lf 8486457131592242069548) (lf 7449600047) (lf 7449600047)) (node (lf 1549304248956256328) (lf 139654620758136) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 3162391) (lf 7305604284502109274124) (lf 3162391) (lf 3162391))) (node (node (lf 12282159251) (lf 774704901304713244) (lf 12282159251) (lf 12282159251)) (node (lf 104466222563482) (lf 1144030862041055284) (lf 104466222563482) (lf 104466222563482)) (node (lf 6913040483) (lf 9150612004428334268512) (lf 6913040483) (lf 6913040483)) (node (lf 3260741) (lf 7231844337501482516506) (lf 3260741) (lf 3260741))) (node (node (lf 8117414155484147122316) (lf 94561490010152) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11953940559313576148996) (lf 9150566945342316298294) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 109412288176133265261609034) (lf 1103475377260806166) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3187075) (lf 8191246185913173721150) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630618117) (lf 119852807651339) (lf 4630618117) (lf 4630618117)) (node (lf 127005875298467) (lf 1144039658134208552) (lf 127005875298467) (lf 127005875298467)) (node (lf 5839151171) (lf 9150566955237920948296) (lf 5839151171) (lf 5839151171)) (node (lf 2007261) (lf 7305604282303086018568) (lf 2007261) (lf 2007261))) (node (node (lf 1433739) (lf 1008922873824018516) (lf 1433739) (lf 1433739)) (node (lf 3691405331) (lf 8486511174787770613804) (lf 3691405331) (lf 3691405331)) (node (lf 999920078253867210) (lf 8634085149367948017748) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3178785) (lf 909828289194442764) (lf 3178785) (lf 3178785))) (node (node (lf 101165808402580) (lf 7379517370382741323804) (lf 101165808402580) (lf 101165808402580)) (node (lf 12953575599) (lf 1053967664244621364) (lf 12953575599) (lf 12953575599)) (node (lf 59930430971941) (lf 1103463281693196296) (lf 59930430971941) (lf 59930430971941)) (node (lf 3359063) (lf 8191102056431446442020) (lf 3359063) (lf 3359063))) (node (node (lf 14966595743) (lf 5771788328) (lf 14966595743) (lf 14966595743)) (node (lf 56630687899719) (lf 900825484362317888) (lf 56630687899719) (lf 56630687899719)) (node (lf 69826438291503) (lf 1103473178908606496) (lf 69826438291503) (lf 69826438291503)) (lf 85771235328007))) (node (node (node (lf 73735) (lf 1035927979182309430) (lf 73735) (lf 73735)) (node (lf 10994736874783114616842) (lf 1144008871808237612) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 5704818709) (lf 125358553464916) (lf 5704818709) (lf 5704818709)) (node (lf 3162371) (lf 891813890416492552) (lf 3162371) (lf 3162371))) (node (node (lf 1812127763) (lf 1008926172627337306) (lf 1812127763) (lf 1812127763)) (node (lf 11437512780695877238806) (lf 1026920777309929524) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101304989) (lf 1144034160575987798) (lf 15101304989) (lf 15101304989)) (node (lf 3195179) (lf 6272613642368306118676) (lf 3195179) (lf 3195179))) (node (node (lf 14698111123) (lf 9150485866255372320796) (lf 14698111123) (lf 14698111123)) (node (lf 1581121) (lf 8265042165009354391606) (lf 1581121) (lf 1581121)) (node (lf 61029942616103) (lf 1103464381473275916) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391845) (lf 90167336304676) (lf 3391845) (lf 3391845))) (node (node (lf 12953329823) (lf 1144014369366392872) (lf 12953329823) (lf 12953329823)) (node (lf 40136939708425) (lf 8634031095177303195712) (lf 40136939708425) (lf 40136939708425)) (node (lf 2007251) (lf 1103492970386636836) (lf 2007251) (lf 2007251)) (lf 1035913685531148316)))) (node (node (node (node (lf 155659) (lf 9060401192) (lf 155659) (lf 155659)) (node (lf 8338730055520019054755) (lf 15435874344) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 981897982089117834) (lf 9371981922920320254016) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8121147447) (lf 16443179118) (lf 8121147447) (lf 8121147447))) (node (node (lf 614411) (lf 1053952273296474184) (lf 614411) (lf 614411)) (node (lf 103915460059301) (lf 11543429164) (lf 103915460059301) (lf 103915460059301)) (node (lf 5839167561) (lf 128657893703776) (lf 5839167561) (lf 5839167561)) (node (lf 3244301) (lf 7010429357724455305228) (lf 3244301) (lf 3244301))) (node (node (lf 117108525670547) (lf 1144050653854679160) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953526455) (lf 14630469684) (lf 12953526455) (lf 12953526455)) (node (lf 1144037465621381278) (lf 9371954915616207143002) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3309887) (lf 999900282413105174) (lf 3309887) (lf 3309887))) (node (node (lf 121506572230797) (lf 8412697168098940895260) (lf 121506572230797) (lf 121506572230797)) (node (lf 15235326147) (lf 9371900852629469298742) (lf 15235326147) (lf 15235326147)) (node (lf 57731273269289) (lf 1103475377126588436) (lf 57731273269289) (lf 57731273269289)) (node (lf 3482023) (lf 999890384124100646) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1204363) (lf 1008900880973791243) (lf 1204363) (lf 1204363)) (node (lf 125355399856260) (lf 139646433148968) (lf 125355399856260) (lf 125355399856260)) (node (lf 14966972615) (lf 9150539933640156676168) (lf 14966972615) (lf 14966972615)) (node (lf 16712122612) (lf 630578721601978376) (lf 16712122612) (lf 16712122612))) (node (node (lf 774704907278172292) (lf 15436144742) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11745452199) (lf 981879282807259180) (lf 11745452199) (lf 11745452199)) (node (lf 50033349713947) (lf 1035944469373567060) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293463) (lf 6125039685380314759180) (lf 3293463) (lf 3293463))) (node (node (lf 10805764245) (lf 8412490002516081475612) (lf 10805764245) (lf 10805764245)) (node (lf 1581245) (lf 126450683002932) (lf 1581245) (lf 1581245)) (node (lf 6913024035) (lf 9150639026026098540640) (lf 6913024035) (lf 6913024035)) (node (lf 3227975) (lf 828753601236353050) (lf 3227975) (lf 3227975))) (node (node (lf 2214846487) (lf 954857684640038952) (lf 2214846487) (lf 2214846487)) (node (lf 125908377182403) (lf 8634085132875273601078) (lf 125908377182403) (lf 125908377182403)) (node (lf 15772434634) (lf 1103490770423824406) (lf 15772434634) (lf 15772434634)) (node (lf 3416479) (lf 8191246189211708604484) (lf 3416479) (lf 3416479)))) (node (node (node (lf 9463472261) (lf 126453166161972) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981061849222) (lf 1144050653250650152) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14295916739) (lf 8634085142770878251080) (lf 14295916739) (lf 14295916739)) (node (lf 2089087) (lf 720650714149552136) (lf 2089087) (lf 2089087))) (node (node (lf 1695879) (lf 1117009264881107028) (lf 1695879) (lf 1695879)) (node (lf 1466531) (lf 8486529189186280128556) (lf 1466531) (lf 1466531)) (node (lf 999919527894007962) (lf 8634103163766457532500) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3195173) (lf 909804097925365772) (lf 3195173) (lf 3195173))) (node (node (lf 1269787) (lf 8633895967397272535068) (lf 1269787) (lf 1269787)) (node (lf 106115691372703) (lf 1117021358502264884) (lf 106115691372703) (lf 106115691372703)) (node (lf 107598678076773038304280612) (lf 1103472077786349576) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3277145) (lf 855785095276511268) (lf 3277145) (lf 3277145))) (node (node (lf 12819095703) (lf 126450682724392) (lf 12819095703) (lf 12819095703)) (node (lf 98531217821735768226848774) (lf 12885606464) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 974947) (lf 1103489671583268896) (lf 974947) (lf 974947)) (lf 85765396856843))) (node (node (node (lf 1122439) (lf 12885426187) (lf 1122439) (lf 1122439)) (node (lf 11611234467) (lf 8264961094718503436332) (lf 11611234467) (lf 11611234467)) (node (lf 121510330671253) (lf 139652204838996) (lf 121510330671253) (lf 121510330671253)) (node (lf 3252619) (lf 7305793433487435923464) (lf 3252619) (lf 3252619))) (node (node (lf 10403094675) (lf 1117012563684425818) (lf 10403094675) (lf 10403094675)) (node (lf 105015777091751) (lf 12885426228) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332690034775) (lf 1117015860944044118) (lf 53332690034775) (lf 53332690034775)) (node (lf 3391789) (lf 7453205263087864905748) (lf 3391789) (lf 3391789))) (node (node (lf 18143888236557) (lf 123155772080156) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691421881) (lf 116560447045686) (lf 106115691421881) (lf 106115691421881)) (node (lf 108203214782563847118798918) (lf 1103473177566429196) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3539301) (lf 891813892429758502) (lf 3539301) (lf 3539301))) (node (node (lf 123708011454621) (lf 1026926274868150312) (lf 123708011454621) (lf 123708011454621)) (node (lf 7047028805) (lf 1008911876090413120) (lf 7047028805) (lf 7047028805)) (node (lf 2023603) (lf 1103475378334548006) (lf 2023603) (lf 2023603)) (lf 1144000075715018763)))) (node (node (node (node (lf 548883) (lf 125351036780551) (lf 548883) (lf 548883)) (node (lf 29140078370853) (lf 116554004594728) (lf 29140078370853) (lf 29140078370853)) (node (lf 1695823) (lf 119860189937736) (lf 1695823) (lf 1695823)) (node (lf 7986798679) (lf 134703328641092) (lf 7986798679) (lf 7986798679))) (node (node (lf 1663115) (lf 14227767307) (lf 1663115) (lf 1663115)) (node (lf 12684992653) (lf 126455380754476) (lf 12684992653) (lf 12684992653)) (node (lf 8120885321) (lf 128658162139236) (lf 8120885321) (lf 8120885321)) (node (lf 3211535) (lf 8191020978444014092300) (lf 3211535) (lf 3211535))) (node (node (lf 954848892909928580) (lf 10469310492) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 136352328261814) (lf 15704342580) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510338081) (lf 9371972930014716657754) (lf 6510338081) (lf 6510338081)) (node (lf 3440961) (lf 891795196571336726) (lf 3440961) (lf 3440961))) (node (node (lf 103914654638221) (lf 8486529180390187106332) (lf 103914654638221) (lf 103914654638221)) (node (lf 14161633475) (lf 1035927976699150390) (lf 14161633475) (lf 14161633475)) (node (lf 66527500509225) (lf 1103490770289606676) (lf 66527500509225) (lf 66527500509225)) (node (lf 3539315) (lf 909820590197129258) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1597587) (lf 1116987274916986924) (lf 1597587) (lf 1597587)) (node (lf 56627600613411) (lf 1117012562409111592) (lf 56627600613411) (lf 56627600613411)) (node (lf 1843401) (lf 1026930672914841672) (lf 1843401) (lf 1843401)) (node (lf 1040507) (lf 7231790284410349322248) (lf 1040507) (lf 1040507))) (node (node (lf 647185) (lf 16643981319) (lf 647185) (lf 647185)) (node (lf 1433773) (lf 1116987273641639980) (lf 1433773) (lf 1433773)) (node (lf 104576584816600607743361050) (lf 8265123246295321624660) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3244315) (lf 7305631306099873546252) (lf 3244315) (lf 3244315))) (node (node (lf 12416458903) (lf 900805692213329948) (lf 12416458903) (lf 12416458903)) (node (lf 12953559197) (lf 1026940568519524404) (lf 12953559197) (lf 12953559197)) (node (lf 15369789603) (lf 9371981942711529554020) (lf 15369789603) (lf 15369789603)) (node (lf 3162443) (lf 738678306798600224) (lf 3162443) (lf 3162443))) (node (node (lf 4228112411) (lf 1026915279751708712) (lf 4228112411) (lf 4228112411)) (node (lf 125908377182341) (lf 9371972910223507357750) (lf 125908377182341) (lf 125908377182341)) (node (lf 129207784521898) (lf 1103472078994309146) (lf 129207784521898) (lf 129207784521898)) (node (lf 3539325) (lf 999907975907491910) (lf 3539325) (lf 3539325)))) (node (node (node (lf 10000375941) (lf 900819990092513334) (lf 10000375941) (lf 10000375941)) (node (lf 57727112241161) (lf 11543150636) (lf 57727112241161) (lf 57727112241161)) (node (lf 981901281160872082) (lf 9150611991234194735176) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 14093884496544902529086) (lf 738665113061720072) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 927837191354269830) (lf 123154362794070) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 11363716796102272647188) (lf 9150638997438796218412) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6241869853) (lf 9150639019429028773972) (lf 6241869853) (lf 6241869853)) (node (lf 3227943) (lf 6272586620770541846548) (lf 3227943) (lf 3227943))) (node (node (lf 10671595675) (lf 864776896133988380) (lf 10671595675) (lf 10671595675)) (node (lf 12819292335) (lf 105565330604086) (lf 12819292335) (lf 12819292335)) (node (lf 125909316706469) (lf 1103486371437723656) (lf 125909316706469) (lf 125909316706469)) (node (lf 3473755) (lf 101166076461092) (lf 3473755) (lf 3473755))) (node (node (lf 1318945) (lf 12214255656) (lf 1318945) (lf 1318945)) (node (lf 927851487757353094) (lf 126456722931776) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1007699) (lf 134700912672800) (lf 1007699) (lf 1007699)) (lf 85770967367708))) (node (node (node (lf 1122313) (lf 1116998270033264704) (lf 1122313) (lf 1122313)) (node (lf 15772016811) (lf 9371765739143089799212) (lf 15772016811) (lf 15772016811)) (node (lf 9003002017000365523092) (lf 15435874390) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3326211) (lf 891787499989942280) (lf 3326211) (lf 3326211))) (node (node (lf 14161207443) (lf 1035951068926492768) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669479) (lf 1035933474257109044) (lf 135802102669479) (lf 135802102669479)) (node (lf 105784551419033653416149022) (lf 1117018059967332438) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3522861) (lf 828753600833699860) (lf 3522861) (lf 3522861))) (node (node (lf 51129505521677) (lf 136349911810076) (lf 51129505521677) (lf 51129505521677)) (node (lf 12953559225) (lf 125356540198966) (lf 12953559225) (lf 12953559225)) (node (lf 135805189808295) (lf 1103489670241091596) (lf 135805189808295) (lf 135805189808295)) (node (lf 3457383) (lf 101166210727974) (lf 3457383) (lf 3457383))) (node (node (lf 2617548835) (lf 954873077803057192) (lf 2617548835) (lf 2617548835)) (node (lf 13490512069) (lf 8265123235300205346880) (lf 13490512069) (lf 13490512069)) (node (lf 1108019663920054450) (lf 1103492970520854566) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 3489988619)))) (node (node (node (node (lf 1138821) (lf 126453166161960) (lf 1138821) (lf 1138821)) (node (lf 55528894341157) (lf 1053958868151468072) (lf 55528894341157) (lf 55528894341157)) (node (lf 6375989319) (lf 128656283091016) (lf 6375989319) (lf 6375989319)) (node (lf 16712130791) (lf 134703731245130) (lf 16712130791) (lf 16712130791))) (node (node (lf 80999653353768227677749252) (lf 1138774) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228243499) (lf 954857684774584364) (lf 4228243499) (lf 4228243499)) (node (lf 8120967241) (lf 136354877866086) (lf 8120967241) (lf 8120967241)) (node (lf 3178773) (lf 6125012663782550487052) (lf 3178773) (lf 3178773))) (node (node (lf 10256777044238822162438) (lf 1026906483658653724) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12684976283) (lf 1008922871206674484) (lf 12684976283) (lf 12684976283)) (node (lf 15101321377) (lf 9371999951612480929882) (lf 15101321377) (lf 15101321377)) (node (lf 3547567) (lf 6051252716781923729434) (lf 3547567) (lf 3547567))) (node (node (lf 6936696433977169445004) (lf 9150620974244193681436) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 55531042021443) (lf 8265123229802647207990) (lf 55531042021443) (lf 55531042021443)) (node (lf 1925227) (lf 134700107415572) (lf 1925227) (lf 1925227)) (node (lf 3424633) (lf 108864000081990) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1409359877) (lf 1138740) (lf 1409359877) (lf 1409359877)) (node (lf 88859811084653856798556166) (lf 1117015860944044072) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6107603027) (lf 1144024264971305032) (lf 6107603027) (lf 6107603027)) (node (lf 1007709) (lf 7305586267904576503816) (lf 1007709) (lf 1007709))) (node (node (lf 647199) (lf 17046683659) (lf 647199) (lf 647199)) (node (lf 1466419) (lf 8634058105779951190060) (lf 1466419) (lf 1466419)) (node (lf 121510733373595) (lf 9150566961834990714964) (lf 121510733373595) (lf 121510733373595)) (node (lf 3440925) (lf 828753600296828940) (lf 3440925) (lf 3440925))) (node (node (lf 12416360585) (lf 1026906483658752028) (lf 12416360585) (lf 12416360585)) (node (lf 69823350956063) (lf 1035951066443415604) (lf 69823350956063) (lf 69823350956063)) (node (lf 15772442819) (lf 9372063010803357253738) (lf 15772442819) (lf 15772442819)) (node (lf 3391829) (lf 891800694129475616) (lf 3391829) (lf 3391829))) (node (node (lf 6375858207) (lf 100059182432296) (lf 6375858207) (lf 6375858207)) (node (lf 8412670170696942895236) (lf 9371999931821271629878) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 69826438324327) (lf 1103486372645683226) (lf 69826438324327) (lf 69826438324327)) (node (lf 3441023) (lf 122053173510238) (lf 3441023) (lf 3441023)))) (node (node (node (lf 13221666949) (lf 100064618528822) (lf 13221666949) (lf 13221666949)) (node (lf 1333122667058069512) (lf 1008900880973856812) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 51132995624981) (lf 9372062992111659581512) (lf 51132995624981) (lf 51132995624981)) (node (lf 17114775742) (lf 747672311913824264) (lf 17114775742) (lf 17114775742))) (node (node (lf 1204243) (lf 128652189450326) (lf 1204243) (lf 1204243)) (node (lf 34638307581975) (lf 954863182198259764) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101305051) (lf 1026940568519524438) (lf 15101305051) (lf 15101305051)) (node (lf 3408169) (lf 7453178241490100633620) (lf 3408169) (lf 3408169))) (node (node (lf 14698127515) (lf 7822320292945868685340) (lf 14698127515) (lf 14698127515)) (node (lf 17114325151) (lf 8412580088802280210486) (lf 17114325151) (lf 17114325151)) (node (lf 134155788124324) (lf 1103503963624030216) (lf 134155788124324) (lf 134155788124324)) (node (lf 3342687) (lf 882795693897973796) (lf 3342687) (lf 3342687))) (node (node (lf 53330676293649) (lf 1008906378532012072) (lf 53330676293649) (lf 53330676293649)) (node (lf 1035941177349128326) (lf 954868679890862144) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 679987) (lf 134702523777060) (lf 679987) (lf 679987)) (lf 981870490002604060))) (node (node (node (lf 9740205152082650513412) (lf 981894679258415176) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 59926403915789) (lf 8486367059599694495788) (lf 59926403915789) (lf 59926403915789)) (node (lf 6376054855) (lf 123159932829786) (lf 6376054855) (lf 6376054855)) (node (lf 3178761) (lf 74774173515784) (lf 3178761) (lf 3178761))) (node (node (lf 29139004465171) (lf 1117015862219309152) (lf 29139004465171) (lf 29139004465171)) (node (lf 100617327796375) (lf 109956934729780) (lf 100617327796375) (lf 100617327796375)) (node (lf 140202833862863) (lf 1144040757645852758) (lf 140202833862863) (lf 140202833862863)) (node (lf 3473717) (lf 891794097059708948) (lf 3473717) (lf 3473717))) (node (node (lf 10478164980977407000588) (lf 8412670146501176623132) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1597507) (lf 139650191573046) (lf 1597507) (lf 1597507)) (node (lf 1108012517094375590) (lf 134699570495500) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3391851) (lf 855775196047982630) (lf 3391851) (lf 3391851))) (node (node (lf 11476967587) (lf 1035937872303685672) (lf 11476967587) (lf 11476967587)) (node (lf 110514207752328) (lf 9150566950839874437184) (lf 110514207752328) (lf 110514207752328)) (node (lf 958517) (lf 134701583761450) (lf 958517) (lf 958517)) (lf 105562444922920))))) (node (node (node (node (node (lf 286725) (lf 116557292929064) (lf 286725) (lf 286725)) (node (lf 15235080355) (lf 14630469672) (lf 15235080355) (lf 15235080355)) (node (lf 120410416439491) (lf 8486529200181396406336) (lf 120410416439491) (lf 120410416439491)) (node (lf 8523817079) (lf 134703731900490) (lf 8523817079) (lf 8523817079))) (node (node (lf 106507) (lf 1035937874518523976) (lf 106507) (lf 106507)) (node (lf 1351139264859242508) (lf 8412616112101741101100) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 52232641372183) (lf 139652607492186) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326217) (lf 6124985642184786214924) (lf 3326217) (lf 3326217))) (node (node (lf 10182981059645083369476) (lf 1144039658134208523) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9076626847213796245654) (lf 1117002666804314164) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1008928926708908190) (lf 8486511200076538052698) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3424567) (lf 828753600967917590) (lf 3424567) (lf 3424567))) (node (node (lf 86322065875085) (lf 1026906483659030556) (lf 86322065875085) (lf 86322065875085)) (node (lf 13356277955) (lf 8486457137089800208438) (lf 13356277955) (lf 13356277955)) (node (lf 57731273498665) (lf 1103472078591655956) (lf 57731273498665) (lf 57731273498665)) (node (lf 3244399) (lf 909818391173873702) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1204359) (lf 819749693805658123) (lf 1204359) (lf 1204359)) (node (lf 94569074278532) (lf 125351037157416) (lf 94569074278532) (lf 94569074278532)) (node (lf 1827023) (lf 8412670170690432434248) (lf 1827023) (lf 1827023)) (node (lf 1144050661371723958) (lf 5903588682303826657288) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 85771370446980) (lf 15033524320) (lf 85771370446980) (lf 85771370446980)) (node (lf 1433771) (lf 8634031084182186917932) (lf 1433771) (lf 1433771)) (node (lf 1794139) (lf 981901273039814740) (lf 1794139) (lf 1794139)) (node (lf 3211543) (lf 7453178237092054122508) (lf 3211543) (lf 3211543))) (node (node (lf 12282224791) (lf 94568469331996) (lf 12282224791) (lf 12282224791)) (node (lf 104466222497946) (lf 119852807929908) (lf 104466222497946) (lf 104466222497946)) (node (lf 7181475939) (lf 9371972933313251541088) (lf 7181475939) (lf 7181475939)) (node (lf 3342661) (lf 7305631313796454940698) (lf 3342661) (lf 3342661))) (node (node (lf 8117414157133615890572) (lf 819749693805658152) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 97926681115941660810297348) (lf 9371927874227233570870) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 109412288176133265261609002) (lf 134702523662358) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3219847) (lf 891817186803892286) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483200005) (lf 119856096297012) (lf 2483200005) (lf 2483200005)) (node (lf 127005875364007) (lf 1117019159478976552) (lf 127005875364007) (lf 127005875364007)) (node (lf 6107586627) (lf 9371927884122838220872) (lf 6107586627) (lf 6107586627)) (node (lf 2007229) (lf 6051252706886319079432) (lf 2007229) (lf 2007229))) (node (node (lf 1695883) (lf 1026937272601968724) (lf 1695883) (lf 1695883)) (node (lf 1499315) (lf 8634085127377715462188) (lf 1499315) (lf 1499315)) (node (lf 999920078253867162) (lf 9150593983432754987092) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3211553) (lf 7453340366678639755276) (lf 3211553) (lf 3211553))) (node (node (lf 101165137297544) (lf 100066027552796) (lf 101165137297544) (lf 101165137297544)) (node (lf 12953575583) (lf 1117018059967332404) (lf 12953575583) (lf 12953575583)) (node (lf 57731139018789) (lf 1103464381204840456) (lf 57731139018789) (lf 57731139018789)) (node (lf 3408215) (lf 747687705076613156) (lf 3408215) (lf 3408215))) (node (node (lf 10671579287) (lf 119852807651368) (lf 10671579287) (lf 10671579287)) (node (lf 98530627489893313900199942) (lf 8265042170506912530496) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13503516619794991923246) (lf 1103475377931894816) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 109960223064075))) (node (node (node (lf 188423) (lf 1116992772475125814) (lf 188423) (lf 188423)) (node (lf 10994736874783047434250) (lf 7379517379178834346028) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 51132995510293) (lf 126458065109076) (lf 51132995510293) (lf 51132995510293)) (node (lf 3187075) (lf 999900281473581064) (lf 3187075) (lf 3187075))) (node (node (lf 5570224147) (lf 1026940571136852058) (lf 5570224147) (lf 5570224147)) (node (lf 11437512784544503480342) (lf 1116992771199516724) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14832803997) (lf 1026943867054456918) (lf 14832803997) (lf 14832803997)) (node (lf 3244331) (lf 828750302298767380) (lf 3244331) (lf 3244331))) (node (node (lf 8043492070650799079562) (lf 116558702215196) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 21475369022) (lf 8412616117599299239990) (lf 21475369022) (lf 21475369022)) (node (lf 57731273252903) (lf 1103466580496564236) (lf 57731273252903) (lf 57731273252903)) (node (lf 3424613) (lf 828755801064947750) (lf 3424613) (lf 3424613))) (node (node (lf 15100813471) (lf 12885426216) (lf 15100813471) (lf 15100813471)) (node (lf 7047028807) (lf 9150539929242110165056) (lf 7047028807) (lf 7047028807)) (node (lf 2007219) (lf 1103503965503078436) (lf 2007219) (lf 2007219)) (lf 1053928081825431563)))) (node (node (node (node (lf 286731) (lf 119852807553035) (lf 286731) (lf 286731)) (node (lf 1351717) (lf 15704342568) (lf 1351717) (lf 1351717)) (node (lf 1053955576127045770) (lf 9372062987713613070400) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8523800679) (lf 134702925938750) (lf 8523800679) (lf 8523800679))) (node (node (lf 1155211) (lf 1117002667811340360) (lf 1155211) (lf 1155211)) (node (lf 95119232770189) (lf 119858310889516) (lf 95119232770189) (lf 95119232770189)) (node (lf 8120885333) (lf 136354475212896) (lf 8120885333) (lf 8120885333)) (node (lf 3260685) (lf 7231790286609372577804) (lf 3260685) (lf 3260685))) (node (node (lf 14295474325) (lf 774704900767809564) (lf 14295474325) (lf 14295474325)) (node (lf 136902151184567) (lf 15033172020) (lf 136902151184567) (lf 136902151184567)) (node (lf 1144036915530023070) (lf 8486529214475047567450) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3350935) (lf 7305766419586253045782) (lf 3350935) (lf 3350935))) (node (node (lf 88521223348365) (lf 8486484144393913319452) (lf 88521223348365) (lf 88521223348365)) (node (lf 13624729795) (lf 981884780365398070) (lf 13624729795) (lf 13624729795)) (node (lf 66527500738633) (lf 134702523645972) (lf 66527500738633) (lf 66527500738633)) (node (lf 3359091) (lf 91266847932454) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1335435) (lf 1026915279751708683) (lf 1335435) (lf 1335435)) (node (lf 1026915284114751620) (lf 1008926169741606952) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15101190345) (lf 9371900862525073948744) (lf 15101190345) (lf 15101190345)) (node (lf 136905708437688) (lf 5534689829625983565832) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 139275) (lf 15435874315) (lf 139275) (lf 139275)) (node (lf 12819226795) (lf 1008900880974135340) (lf 12819226795) (lf 12819226795)) (node (lf 104576584825608357357961290) (lf 1053958868151484500) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3326231) (lf 6272613637970259607564) (lf 3326231) (lf 3326231))) (node (node (lf 10134659209) (lf 8633850931400998748188) (lf 10134659209) (lf 10134659209)) (node (lf 1548461) (lf 128649974693940) (lf 1548461) (lf 1548461)) (node (lf 15504023779) (lf 9371999954911015813216) (lf 15504023779) (lf 15504023779)) (node (lf 3260743) (lf 7453250302382673575962) (lf 3260743) (lf 3260743))) (node (node (lf 4228128799) (lf 94563771711528) (lf 4228128799) (lf 4228128799)) (node (lf 125908377215173) (lf 9150593966940080570422) (lf 125908377215173) (lf 125908377215173)) (node (lf 15772434602) (lf 1103503964563554326) (lf 15772434602) (lf 15772434602)) (node (lf 3441021) (lf 891820485338775620) (lf 3441021) (lf 3441021)))) (node (node (node (lf 10000343173) (lf 136348502523956) (lf 10000343173) (lf 10000343173)) (node (lf 1035927981531652230) (lf 819749693805723692) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14295916691) (lf 9150593976835685220424) (lf 14295916691) (lf 14295916691)) (node (lf 69826975227999) (lf 828752500516749320) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1433759) (lf 1144030862041055243) (lf 1433759) (lf 1433759)) (node (lf 1466515) (lf 9150611975841031946284) (lf 1466515) (lf 1466515)) (node (lf 1810525) (lf 9150611997831264501844) (lf 1810525) (lf 1810525)) (node (lf 3309861) (lf 76973196771340) (lf 3309861) (lf 3309861))) (node (node (lf 10404098780955983101962) (lf 9150404801462079504412) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 140200686117047) (lf 1144042956669141044) (lf 140200686117047) (lf 140200686117047)) (node (lf 107598678058756990325784612) (lf 1103473177297993736) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3359067) (lf 891813892295540772) (lf 3359067) (lf 3359067))) (node (node (lf 14966579351) (lf 136347495333928) (lf 14966579351) (lf 14966579351)) (node (lf 98531217821735768159698950) (lf 119859653066816) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 974931) (lf 1103490771094913056) (lf 974931) (lf 974931)) (lf 10469212171))) (node (node (node (lf 1237127) (lf 105562176667712) (lf 1237127) (lf 1237127)) (node (lf 129204227498147) (lf 8412535047308448284716) (lf 129204227498147) (lf 129204227498147)) (node (lf 1098999269653364932) (lf 14630469718) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3260675) (lf 8191237149027105013768) (lf 3260675) (lf 3260675))) (node (node (lf 12013707411) (lf 1144034161180262490) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091735) (lf 105558888153140) (lf 105015777091735) (lf 105015777091735)) (node (lf 69825498701915) (lf 1144037459110920278) (lf 69825498701915) (lf 69825498701915)) (node (lf 3440941) (lf 720657311621971988) (lf 3440941) (lf 3440941))) (node (node (lf 15944730714125) (lf 125354795368476) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691421857) (lf 12214517814) (lf 106115691421857) (lf 106115691421857)) (node (lf 108203214782563847118798886) (lf 1103475376589717516) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3359079) (lf 909828290939273254) (lf 3359079) (lf 3359079))) (node (node (lf 15101075617) (lf 1035933474257109032) (lf 15101075617) (lf 15101075617)) (node (lf 4899512329) (lf 1026926274868330560) (lf 4899512329) (lf 4899512329)) (node (lf 1859795) (lf 134702523793446) (lf 1859795) (lf 1859795)) (lf 94560953106443)))) (node (node (node (node (lf 548899) (lf 125351036780555) (lf 548899) (lf 548899)) (node (lf 55528357437477) (lf 1008922871206674472) (lf 55528357437477) (lf 55528357437477)) (node (lf 5302214727) (lf 123158724870216) (lf 5302214727) (lf 5302214727)) (node (lf 7986798647) (lf 1103503967784779846) (lf 7986798647) (lf 7986798647))) (node (node (lf 1155085) (lf 14228217940) (lf 1155085) (lf 1155085)) (node (lf 846771849111306380) (lf 128654404042796) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6510256201) (lf 136354743648356) (lf 6510256201) (lf 6510256201)) (node (lf 3244303) (lf 666609717644263436) (lf 3244303) (lf 3244303))) (node (node (lf 1237015) (lf 954848888546983964) (lf 1237015) (lf 1237015)) (node (lf 12819341483) (lf 16643981364) (lf 12819341483) (lf 12819341483)) (node (lf 6510321697) (lf 9150621008329054142554) (lf 6510321697) (lf 6510321697)) (node (lf 3473729) (lf 891795196973989910) (lf 3473729) (lf 3473729))) (node (node (lf 121506840682637) (lf 8634103132980131954716) (lf 121506840682637) (lf 121506840682637)) (node (lf 15235375299) (lf 1053942375477067830) (lf 15235375299) (lf 15235375299)) (node (lf 13282196222757368004680) (lf 1103492969312894996) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3252619) (lf 999903583229689918) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597603) (lf 100059182432267) (lf 1597603) (lf 1597603)) (node (lf 56628540153895) (lf 1026943867054456872) (lf 56628540153895) (lf 56628540153895)) (node (lf 15034073288) (lf 1035937872303800392) (lf 15034073288) (lf 15034073288)) (node (lf 1007723) (lf 7305577260705321746440) (lf 1007723) (lf 1007723))) (node (node (lf 253963) (lf 16644104312) (lf 253963) (lf 253963)) (node (lf 1581231) (lf 1144008871808516140) (lf 1581231) (lf 1581231)) (node (lf 104576584825607806998102042) (lf 8412697198885266473044) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3277083) (lf 7453205258689818394636) (lf 3277083) (lf 3277083))) (node (node (lf 12416376969) (lf 10469408796) (lf 12416376969) (lf 12416376969)) (node (lf 12684992669) (lf 1117012562409111604) (lf 12684992669) (lf 12684992669)) (node (lf 15772475619) (lf 9150639028225121796196) (lf 15772475619) (lf 15772475619)) (node (lf 3195211) (lf 828753601639006240) (lf 3195211) (lf 3195211))) (node (node (lf 6375596059) (lf 1035922479140667432) (lf 6375596059) (lf 6375596059)) (node (lf 1026937276696404162) (lf 9150620988537844842550) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7315742821) (lf 1103473178505953306) (lf 7315742821) (lf 7315742821)) (node (lf 3359103) (lf 999907976310145094) (lf 3359103) (lf 3359103)))) (node (node (node (lf 11074117765) (lf 12214919222) (lf 11074117765) (lf 11074117765)) (node (lf 57727112224777) (lf 954857684640104492) (lf 57727112224777) (lf 57727112224777)) (node (lf 1744981) (lf 9371972920119112007752) (lf 1744981) (lf 1744981)) (node (lf 14093884496544902398014) (lf 828753600028393480) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1140957193) (lf 123154631229526) (lf 1140957193) (lf 1140957193)) (node (lf 1387172460461588500) (lf 9372062976718496792620) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6510321749) (lf 9371999948313946046548) (lf 6510321749) (lf 6510321749)) (node (lf 3260711) (lf 828747003763834900) (lf 3260711) (lf 3260711))) (node (node (lf 120407194837147) (lf 8412580074508629049372) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819292319) (lf 864791189785149494) (lf 12819292319) (lf 12819292319)) (node (lf 134155788370116) (lf 1103489669972656136) (lf 134155788370116) (lf 134155788370116)) (node (lf 3490139) (lf 101166076510244) (lf 3490139) (lf 3490139))) (node (node (lf 35736342749213) (lf 954863182198259752) (lf 35736342749213) (lf 35736342749213)) (node (lf 8486430125394151096454) (lf 128655746220096) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1007667) (lf 134700912721952) (lf 1007667) (lf 1007667)) (lf 85767678558219))) (node (node (node (lf 9740061023700435124228) (lf 1144019866924613643) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 15771984035) (lf 105564659515436) (lf 15771984035) (lf 15771984035)) (node (lf 1098999269653250196) (lf 15704342614) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3350935) (lf 891787500392595464) (lf 3350935) (lf 3350935))) (node (node (lf 14161240211) (lf 1053965467167572064) (lf 14161240211) (lf 14161240211)) (node (lf 135802102669463) (lf 1116998268757737524) (lf 135802102669463) (lf 135802102669463)) (node (lf 123710025195727) (lf 1144039658134208598) (lf 123710025195727) (lf 123710025195727)) (node (lf 3375413) (lf 747678908983590932) (lf 3375413) (lf 3375413))) (node (node (lf 10477894764999764770828) (lf 139648446742556) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12953559201) (lf 126456051843126) (lf 12953559201) (lf 12953559201)) (node (lf 135255434215622) (lf 1103490769752735756) (lf 135255434215622) (lf 135255434215622)) (node (lf 3309929) (lf 7305766428382346068006) (lf 3309929) (lf 3309929))) (node (node (lf 2885984291) (lf 109956934729768) (lf 2885984291) (lf 2885984291)) (node (lf 110514274869385) (lf 8412697187890150195264) (lf 110514274869385) (lf 110514274869385)) (node (lf 991349) (lf 134701315325990) (lf 991349) (lf 991349)) (lf 9328558120)))) (node (node (node (node (lf 1204357) (lf 128652189450280) (lf 1204357) (lf 1204357)) (node (lf 88253503491431971867082756) (lf 1117009263874179112) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7449731143) (lf 136352864600136) (lf 7449731143) (lf 7449731143)) (node (lf 16712130743) (lf 134703731294282) (lf 16712130743) (lf 16712130743))) (node (node (lf 9887580933094851559428) (lf 14630469643) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 7449468971) (lf 8043735273822407524396) (lf 7449468971) (lf 7449468971)) (node (lf 1549291054145634376) (lf 139653412798566) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 3195157) (lf 6272586616372495335436) (lf 3195157) (lf 3195157))) (node (node (lf 10256777044239291965446) (lf 1053928081825529884) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12819259547) (lf 1026937269984591924) (lf 12819259547) (lf 12819259547)) (node (lf 15101304993) (lf 9372063002007264231514) (lf 15101304993) (lf 15101304993)) (node (lf 3178821) (lf 6125039693076896153626) (lf 3178821) (lf 3178821))) (node (node (lf 8117288054694580748428) (lf 9150638988642703196188) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 55531042054213) (lf 8412697182392592056374) (lf 55531042054213) (lf 55531042054213)) (node (lf 59930564976683) (lf 1103469879702585366) (lf 59930564976683) (lf 59930564976683)) (node (lf 3449251) (lf 12348932200) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483101701) (lf 116553870114827) (lf 2483101701) (lf 2483101701)) (node (lf 88859811120685952419553286) (lf 1144037459110920232) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5704933443) (lf 8265123239698251857992) (lf 5704933443) (lf 5704933443)) (node (lf 958557) (lf 8191029983444245594120) (lf 958557) (lf 958557))) (node (node (lf 647215) (lf 17046790270) (lf 647215) (lf 647215)) (node (lf 3691421747) (lf 9150566939844758159404) (lf 3691421747) (lf 3691421747)) (node (lf 122610245066955) (lf 9371927890719907987540) (lf 122610245066955) (lf 122610245066955)) (node (lf 3473693) (lf 747674510937079820) (lf 3473693) (lf 3473693))) (node (node (lf 12416458889) (lf 1053928081825628188) (lf 12416458889) (lf 12416458889)) (node (lf 11732417495893667069982) (lf 1053965465221333044) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15772442787) (lf 134700107522068) (lf 15772442787) (lf 15772442787)) (node (lf 3424597) (lf 87968313049120) (lf 3424597) (lf 3424597))) (node (node (lf 10805829787) (lf 105557411659816) (lf 10805829787) (lf 10805829787)) (node (lf 1026937276495052932) (lf 9372062982216054931510) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 69826438324303) (lf 1103489671180615706) (lf 69826438324303) (lf 69826438324303)) (lf 3473791))) (node (node (node (lf 13221798021) (lf 100061329932299) (lf 13221798021) (lf 13221798021)) (node (lf 1400875) (lf 1026915279751774252) (lf 1400875) (lf 1400875)) (node (lf 46734814781461) (lf 14227783764) (lf 46734814781461) (lf 46734814781461)) (node (lf 140204243140798) (lf 747672312316477448) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 1543675923) (lf 136348502523990) (lf 1543675923) (lf 1543675923)) (node (lf 11437260579116744491030) (lf 100061329932340) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14832853205) (lf 1035947767908483158) (lf 14832853205) (lf 14832853205)) (node (lf 3457321) (lf 693635713857699860) (lf 3457321) (lf 3457321))) (node (node (lf 10671579283) (lf 900805693153017884) (lf 10671579283) (lf 10671579283)) (node (lf 140200551833775) (lf 8486367065097252634678) (lf 140200551833775) (lf 140200551833775)) (node (lf 1892455) (lf 134699302060040) (lf 1892455) (lf 1892455)) (node (lf 3408225) (lf 891802893152731172) (lf 3408225) (lf 3408225))) (node (node (lf 10625612834976808796176) (lf 1026920777309929512) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1646665) (lf 8043735284817523802176) (lf 1646665) (lf 1646665)) (node (lf 111830139851395718072385586) (lf 101166076616740) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 1008892084880637963))) (node (node (node (lf 9740205152083120300038) (lf 1008916277022687304) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1351104630041640972) (lf 109962706092076) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6376054807) (lf 125358956118106) (lf 6376054807) (lf 6376054807)) (node (lf 3211529) (lf 5534689831825006821388) (lf 3211529) (lf 3211529))) (node (node (lf 46732801122323) (lf 1144037459715145824) (lf 46732801122323) (lf 46732801122323)) (node (lf 135802505322647) (lf 981894675969933364) (lf 135802505322647) (lf 135802505322647)) (node (lf 140202833862815) (lf 1117021358502264918) (lf 140202833862815) (lf 140202833862815)) (node (lf 3506485) (lf 81371243282452) (lf 3506485) (lf 3506485))) (node (node (lf 10478164982626875768844) (lf 8486457122796149047324) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 4765294659) (lf 954863182332723254) (lf 4765294659) (lf 4765294659)) (node (lf 135255433986214) (lf 134699570544652) (lf 135255433986214) (lf 135255433986214)) (node (lf 3441003) (lf 882796793409601574) (lf 3441003) (lf 3441003))) (node (node (lf 12013838499) (lf 1117002666804314152) (lf 12013838499) (lf 12013838499)) (node (lf 1663051) (lf 9371927879724791709760) (lf 1663051) (lf 1663051)) (node (lf 2040053) (lf 134701583810602) (lf 2040053) (lf 2040053)) (lf 109960223064104))))) (node (node (node (node (node (lf 548869) (lf 116553870016523) (lf 548869) (lf 548869)) (node (lf 12013887651) (lf 15033172008) (lf 12013887651) (lf 12013887651)) (node (lf 129207314800843) (lf 8634103152771341254720) (lf 129207314800843) (lf 129207314800843)) (node (lf 8121147495) (lf 134705074077790) (lf 8121147495) (lf 8121147495))) (node (node (lf 221195) (lf 1035937874786959432) (lf 221195) (lf 221195)) (node (lf 11611234469) (lf 8486403088396713525292) (lf 11611234469) (lf 11611234469)) (node (lf 103367511432038389123694614) (lf 125359358771296) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3178765) (lf 6272559594774731063308) (lf 3178765) (lf 3178765))) (node (node (lf 10537312403) (lf 1053968765702455398) (lf 10537312403) (lf 10537312403)) (node (lf 9076653869361651826838) (lf 14227767348) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1144037465621479582) (lf 8634085152666482901082) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3473719) (lf 7305658333195195957270) (lf 3473719) (lf 3473719))) (node (node (lf 103914386186389) (lf 1053928081825906716) (lf 103914386186389) (lf 103914386186389)) (node (lf 13624713411) (lf 8634031089679745056822) (lf 13624713411) (lf 13624713411)) (node (lf 66527500755017) (lf 738671711003901972) (lf 66527500755017) (lf 66527500755017)) (node (lf 3285391) (lf 909818391576526886) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1335431) (lf 11543085067) (lf 1335431) (lf 1335431)) (node (lf 125355869642914) (lf 126450683002920) (lf 125355869642914) (lf 125355869642914)) (node (lf 13893198023) (lf 8486457146985404858440) (lf 13893198023) (lf 13893198023)) (node (lf 2039929) (lf 7231754255613330292744) (lf 2039929) (lf 2039929))) (node (node (lf 94567463469188) (lf 15301640203) (lf 94567463469188) (lf 94567463469188)) (node (lf 1433767) (lf 9150539918246993887276) (lf 1433767) (lf 1433767)) (node (lf 51133398212635) (lf 1008922871206690900) (lf 51133398212635) (lf 51133398212635)) (node (lf 3227927) (lf 693631315811188748) (lf 3227927) (lf 3227927))) (node (node (lf 100615985488019) (lf 7822194192156302082076) (lf 100615985488019) (lf 100615985488019)) (node (lf 103366039781530) (lf 123151745466420) (lf 103366039781530) (lf 103366039781530)) (node (lf 7181492323) (lf 9150621011627589025888) (lf 7181492323) (lf 7181492323)) (node (lf 3162439) (lf 7453205266386399789082) (lf 3162439) (lf 3162439))) (node (node (lf 1302559) (lf 864785690750451752) (lf 1302559) (lf 1302559)) (node (lf 117111478853827) (lf 8412724203990356328502) (lf 117111478853827) (lf 117111478853827)) (node (lf 109412288167125515646877738) (lf 1103486372377247766) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3375485) (lf 891817187206545470) (lf 3375485) (lf 3375485)))) (node (node (node (lf 4630683653) (lf 125351036878859) (lf 4630683653) (lf 4630683653)) (node (lf 819750800901554310) (lf 1144040757645852712) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 102157552558725185994768402) (lf 8412724213885960978504) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1810621) (lf 6125039683181291503624) (lf 1810621) (lf 1810621))) (node (node (lf 1302663) (lf 1035944471856726100) (lf 1302663) (lf 1302663)) (node (lf 12282388643) (lf 9150593961442522431532) (lf 12282388643) (lf 12282388643)) (node (lf 999920078253801626) (lf 9371954912317672259668) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3244321) (lf 891789699013197836) (lf 3244321) (lf 3244321))) (node (node (lf 101165808402568) (lf 7822239228152575868956) (lf 101165808402568) (lf 101165808402568)) (node (lf 17114341567) (lf 1144039658134208564) (lf 17114341567) (lf 17114341567)) (node (lf 59930162274341) (lf 1103466580228128776) (lf 59930162274341) (lf 59930162274341)) (node (lf 3178841) (lf 747687705479266340) (lf 3178841) (lf 3178841))) (node (node (lf 12819095707) (lf 123151745187880) (lf 12819095707) (lf 12819095707)) (node (lf 98531217785703672605851654) (lf 9150485886046581620800) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13503584176538181550126) (lf 134702523744288) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 85770966990876))) (node (node (node (lf 319495) (lf 1144014369366392843) (lf 319495) (lf 319495)) (node (lf 11745468587) (lf 100067101294636) (lf 11745468587) (lf 11745468587)) (node (lf 102762974726246480931749908) (lf 128657088397396) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3195139) (lf 101164197412872) (lf 3195139) (lf 3195139))) (node (node (lf 3422773267) (lf 1035947770391609434) (lf 3422773267) (lf 3422773267)) (node (lf 101717107957927) (lf 1144014369366392884) (lf 101717107957927) (lf 101717107957927)) (node (lf 1008927827197329564) (lf 1035951066443415638) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3309867) (lf 7231844334202947633172) (lf 3309867) (lf 3309867))) (node (node (lf 1286173) (lf 10469687324) (lf 1286173) (lf 1286173)) (node (lf 175926223028256) (lf 8486403093894271664182) (lf 175926223028256) (lf 175926223028256)) (node (lf 61029808365607) (lf 1103469879031496716) (lf 61029808365607) (lf 61029808365607)) (node (lf 3457381) (lf 855785095410728998) (lf 3457381) (lf 3457381))) (node (node (lf 12953329821) (lf 981890277923356712) (lf 12953329821) (lf 12953329821)) (node (lf 4899528713) (lf 9371900858127027437632) (lf 4899528713) (lf 4899528713)) (node (lf 2023651) (lf 134701181108260) (lf 2023651) (lf 2023651)) (lf 1116978478555529244)))) (node (node (node (node (lf 548875) (lf 119856096297000) (lf 548875) (lf 548875)) (node (lf 29139809902627) (lf 16643981352) (lf 29139809902627) (lf 29139809902627)) (node (lf 1053962173398212746) (lf 116561655005256) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 8523800663) (lf 1103490773510832196) (lf 8523800663) (lf 8523800663))) (node (node (lf 1269899) (lf 1144024265575612488) (lf 1269899) (lf 1269899)) (node (lf 12684992677) (lf 123156845821996) (lf 12684992677) (lf 12684992677)) (node (lf 6510272585) (lf 139653010145376) (lf 6510272585) (lf 6510272585)) (node (lf 3293453) (lf 7305577262904345001996) (lf 3293453) (lf 3293453))) (node (node (lf 14295408773) (lf 85765396955164) (lf 14295408773) (lf 14295408773)) (node (lf 16711622839) (lf 15301640244) (lf 16711622839) (lf 16711622839)) (node (lf 1843297) (lf 8634103167064992415834) (lf 1843297) (lf 1843297)) (node (lf 3375425) (lf 8191210135125922136086) (lf 3375425) (lf 3375425))) (node (node (lf 103914654638229) (lf 8412724189696705167388) (lf 103914654638229) (lf 103914654638229)) (node (lf 14161600707) (lf 1008906378532274230) (lf 14161600707) (lf 14161600707)) (node (lf 66527500738601) (lf 1103486372243030036) (lf 66527500738601) (lf 66527500738601)) (node (lf 3391859) (lf 909828291207708714) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1597579) (lf 1026915282369413164) (lf 1597579) (lf 1597579)) (node (lf 125355869642884) (lf 1026940568519524392) (lf 125355869642884) (lf 125355869642884)) (node (lf 1695945) (lf 981894675970048072) (lf 1695945) (lf 1695945)) (node (lf 136905708437688) (lf 5682263782215928414216) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 253969) (lf 15704342539) (lf 253969) (lf 253969)) (node (lf 12819226791) (lf 1026915279752052780) (lf 12819226791) (lf 12819226791)) (node (lf 104576584825608357357961242) (lf 1117009263874195540) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3162395) (lf 828750301761896460) (lf 3162395) (lf 3162395))) (node (node (lf 12416376981) (lf 9150359765465805717532) (lf 12416376981) (lf 12416376981)) (node (lf 1548445) (lf 136347495612468) (lf 1548445) (lf 1548445)) (node (lf 15772459235) (lf 9372063005305799114848) (lf 15772459235) (lf 15772459235)) (node (lf 3293511) (lf 909828290133966874) (lf 3293511) (lf 3293511))) (node (node (lf 6375612447) (lf 981879282806915112) (lf 6375612447) (lf 6375612447)) (node (lf 117111478853765) (lf 8486529194683838267446) (lf 117111478853765) (lf 117111478853765)) (node (lf 15772237994) (lf 134700241584150) (lf 15772237994) (lf 15772237994)) (node (lf 3473789) (lf 909835983359918150) (lf 3473789) (lf 3473789)))) (node (node (node (lf 11074084997) (lf 136348770959412) (lf 11074084997) (lf 11074084997)) (node (lf 22542605918217) (lf 864785690750517292) (lf 22542605918217) (lf 22542605918217)) (node (lf 14698569923) (lf 9371954905720602493000) (lf 14698569923) (lf 14698569923)) (node (lf 69826438225983) (lf 8191093033839028895752) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1695903) (lf 119855827861590) (lf 1695903) (lf 1695903)) (node (lf 1387172460461703204) (lf 9371972904725949218860) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6510321755) (lf 9371972926716181774420) (lf 6510321755) (lf 6510321755)) (node (lf 3162407) (lf 6051225691885624573972) (lf 3162407) (lf 3162407))) (node (node (lf 85232590831888008332066826) (lf 7379562406379015110684) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 140200686117039) (lf 1144050653250650164) (lf 140200686117039) (lf 140200686117039)) (node (lf 107598678076771388835266596) (lf 1103475376321282056) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3391835) (lf 909828290805055524) (lf 3391835) (lf 3391835))) (node (node (lf 14966841503) (lf 139646432870440) (lf 14966841503) (lf 14966841503)) (node (lf 127007083520195) (lf 123158187999296) (lf 127007083520195) (lf 127007083520195)) (node (lf 974899) (lf 1103492970118201376) (lf 974899) (lf 974899)) (lf 10470121500))) (node (node (node (lf 1368199) (lf 1035933476740448320) (lf 1368199) (lf 1368199)) (node (lf 15772000427) (lf 8486322023603420708908) (lf 15772000427) (lf 15772000427)) (node (lf 1098999269653364884) (lf 15033172054) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3293443) (lf 882780300735184904) (lf 3293443) (lf 3293443))) (node (node (lf 14161191059) (lf 1144034160575987723) (lf 14161191059) (lf 14161191059)) (node (lf 135802505339063) (lf 981890277923356724) (lf 135802505339063) (lf 135802505339063)) (node (lf 69825498701911) (lf 1035953265466703958) (lf 69825498701911) (lf 69825498701911)) (node (lf 3457325) (lf 828752501322055700) (lf 3457325) (lf 3457325))) (node (node (lf 18143888187405) (lf 126454307012636) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953575609) (lf 119858981978166) (lf 12953575609) (lf 12953575609)) (node (lf 108203214755541699262988326) (lf 134702523580428) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3408231) (lf 999900283486847014) (lf 3408231) (lf 3408231))) (node (node (lf 1008911880453079196) (lf 1144019866924613672) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 57729259970569) (lf 1035933474257289280) (lf 57729259970569) (lf 57729259970569)) (node (lf 1859763) (lf 1103489671985922086) (lf 1859763) (lf 1859763)) (lf 94567328481320)))) (node (node (node (node (lf 77978150488493595035746308) (lf 125353654517800) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528894308389) (lf 1026937269984591912) (lf 55528894308389) (lf 55528894308389)) (node (lf 6375989323) (lf 125357748158536) (lf 6375989323) (lf 6375989323)) (node (lf 7986667575) (lf 134703462809670) (lf 7986667575) (lf 7986667575))) (node (node (lf 15944059559941) (lf 1106006) (lf 15944059559941) (lf 15944059559941)) (node (lf 1433647) (lf 136350985551916) (lf 1433647) (lf 1433647)) (node (lf 8120967253) (lf 139653278580836) (lf 8120967253) (lf 8120967253)) (node (lf 3293455) (lf 666609718046916620) (lf 3293455) (lf 3293455))) (node (node (lf 10256632915856606773254) (lf 85767678656540) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12819341467) (lf 17046683700) (lf 12819341467) (lf 12819341467)) (node (lf 1585320401457348640) (lf 9371981937213971415130) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3506497) (lf 999881587628425238) (lf 3506497) (lf 3506497))) (node (node (lf 103914386137229) (lf 9150611967044938924060) (lf 103914386137229) (lf 103914386137229)) (node (lf 8338874188302428700867) (lf 1116992771199778870) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13282128667113555558440) (lf 1103503964429336596) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3375481) (lf 999907981276201030) (lf 3375481) (lf 3375481)))) (node (node (node (lf 7158066364012550996100) (lf 109960223064116) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 56628540137507) (lf 1035951066443415592) (lf 56628540137507) (lf 56628540137507)) (node (lf 1728595) (lf 1053952271081717832) (lf 1728595) (lf 1728595)) (node (lf 1007707) (lf 8191020976244990836744) (lf 1007707) (lf 1007707))) (node (node (lf 385035) (lf 16643981323) (lf 385035) (lf 385035)) (node (lf 1581229) (lf 8265123224305089069100) (lf 1581229) (lf 1581229)) (node (lf 122610379350219) (lf 8486484175180238897236) (lf 122610379350219) (lf 122610379350219)) (node (lf 3375389) (lf 720652913172807692) (lf 3375389) (lf 3375389))) (node (node (lf 10805747849) (lf 85767678754844) (lf 10805747849) (lf 10805747849)) (node (lf 1564735) (lf 1144034160575987764) (lf 1564735) (lf 1564735)) (node (lf 15504007363) (lf 9371999957110039068772) (lf 15504007363) (lf 15504007363)) (node (lf 3293515) (lf 747685506053357600) (lf 3293515) (lf 3293515))) (node (node (lf 4228112407) (lf 1116987273641295912) (lf 4228112407) (lf 4228112407)) (node (lf 954873085387358340) (lf 9371981917422762115126) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7315742765) (lf 1103475377529241626) (lf 7315742765) (lf 7315742765)) (node (lf 3383707) (lf 108859033976902) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221601413) (lf 12214255627) (lf 13221601413) (lf 13221601413)) (node (lf 1333122667058085924) (lf 94563771777068) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 5704933397) (lf 9150620998433449492552) (lf 5704933397) (lf 5704933397)) (node (lf 140204310257855) (lf 7305658325498614562824) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 2214731789) (lf 125353654517846) (lf 2214731789) (lf 2214731789)) (node (lf 1499191) (lf 864791188308672564) (lf 1499191) (lf 1499191)) (node (lf 6510321693) (lf 9372062998708729348180) (lf 6510321693) (lf 6510321693)) (node (lf 3309863) (lf 7231817312605183361044) (lf 3309863) (lf 3309863))) (node (node (lf 10537361555) (lf 9150449837458353291292) (lf 10537361555) (lf 10537361555)) (node (lf 17114325175) (lf 8043645207327418089526) (lf 17114325175) (lf 17114325175)) (node (lf 134155788370084) (lf 1103490769484300296) (lf 134155788370084) (lf 134155788370084)) (node (lf 3539291) (lf 7305766427282834440228) (lf 3539291) (lf 3539291))) (node (node (lf 35736342732817) (lf 100061329932328) (lf 35736342732817) (lf 35736342732817)) (node (lf 1035937878814244998) (lf 136352327729216) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 811091) (lf 1103473179177041956) (lf 811091) (lf 811091)) (lf 85771235803164))) (node (node (node (lf 9740205138888510980100) (lf 13422878792) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8633859947400709554314) (lf 864785692227010604) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5839151175) (lf 16643981398) (lf 5839151175) (lf 5839151175)) (node (lf 3449251) (lf 909801898499457032) (lf 3449251) (lf 3449251))) (node (node (lf 7748434236364146507923) (lf 1053965467436007520) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642841255) (lf 13422362676) (lf 105015642841255) (lf 105015642841255)) (node (lf 140202833862875) (lf 1053968763756265558) (lf 140202833862875) (lf 140202833862875)) (node (lf 3391797) (lf 999900282278887444) (lf 3391797) (lf 3391797))) (node (node (lf 10478164982626875818004) (lf 954848888681562140) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 12953526433) (lf 128655075131446) (lf 12953526433) (lf 12953526433)) (node (lf 135255434215590) (lf 1103492968776024076) (lf 135255434215590) (lf 135255434215590)) (node (lf 3342697) (lf 8191210143922015158310) (lf 3342697) (lf 3342697))) (node (node (lf 2886000675) (lf 1008916274136809512) (lf 2886000675) (lf 2886000675)) (node (lf 13490512009) (lf 8486484164185122619456) (lf 13490512009) (lf 13490512009)) (node (lf 958565) (lf 134701315375142) (lf 958565) (lf 958565)) (lf 100064618266664)))) (node (node (node (node (lf 1335429) (lf 136348770959400) (lf 1335429) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 1144030862041055272) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7449862223) (lf 139651399532616) (lf 7449862223) (lf 7449862223)) (node (lf 17114783975) (lf 16442572904) (lf 17114783975) (lf 17114783975))) (node (node (lf 9887652990688889487364) (lf 14630871130) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 4228243495) (lf 8265096202707324796972) (lf 4228243495) (lf 4228243495)) (node (lf 1549304248285167688) (lf 136355146301546) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 3227925) (lf 828747003226963980) (lf 3227925) (lf 3227925))) (node (node (lf 84023517546408279781031942) (lf 1116978477548240924) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819194011) (lf 1035944469373550644) (lf 12819194011) (lf 12819194011)) (node (lf 123709958095008) (lf 8486529217773582450784) (lf 123709958095008) (lf 123709958095008)) (node (lf 3195205) (lf 6272613645666841002010) (lf 3195205) (lf 3195205))) (node (node (lf 8117414157133615939732) (lf 9371999917527620468764) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 55531042021381) (lf 8486484158687564480566) (lf 55531042021381) (lf 55531042021381)) (node (lf 61030076801099) (lf 1103472078725873686) (lf 61030076801099) (lf 61030076801099)) (node (lf 3473785) (lf 7305793463174249873470) (lf 3473785) (lf 3473785)))) (node (node (node (lf 4630585349) (lf 9060401204) (lf 4630585349) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 1035953265466703912) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5704933395) (lf 8412697192288196706376) (lf 5704933395) (lf 5704933395)) (node (lf 893021) (lf 675614717875765256) (lf 893021) (lf 893021))) (node (node (lf 81605370723245044590002182) (lf 116557292945492) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3557187619) (lf 9371927868729675431980) (lf 3557187619) (lf 3557187619)) (node (lf 122610245066907) (lf 8412724220483030745172) (lf 122610245066907) (lf 122610245066907)) (node (lf 3490077) (lf 828755799320117260) (lf 3490077) (lf 3490077))) (node (node (lf 828750302433935496) (lf 1116978477548339228) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 11732696719070564040734) (lf 1117015860944044084) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 8634112179769926238370) (lf 134701181263908) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3490133) (lf 828753601907441700) (lf 3490133) (lf 3490133))) (node (node (lf 10805829783) (lf 109955995041832) (lf 10805829783) (lf 10805829783)) (node (lf 1026937276696404100) (lf 109964048269376) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 69826438324271) (lf 134700510019610) (lf 69826438324271) (lf 69826438324271)) (lf 3506559))) (node (node (node (lf 7231862348606289805445) (lf 100064886964278) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10994466657705893576714) (lf 1035922479140732972) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6241820741) (lf 119860995244116) (lf 6241820741) (lf 6241820741)) (node (lf 17114579134) (lf 765686710423339016) (lf 17114579134) (lf 17114579134))) (node (node (lf 1812111379) (lf 139647037456470) (lf 1812111379) (lf 1812111379)) (node (lf 11437512784544503578662) (lf 981884780365135924) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14832853149) (lf 1053962166686400598) (lf 14832853149) (lf 14832853149)) (node (lf 3522857) (lf 6051252713483388846100) (lf 3522857) (lf 3522857))) (node (node (lf 120407194820755) (lf 8412616103305648078876) (lf 120407194820755) (lf 120407194820755)) (node (lf 140200551833759) (lf 109963377180726) (lf 140200551833759) (lf 140200551833759)) (node (lf 57731273482279) (lf 134699302109192) (lf 57731273482279) (lf 57731273482279)) (node (lf 3514795) (lf 909817291662245924) (lf 3514795) (lf 3514795))) (node (node (lf 10625756950164884652048) (lf 1035927976698888232) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 4899528773) (lf 8265096213702441074752) (lf 4899528773) (lf 4899528773)) (node (lf 2023669) (lf 1103489671851704356) (lf 2023669) (lf 2023669)) (lf 1026906483658555403))) (node (node (node (lf 13490004101) (lf 1026930675263766600) (lf 13490004101) (lf 13490004101)) (node (lf 1351139264859291684) (lf 7822320301741961707564) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 5839052823) (lf 126458467762266) (lf 5839052823) (lf 5839052823)) (node (lf 3227913) (lf 5682263784414951669772) (lf 3227913) (lf 3227913))) (node (node (lf 46732801187861) (lf 1144037459110920203) (lf 46732801187861) (lf 46732801187861)) (node (lf 7010591510958326464662) (lf 1008916274136809524) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 140202699612367) (lf 1144042956669141078) (lf 140202699612367) (lf 140202699612367)) (node (lf 3522869) (lf 8191075027137100775446) (lf 3522869) (lf 3522869))) (node (node (lf 88521223397525) (lf 9150539909450900865052) (lf 88521223397525) (lf 88521223397525)) (node (lf 5033730115) (lf 8043735279319965663286) (lf 5033730115) (lf 5033730115)) (node (lf 1108012517094375590) (lf 1103464382010146836) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3457387) (lf 7453376409769309945894) (lf 3457387) (lf 3457387))) (node (node (lf 15235063971) (lf 1144024264971190312) (lf 15235063971) (lf 15235063971)) (node (lf 12175256455500754599946) (lf 8412724209487914467392) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2007269) (lf 134702926594110) (lf 2007269) (lf 2007269)) (lf 1105960))))))
set_option maxRecDepth 524288 in
private def p32770 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x426631b90988cab18cc32a501981224062317c5fd0c5d3f5e0388fd68817024c20540ab811a02aa2abc5ff0aad091e0378246881b024c206424b80de092a124c06f04910936037824c84ef024413b446f8c0211ba1eac07107a904a6036812881530234054455b8bfe156a2acc5ff0ab111d6300847488e31804238446d8c0211b2239c60108e518b62fe862c9f8b023c7e24165811e05921ebc07107ad0f6603883d8a19b186c3154ff5871a3fd20eec1dd00e9432e04380df02d20532864c53b006d3bae14186ef8df606763c586ee83370674323819a9d6b3ad40b581691d213ad675a816d1dd5426e0d9806705b6426a7f8c51b1fe10f6e03883da8e1341a438450c78386142a385c7590e151abe3d186aea18b037408b50c380660ef2860c08f03921a6285fc033003a0fe41dd50bd81d600da85dc2171f9942e60df80d2a14f00d41de4cf983f208aa367c12301ed12ae2b0847f144e33bc2c78cf8810301ac0278080894f12ac2538fce8d4f035c36746a18846034a34cc42501a5027e34c809e8d2b1e1c35040bf80c602fc03186950f2a1a9c8538116a16f1c9c33d50b58d621ca2207c093081d413614c904ca1671ca439ac7a50e6942c604882a501a51a4603180bf0d221e8c33d8079000a08ba833c0bf20ce0462395c0bf0d221a543d187950cf61cac03b8007078910460498410a15f01bc15380d2a15b109428646d785b61b5a855c6171f9d103e210840ea15300e404f433f8c9e0cfa853c2d7048d19ae031866aa14b1a4405f422f845e08ea3c7c7ab0f1e1772838c063049e00f403a505980c600fc1f780768b8f193c2e346d780c61a0c3ac86d70472004400290588d07018c34186ab20e1428e83486b28e431e5439047318e1a1cc234cc699017d42860fd82248d271a4c05f41dda10a0772830c1f920c1427e03180d5013601dc84ec67f0d15426e0718116a133133c22084eb095d42362758d24a09301bc824425f8112097a373c5f521190f4e0388423070a0f4a347c6e70eb21a3a84bc2910571028e0468291014542561538246a12718a4848c6410f321eac3d4508f8df61b763c586dca0930a9c824508d8c0a18a2845c7b90e9f1eac3a7479b8f3a1e6a34bc697017d1cee3d5873a8cab183c2778654a11316047e647b58f6e1ed481f469d8d3a1e9433e505b88763f3a371c261017e416c37146e18f461b82843c1f70ad208fa369c7950da54216363867f8f2a19fa841c065017e419c08f50818126103a83fc5fb059e40f431440a7811a029a344c7a50d113f3e2ee86411f9e1e3233cc6790ca941f62fa8679207d028e02a80a2a0eb1e94371506580ce41d2367c1a902d602fc04e86998d221e8c3434675811a012c05146718e6202fc33a86988ccb1b3c36b86650ce219ec3979064a0f71a5405f466b817e1a4434a86650cd619ec3959065a0ca01e283cc7950e5541de36b87590e5d41d60fb823aa0e70e0c24283cca0e301d40018116a0df024c836c42101a541ae83380bea0d31e5435350678d4e1e5434a5065800e0f1a351c7a30d45418e032803d01b201d4825c0bf209619ea830c2af00de0bac12346b58f0e1ad2361c7270d85029604680a4a0ab4154367505f8362045a82ec7a30d9d1ac63d286b08e4f1e8c393505b8f4a1a4a354c6a90f0e1b5282cc11700ea415e35190558f4619ea829c7a50d39414633886d6a09f1ee43bdc7ab0ef508be36b80bf0ce21a5a113c227003e08ba826c1f70471412e3d18690a09307e41235047804200d41124fdd80a23f72822c60d0ca619e63da86790f4f1e9c3205043840608142f950418bfa0c44316503f8c0a40ba81ec7990def1eac37b46778f3619dc81dc71306c940e630e85fd061e18b23aec0d10a15145e32085170eba1ea281bcff7006d40d63088654a0671c3c380c7b70e011d763d5875ca06307641b3502f8c661952816c491155d1be637c83670cee1c4a815c7b50f6e1bd2814c2d11ff319047fc86f8a04f0af411a82de8f231e442ee473d8f3a1cf23a6c74d0f6e1ada812c6190cb5408e3db874c8c5717f431547438f6e1d0a810c323064a0b2c13b453f8a7e17ca80fc79d0df1407615a80d28a7f00c4019853ea0370ccc3245019855609da2aac5ff0aa9405e308833905bd405600e8033076d404e0fe81fb064d40461918327012207ec1568276a01f0d1c1914fe5871a3f92806c093084e0e34208500b940231a42c78c62a0130cb41935007839a1412802c3310c91400e03883d2a0031cb47ffc7870d513ff606280cb006d3fee32087651ff31e743d64ff783fa07fc2f94ff580e2109c1e94ff380e218ac30d83da9fe310940e185048c5f186c3174fef8066044a7f6c0c703dd18c62fe86309fd717f430c862c9fd303340f74fe780d602027f2c093084e102a7f1c51d0c913f8628c86489fb3024c1c38fd89fbf108c283c07107e60e141ea45038a0e033c2814fdd80d60fe40404fdb80d6108c1fb83d49fb310842054fd788460fdc1e94fd58c820d943d487ab0e213f4e2568fd18c821d347e7c7b70f4d3f362fa86290a963f2e3cc87638f561d8a7e4c4cf095d10b621680d29f8f1edc3da4fc581ea05927e1c44b089a00da7e0c4cf0c6e13ac22084ac978b3f04248849317893f065e1849b17d53efe7df8b6109362e3a7dfc49109262d8a7dec23504ad) (ReplayFast.packedGroup 6 0x473614f81bb20f5472e0298289014d47263068652a38f070406951c58386034a8e1c2a50b5609da3dac7b50f2d3f2e7e58628a38314942a7511fa372034c0478326a117447c1e24f15a11612ba2d9c40b0b650b967898f150ac63c1a16ec2dd0b9e0b928dfc4a907fd46f62d08400a3770aa415c50a5808e42928dcc091055a034a8dbc46309391a761f684630d3a01da8dac0dd01c639fa34ec69d020546ce3888366a0cf019483350a3836205348518118a363017401b51af8a6e46b631185f2a35710742b083c6a35307140788128a0d706ac835811ca34f169419b825d0641469680f8712a3470d041628320a3431ee4293878ea33f148c2a5519d8eda1d828cdc4e30a3d46662708648a32f138423651958c3a18b28c9c3370ca946462f68554a31f0cdc1bc518d855a0d828c5c44908d94626360817aa30f17f41dfc3350c910ed61da8021077d46161c383b6a30718ac8c0c5e70aad45fe15e86ff059d45f639f87a8a2f71374224846ea28b16d48a251798bb2152225ac4f1096945de2248472a2eb0eb423a5173857a0ce417051718f1a1de42d3516f8bda155c2aa805d07120eda8b6c26f201145ae29785aaa2d317943245167866e0c8a8b2c4df22c1458e1cc846ca2c3056c262515f875a15528aec4ed0961456e2998531006d450e26b9142a2b3112426151578566034a8aac1d30a3d454e1968648a27b134489e5151821a11ba8a7c0ff02f5453619b8366a29709bc2d6514984de0c828a3c3470cb545160458089227d450e0438085228307640bc513f8a4a169a89ec43b096544ee033872f20f2414483d800d047544e604584190ebd44de00e8224a26b015c052513380b208aa898c38307d244be1e390b700f144b60e18698a257019424287a52002047a894c04100ca035c89387930d461a1a893c16f013544962ff822a8d2f14d42d5433d8d2e1c2c19e512389c60692890c03f07c60f1c88fd0b700ed447604784fb09ee034c0128164897f12fc7e2511b836e0b6c08b468f853207dc347511980ae029a864c53d2191445e212850aa22b093c826509b89ca19221c8c391071e17ca82ad055047508e616d909b0d5208e2889cfef076d0dd61ba8648a22311f408c437185520dc415c510f89d6077a838c1f320e2415411c510d8dde09fa885cff905a5442603681cb01a50dce1b98648a20f14bc2aa50f586c20cbc87a5105899e1ce285cc06d2171440e86e8076a203148c2a750ff81a210d287ecfe3086943ee28d81eea1f3014c05250ed80aa43b287bc36121eb0b1419350f3866a0a521a2c34501a543c615490ef839e1a62876c291014d43ae1be83c485fb03a409442f985fa0be42f950e988560f62873c52f0b61439634f868aa1c70e14870c42b2005437e357814ea1bb19f4344809ca1b7108c80150d9859e1bdc3888364a1af046486acfff0cd9434e2118434832f065c324419983320292868c0350771433e2fe8648a18b0464351869aa153121408f50a588c6040a84fc6950cd9421e0138224a0fb19cc37a507788460f6a839c04b0149418e7fd854e8d1f026c3478260a06b19047f9c71906cd064e0c981950c913fbe1c583890be53f2603a905720bd1ede38086f48f67014c0c680a4860f413436a8fff20bd0bfe17f85eb060d1ec683b83c6817f01bc05f45c7883e171a04fc085013d08be033822e8cf318cc33c47af80b63fba332c0690cc91eb60d590628f5701a484347a5882e41ca3d1c63320f91e76042909e8f2b17f47f9479383564312350c0710d411e4604290a88f17016411247898c6640d203cc06300f101d6031807480f7018c03d407780c601da03ec06300f9169e31a85a68b4b18d42d245a38c6a168a25ac637096912c631b84b0895b18dc256454d8bee15322a7c5f70a9d0536043814c8473019c11c4261811209820a7c087029d05460438150879301a41e443c780d20f1a04dc085013510060458400878b01a41e243cd80d20f321e5c069079508fe033823e8477019c11d423d80ce08f208fc065023d046603281188237019408d411d80ca047208bc065022d0ffe04583fe813b021404e42d38bf60b4a168c5fb05a10b562fd82d488cf17e423342cf8bf60b3a132c08904c9100e04584028c5317d431446518c661942259c637096512be31b84ae8f0f18dc7e446538c66194a131c08904c515462fb85508a9317dc2a4454b8bee152a3c1c79d0f211dc63ce87708e0b1e7438247658f3a1d923bfc7ab0f251bae3d586ea8d731eac35c46698f2a19a23a4c7950e911a7e3ca869e8ebf1e8c85246638f46198a399c7a30f051c6e3d187328e331c6c38c46ff8e361bfa379c71b0de51b7e38d86de8d831c6c36047558ebe1d5239fc75f0e7d1afe3af86be8ef31e2c3bf47738f161dca3b3c78b0ecd19ce3db86728eef1edc3bc476d8f6e1db2386c70d0eed1d6e386875a8e4b1c3439247598eb21e223bac7590ee91b363ac86cc888f1e1c223474b8f0e1d2a364c7870d91199e3d286668e3f1e9438f46cb8f4a1b2a320c7b30c811ea63d886408f271ea4320478d8f5e190239cc7ad0c8117763c985dc8ce71e342ee44478e72111a00bc673002d19be33780168cdb19b400b46698cd2005a333c667002d198e331801683bb036403181dca09b019c826505f81c6019482f50cb8352432a84ac06f2129)) (q (ReplayFast.packedGroup 6 0x39aa1b5c07100d60dac1e68e3507ca38e21e6c36b07ce01c4718436b86d601c471b83cd250938de274807100da01ac71b81390a3e399471d8e4908fa144c4694e6580d611ec1f288d30a26392a71bc07100d6398c1f28e669c5f0fb41f88fac9c5b0f9c455c3ed1c1d0f3627483dd0272147c932436b879a0f9c1b54855853241921b5ce371c5a0f34455851b00da01ac0a383cd07e238dc71688ab0a3614640388f3b1c2e3994324885506d63e9242ac06d00e23c4c0378f8305b621521b5c36b1c5e49f41894e6581b20b5c0388e1700de3e0c064830b057219241478fb71eba0a84713c24f20e122ae1ee80711f2e0fb49488faa8f6b1ed437343cd9c6e38b4732807100de01ac1e683e51cae15e473a856311550f361ee851900e201ac1e6928d25264a5471483df1c4d4a360358e6d252a38aa1e6c06f00d6396c038806b1ce6021428d806d00d6018471f8e4b08fe06ac06b8e7b054210742b483cc9cdf39cc1ef8e6e879b419c946801307994a5600c91d30c914a4e038806b1aae0f7c6aa4e6d8052006430085ff077539961ee807100d6399473883df1cda4a469488029003211ac1db52918272147a947c15b058a0c8a936c62124d949fe2e782d09c6f49fc16c8e3711f13bee37b91fe9c6f124c4694e2d9c5a01ac0388e351c630fc477d4e2d87ce01ac71b806d1c5a49fc9478e3108fe146c469528f80d601b40e98140a51b1cb483c8fff20f6002c08c527f8a1e49fa945c5250b6a152a438c52d0aad1f9e3f381d910e11a9e04386a6a51344e433d5287853e1b5a2bec6f705a915e62be85e70af14a161f883e71f31439626181649e4b05bc8724eb3a50a3c940b68eb2a50b05bc0b48ea2a50717fc32452818c0a194293fc2d90936123c46e526b8c3e49aa720c38307fd38be06480c706d60d82712c6f7059d388e7118e311c4205ac7174e239c4638940b68e409c4705bc0b48e22a4f7086c2dc8550a1cb02748728102a25f0054002912ea4e30cbc9385279807e01dc905c3a30e3e19f2890c5b92415436626786789f671874186862c9eef0af486c4f178c3649a2788c37d224138f683e82ce85b338f416c4f09a4020b3a71ec62b0fef032c063927885b30b643fb806d00e23c440378f091c7a3c5c2b28253219a2062734c71f07411fde93d831100de01c416c847f1f0238f493d80c9018e0c3c73487f705b63e8c93e83609cd301bc0388f8104a63eca71ec07100da01ac71e847f1ce10b6693d80c9018e49f47bb82d906220c3c1b08e6910b50b6693d927d1eee0b64186880b10b608d486688d885b301b493e88df24f60324063886d05b20c3c1b0885b06723c3a16cc86d24f649f47bb830f1016216c41f824f05b60b6486c4f7791be0324063806f06220c3c436836110b60ce47bb527d8c3218aa93dd27b00da01c40378f971e163dbc23f862b0c36187446c885b046a202a93dc0cb018e18b493cc6190a153eee11f86a9023d39a6036806b1c7a0b6c7344f8b9f763e247c085611f153eee7dd8fb30ac63ed27ddc5650ad23eea93bc3390f1249d61b292738e321f02938c4df02b6067a937c4df0c9149b6037806d06ae0b14184526b80e201bc2be526980e201bc933c52d0af549960658434a3eb19148fa52638b5215d2332c665047549862f685f10415497e13b925d858a496e1968322a4b30df41ef83c4a4af2614248898ea4ab07cc929c2a104754946272846ca49f0084014802f006a3f0c238524d8a6a15d2925c38708154926310865a8e6f10042e287590e6d0cfe2548150837706ec151833ea48f06c4071811ea48b0e542f9524389823f92920c299047d48fe0798128a47b0ff4263523b8f1a1de42d151a38656468a91cc06d00d607b40a052378f321d8c2a4474d8e9a05e291ac32b0c9148ce30f8658a0ef41dc1fd52318bb20b4a917c5250a9148b6310834d0cb948ae2e78628a45307048dc52278a5a15528c2c5570aaa01748c25225899e13b4256522387520ec401b50c3803a430a910c5b9042a0a1290fc33906cd487602b80aaa4371dac36f8256a4333d947b685a11ee5485e11a8f70a42b1ce480f82cea0ab415403c5213843609fa908c6150a4e3f3a907c337241b187c32d520b842a1542772c5230bee3f3a76acee51daa05ac744520989a6227a903c08d00360244016920584560a52901c54b24031d9c37d51ff857a0b428fec10d03454626199808d011e47f2480c0f90345206e76f816b1d05205e48088170b02206a480c5890b1e2402771d1890c813b4e292854a9d5b02447698ead02d605b47714ead9da602340488e8702d23ab28fec4e303d60682458c093012216dc2dc88b0a3f7024c04784dd23f11d0637f8740a3f3112426451f7803600b411251f5a24a0a5278fc78d0ece1522769c08d0122023c74e8f1f02de3b4a8f9c7790b4944c620a9130a3e30a548f7c01b005a08aa458c8b121ce22a28f6c093012216ba8f0c6ff23c1427627684ae8f2300e403b909d0f2147ae4528497112947a60f38378a3cf023404784e323cb07a40d051e38f061eea8f0c7a10c51477e1558201049147761f782550a8a27e28edd05920ae045a8eac2a723a909ee2fd86f70efe09ec16a50458c6616dc2dd9044a3b3081c10485f2a3af17cc1048326a3ab07e412451d3814e0cd405251d186ee0ae28e7c5690795) (ReplayFast.packedGroup 6 0x318c9608c66909b097419683fd109a433c26d92b7258231d42448c8aa56f321c2448c70909b4d5c2fd825d07fa21349608c9f269e123424c8433186d21369ab825d01260ff49a984db25a61084219884d256d4d4e2fd825d269e4c6698c8d22a5a74b4c9a95359858a46ba9abc3fd04ba4d369a68b12a6ab0e34213840ca6a713142f8925aa5a70c7c9695351892232fa9a7c497091a33a49598ce4a69b4b04587534b89be056c9694ff3a07e3fcc3e050f782ca43da9a4cb7f067232f29a3c48d13054d162ff9152a40b00640139204a68718d429285b526833fec2a5523b8c6a14942da923aa67f021c04288ad23be15a474d533d8b26161c51f533b9a0e4ce62488cdea66f024c7e1846d08de0e1c0858036a66b18048a953338c1e13c433c533182121b3a997c0cf06c14cb62e6902ea17b024c236846f070e42f2995c4ef19b54ca61c3846ca64f17d42fb8b44a64b126c2498ce8a647026c446484d909a4c84959809b10fd4c8604d8888909b17d42fd884ca63f10e43c1531d892232a298dc48d19c944fe2da913ea633122467953178b1e292298ac5db059d4c4e30883390ca54c460f080d2a61f0e541c38554841308240fd8556a5a34b443dd530d891a126461b530b892e4c262468ce8a60f0af483e91fea60b0c0c981c1c501e20592980c6f923fd4b1631992c4a5ff1e64314527f8efe1ce43cc901f24fe18a297ec4f119d14bee0ec817ca5f303fc16a517da2fa119a7dac4f11f694bde1aa8302a5eb186c2ba4fb587863ed2979c6f5059d3086248849b18414bc62be8798a5df186432c52eda5b61962975cc2b091e32ba974c4ed0f694b9e02e822aa5cb07648ff92e3a34a0da285dc58f21754b862488b28a5bf008411552dd8cba4b6e2ef8648a1fb43f40a352d986c204e418252d7878615aa96ac60916614b4e26285e322a52d3637f82d0965b2d3432a8b2ca5a31e6c37352cf8c8245c437f85d905a14b366cb8d8f0c9e366a965c2bd0f061df2964c5f50bf22c82963c1bd01a54b163bf87990dcd41ae032906aa2e318d48b84837813620da961c6051f994b062fb92b2a57f07640bb52bd8872216a95dc6190cb930e60758112892b125424b848918714ae60de81eea56f099c0b080d2a56718d42da92b2a56b176c16852b38a4a45c2771c5f901fe3b8a958c49709122cba957c6330c6a2d32956c43924211cde20c87368ce3106c33848d38b02234a90bc589242d473603391cca55703640ef512b837244aa88ec1c9223908e614f82389c5f0f9c717433f836a0cfa8cdc1e92335473e20e91cea38f0aa48e350a381c6428a893c041224d12d622084b4a2bb133c8ae52a98536097a3d5c29d0f551e9603487a48f3b00e43ce528d89ba4a32402c1c9100938ee0208e3aa38316d48e052a786721e2287dc1c321f51e4e0328792a01f0cac80752a580963f9a25fc1c9097d06660298198a5474a7c05352a1a1021034224838708e54586840840d0726458294fc01f00424a7613b80d108194a6e2b48664a533056c94bc4c50be20c9a94ac10d08e54a4e10d8282a52303e416a528d82b638fa942c1f9048d49961628300869b0d3492452538b0a08542dc919ea4830a9c12652398ec61b6a845c031003a08aa395c72b0002003c845523786ee07ba8e8c1f9049544be297855687930df41e450fd85fa0522332d12f0cc943160fb9240a10f0164089506589a213644b4503d89c211ba80cc327050e4042738cb01184a03fc4af4e49873a27c2114c1fb045138fe22484c4924714e401b490f84024062486c90d121e248c10b892a921f084c10a893a921b243448d821b121d38c627183be91b30a9c1244671810e01a423d81b50ce24962469c6070a4648dc314486d90da230e4618491117d21b624b848d11a5216e15e8fce86d715a4929409b86d6026c1f3806d00d60f9471f4805898205923f8c2250ab11f1e40287c701fe1fc21b5c36b01360f9423f80f900de01b472481d31c62147428d923903d221b43e98e7111ba126445f846f0bd217c446c8367066e0c2432e885b0672237a46cc7130f3618a4373860711be48cc46c4e7188fe03e441f80ff117e11bc736c5e90c551b36366821e9cd701b40a24e63837222ae24281188137398c04d88ab06d5390e8388fd8915722ac03880f907ba032c01480191c5e10d487e83b70772147423785ed0aae0a3c72148ab87ba01c473688aa9cc70dac724c0f92079390e00c9086813701c4035836b1cc639c404d4e3b82de38a606b809c813701ac03883dd0052006404d845508c60edc735409b80d601c407c9265013638a400c80a500d601c4036809b1c5203e40a0806b00e2355c0c9409b80d601c40368e3b01ba026c72181b1218a419204dc04100d601c40368e3b01ba0324063802502ca059c081869b0d3e1a8c3458119015e06ac04d8e4904f24742932d17b117d41c68bd83b6a0cb01040b681029f571a7c3594e719f560dac07c8e709e4b010406b8f249ce339c481ec06b00da0502738c06b00e201b471d851b08fa39c27d5c06b00e201b471d847d091e124c16c88f89df313cc3ad86ac9ccb0a8404f4e35865e0592719c6ff05a90dae1b583dd0052006471884e309c20edc0128019022601c40358e331c6a0fb477c4e3387ce0f7c7194e378c5240f41684e3187ba49921e6c3e507d6))) (q (q (ReplayFast.packedGroup 6 0x31a42fe90cf246a2f249c5840d006a00841c98395045a131462e8317063217cc30e8b6b23520ce47808f59090a3d5a49ecc630436149431f86270c0a402c7e6463d899a24f426c89350c7a3ff62ff877d246a267a31ec93d09b225d44b884cd0c7618fc31e83fd12da149490989730bfa433c91a938b081a0e4c1ca84c512ce0c6421c860f0be6187430d894525963ff2909c4d912da1814719c4d9124a086c292938d0c7e3f342c6843312b110162028c67109a1e04202833d109a0ff49aa8e330fe218d458385fb18d61e343bc85a32426468c210840d006a42542bc8c64a42717ec1fe87f10c6a1e343bc85a326aa3194634938b081a0e5497a4e33960e31ac71986270bea318c10d900b268538ce3f886350bea1dfc3cc8aa10c0a18a42c789aa880b0cf449e840512e221343c08e329ffb25d42d1896e9c67213419e893d080a24d449e8ffd1c6547964b6894522c3086c885c2bd059d3ff62fc863526ce1ce43b286410dfe25b4776c21b1296118c8e04e33924a24f626f832f253110164268781109a101449e8b12932b0e4c922493d81fe17e454a939b1926328410d8633125b38cc3204405909a1e04202884d125a24f407f8994933f4e2c20649958bf218d43f8878d0ef2190437f83fd132a168c4a58c95219a32424cac6350fe2190437f8994927b17e431a87f10f1a1de49aa83fd15322a5c2d18a931dda4bd2496c7f1125a18d42fc86410dfe03fc49e82d50932086c2198c16932b325c4a5c21b05a924f607f849705aa086c643492d953218d42fc87f10efe1e643d4873f0c821bfc07f8a910dce0b54168854526dd1fc62da9396880b21342028781a6b61df601a80210fe1168e29385bb0b45101619e935507fa101432384bb064e17ac2f785f9162e15d491d440587fa4d542fc8093162e48ec2bc8421081a42bc1c9816109890cf642683fd04ba4a7494b833d0efa1e02103d29d253e4a8c487809322c20cbc0ad81a101a2033c2028ffd098a068c81082070bd204ac09c81e713291e0631f8c6715122c1c631913f04361e04379827e8efb0cf426684d90efa25c4197815b098a178c324477d87fa097442692a3253a4a5c19e84cd09aa136449e913f0f021bcc3be892d0c7e252c96792131249252e951929f253a133426a84d9125a243c049894b22c20cbc0ad81a101a2033c2028ffd098a068c81082070bd204ac96c4995860a0d824a5d01f09b2249410d846105a924f64b691e5190d24b649a91e516190cf619e884d253a4a5c633825d07fa4b04631433d909a4a7494b825d07fa17e49ca832b067a4b3c959910b133a4e6c49e899f125a26548678633043612ec69e894b22ff45fc320510ba59e442a959d395259e0cf4426929d252e4acc4b852cf89be056c91a85e309894ace12e83fd2566136c26f92c1131f125c4c752b3a46a178c262815b22174b044b6433da72a213494e9297253e09740b38113067a4d74959939b01fe0cac2fc8c9f1926433c25d8d3d152a32845bb821b0c660af488552b384ba0ff431a80ff0bf24acc9cb92ce867b09741fe934d26364e6c07f85f92546243c9aa833d09b64c2a69ec32b058a0d04191433d86c648d42f18d3d1b2636246cb8d61098a1904034841b010a052c18f86c10dfe05dc6c791ff035e035c14f833ca737324c2dc8a94a63709742fc92b3092e4c6c26d939983da147a9cbc5b715214796197815b23c94e56426938b081a00d49c9c2a504ed4e2e06882b8a53b00c4019929ca52f4a7c94b80350fe30e541c387f0a52f10341048ffc909b2134196934b27164a5c9c7d38d12ca135c630538d89aa13644b5538ba6960cb442684cd219e4e3c15b938b18d22f244b2832d099a433c26b8c6118d64d8c2f285ff06420cdc33b938ca7231c641b2538fa69621341fe825d065a1334867938b18ce31a44b2832d099a433c26b8c6118d64d8c2ff8c63227e1df43cd938da0161b9a9c5c32d099a433c26c938992e63b8e2468966909b0cb49a5884d1dc6433c25d8325064e17bc16582c527124bbc15982b706c14e26067840d00420e1c0528295270f15541155385892225da9bfc1d920693b8e7718c671dc6213415b8b0718d22f242fd832d26fa4d8c2f285ff06420cdc31a8c630b6a3f529becc6126eb124462e47698ed21dac37f873f26de0b4a94bc4db25d93b8e42693751dc60cb4159937d09b64d8c94b85e502c20c849c38c9ea6fb4c246954ee3a6ea4d2c42682b71dc6254431a832d12d6136c9b185e50bfe0c849b383370bf2190438c9155a2aa0d9a902c5b517a13b8e31a832d109a0acc049937d09b64d8c94b85e50bfe052c0b08321270a4e1c9b58ee3012a48149bf5387891a1264210843310f2447a9c2cb15270712349c0c49908662bea9bfc42122ad4df69ba8c8d26f712346375379891a2c9a9bbc49712e54dd624b9373891231da980c33926014dc638c81d9065a4534190536f8bb6119a9b6c5b5190d4dae2da8c94a6d3083414a53678b6a25b291dcb0f162216ec91d5365892e2c32426c84d050e155c776c39526b53b7676e8eed02d63a5a9b1c4db22a54d8610b919ea6bf12344c252dd868e4b7432e84bb0bd6403a9aec3fd26994d6e210840ca6af160431445d38dfa1bfc39f86410ba6119a9a9c357269f188432e52d3a56a119a95bc497190d213612e83fd109a) (ReplayFast.packedGroup 6 0x17ec96087a90eaa0cbca16814b21323172a3bc637291e1e9c7e38c67065e1814276867925b20cdc6329227076251dc438539da88a3182960d2c12739524e5bb94918b6e299aa47cc670b6e2a22a46c0a70345522e00f8035076d52268d1890f0c424eaaa43c6370c6a341aa42c3572491520e24b8c8ea02351cc8088556a35b17fc29691aca85f18d4a175481a88a1252a3fcc810b6e2a3284ec43b213951f664585b7151d48ae91582ce90ef026c43b4eeb9dd60b3aa3dc6370c6a32e2a3cc60b0c0e2e12a3bd0a1044a0b2c19054738bde14cc9f7543989aa134468452eb9a1210ec6624c21818250e24b7c6210625008e047802328c912564b7849518424baa611d461064109c6013820b04e2034a4b7cc2312de51ca611cca7198a124c6115475a352051aa39cc4d091633aa5dbc6050c16181c5db547189222beaa37cb3528db1244592546ba10251a621492eea8cf10a4285546586460c940489460a8a3023c0488324909b0d5c3109451064204cc4265463957a4264559546185960b3401b545f811e02340d1545d853e389aa2dc3230bd6451a814c5fb2051516631b87a7204642645e554578c6e18d468c5455899e2dbaa29c6090c162e3aa28c2c506ae18849f88308a89f0d1c32e544d870e1032a25c5ff059614cc2f95449994216dc54c51c98922126c61d51a78a4e16ec8d391c8a88f327c2db8a96a88b1394a21c32f250551062488c6ca82b1394a0a5357821a4d5aa1fd2750ca54eae1a093aaa87b084c167543b979e4c4c5b85439819a073c8105437a6260ce493a53e1866e500a2d3c4cf0c6a1e9c811878d0ef213b48ae92250296175c2e685a70cf209749f05435841a41faa19cff70449500e30e82c5065e500aa18c32f0dda1c4c1b28369066e074c19081a504ba0254140542f8c6618dc68d49018bf61ce43c6901f033a0b4c1418095120150b61628357064550ae1628357064150a6109910aa81b1c441b4417d83b250340be4395872a1552a01c321121e500aa13c4d5099e32e2a12d1a306822132a11c4d712e15086373941f9f9a1e642ec8e24a83b173c784541b843645faa0cc4cf1901505e19b93a8a82b043423a5413862218c28b1d1630a9d5046948917aa81f124463a540d8bf61aec360901f0c82175416852bf89ae4afa61bc491093630daa05c5b911a550262dc93f8a6534ca42075407888212b29edc21b27b54cae276932aa80b133c63e5329862e112426e932926b5500e1879264a8030ce432a53ff8436085c4d853fd9906133c64653fb89da4a9a9fcc21b276d4fde31185390be54fd610d8217136d4fce27884ed19d54fc64878320a7df0c9c19182ad04ed4fb659984cf16714fae10b89b4a66f139499b50f7865a43da9f3c60527cd4fa610d89aea7cf182467153e58bb64f128b8c32504ba45c29f1c14b27c30cdc19253dfa11643da9eec5ef06414f6e39c93c5a03e1d9416993c50a9d4f6607c817aa7af13749eac60124694f4e1c3805b07714f46302860719394f3e7fa8578a79b124c67253cb842628d29e4cf0123814f1e2498b26a78b0e6407c8472a78725cc26b8c8ca783321c26b896ca77f03e48bd53bd979e135c4a853bb961a135c49a53b989ba112402e805908e540fe81f91678296459a9dbc5fb22fd4ed619c8fd4a73b4e7462f53b38b6a318a9d8c5fd058a18742f953afa03e442a9d6cb7f099e2e029d5c30b24c94ea633b8628a7434e8466053a7858a0ca29d2c3391eed4e8e2da8fcb245d4e862488caaa73f1104657539d899e31829cbc5b90efd4e5621c8ce0a71b086c10b89a6a6f7125c9bd536f83160a529b3c4d118f93fee7fd922ea6bb1d64397535783ce06929a6c5250c6a17e442d8a6a8aff091c2bf531d892e34b2965c6ff25954c6e26884d51a0d4c063b28712a5db134458552dd8b6e1ea296cc5bb0c1a194296bc4f119c94b3e10a8fcca597173c16752c189a2135463d4d0b89a2135468552b3891a33b2951c1d926014a7e24b8ba6a53b177c2f08574862f0c5c20750f782ca43dc1925299857a2de2186c2c523460d0430e830d121e0c0294bc2171371491630d9040a47713bc328514d83a64532844c5230c0e4222909c2bd0c2a19ca59dc4971675479629385bb25ad3ff619b83649eb34c7465f4f01a4020b52719c4911631361e290820d0aad25be24684991861213648792648c7b0b5416885db0b9e119c2a28628880b17f491a4317909a0c5c31e896f080a361c63393531c664bbc6344e338fe248cc6318525151231945b5821b0c2a42226c3c84d062e18f44b78405160d267e30a85f70b02424a4b7c77d133d101642683171b0e1014780897126a6361c919896f25de25ca4b7c96d1eb238cc303896e9eb31fc431a85f90e72407c8f289249e0324d46c3c4df065e4bb2202c3170c7a4d4c42684051e0203fc26c85f919264e6c0b38b77152a47fc10d938b0dfe103432080350066008411681131b0d3c064268317080a4d4c78087f10c6a03fc26c85f90c821bfc32c861923fe2de27abc0ff23fe2dca780c7f10c6a03fc26c85f90c821bfc8ff8a67129624f62468b90880b1014589463d86564b72202d233080a4bbc58a44058fe218d426c85f90efe1e645888b0f067b181c9ab4317909a10142668ffd080a213419e863d18d62c1c5448c67099a4d54631821b127a)) (q (ReplayFast.packedGroup 6 0x16d42fb8c7b266631ba3f8c30d151e0c3410385250c6a17dc5868b7104360af488586f518f61fc46374ba18c2e41f48854b43a8b21ce23f8c4410c2e19ca103d2bd040d169e267941a8b3f086c93a430d9f9e0c3493e864d065e2e849f091d9168617ec2cf8d0f19e2133c9cd90208b3f0cbc3268fcf061a2e849f0927d23b22d0ca56942f20821fc42fd932b065e528c8f4832f0b4e1dfc3dc86510b3e129c63851e98bf62ae42db94b2968752b499593ed14ba2d0c2db831103ce41041bc8b1d066e17e433c51d9a85e33d46898d37159e2d1c5d98441099e16dc2fd82bd242249146994ba19f9e41045d04ba5857a17dca2c843727892e863268fcf252e2e949f092c1174132de10b93e8974332dc9cd8cb70c6617dc186832f0efe1ce43dc901f174213b48ec91e8a0430c34319877f0f7213b48f483370f4e408c84c93e302960244152902097432e848b08aba996f18cc2fb830d065e16d42928739196e169c2538a8b296a2db265bc5b50c6617dc65b490184360af44804ba5a52e3f3c93e864d27c22e94820c4e5208152d610d93ae974b50bc1869349296e17dc65e87390a4a2e94a5a848918f152de67f848919a952d66588b8b0882516615e86170f0532f626a84cf19792e966718ba5197a4c7e15e8617263d4a5e326929727c25162a59c67923b30cdc8ec5459865e4d245858b130c6617dc29285a7094e2c229f0cfcf257b17f495e5297a4fa2c5a820d0410bd2454293ad29714c547a632a87891729476618891e89f9f081c3268fcf280a49f45e88c9726564d246388b0f0c1e17ec33c83370672500c5b94fcf8c9a49f4103927526923f3c26785f7285e0cbc3bf87b923b213b495393e10a4a169c253903916d9129e26787a720461dfc3dc860f0caa4264a5984a6a3b3133c2fb942f0f1a1d9c3d390230c821bfc2fe832f162e31e46508a990436426488591c102962dec1cc82c50c3a50548ec4fcfa85e0cbc5ec84ed099e17dc5ea8bcb0a4a183c220867928b23f3ca59c33702960aec1915275a4fa081c5e69275190952c61cc9414a4eb31b45468b0b09de086ca548b6f28060cdc93a86548b9b13b42678321064e0cdc0a586790b9a1e1a9f1d09927c619529f0cc7516ee4f8432a54af8732153aa56c60f0c222e42a55c21b120152a6953902ba056442a775c21b1dd53b4e10b8ed2840f49f426f815b065e529c2f485f127de0c9c00f890f291a081c6109011061e029c182812b0341475e8eb93ee862f0c5c263420789be056c10384c6a94f137c0ad832f22ca132461094669ff718d47fd54a58de61daaa51c4d5099e32d2769d10b24023b4a91cd23904b5525631b86351a1d47ce3c6852523e5524e7e89098a8e708d42b65449a1321d5496e542788521412a00c21b24294a86264810d254147e6272815b23f14fee885821313f14e761ce8af6a1570af422090aaa6931fc49cd51d9a7de0c9c01891d8a6870e441ed51d9806a114c8ec52fd8bee4d0a97ac55500ba089296ec63525b94af626f9234a343033c21a464da342193458651a18c9a51148d08b06a55b17ac31551a189122c228c7c429210146368298728a08b408c257464da73a504c3264d178c6e18d46404cdda91a068e02b81a28c9b4e7493e864c996f190437f8a8d16de442c1098a048c9b4e74197864d17c7137c8674b9ba4461552326d39d219a0cbc9ce90cf099a2f8ca17864d0bf6511481c90450f522e6c3aa814b196e525468b8cbd174a338c2938615257932de2fd87a90eaa1dfc3dc918d196e463c15e8cdd17ee4ab45f44cdd86724c4c32a85bb19b9463e5cf8b8d09de4b62822d42f0bf65124a3f948f292616dc276843b057a184453a8a9323424a9a65bca9d196e2f749a49044a31b42742768bc9254e2daa5f1c64d17c64e726c3c2eb06412f8ea22832f2072509ca1785fb1b0e1dfc3d48b9b0f721d540a58be31a36426467f4be3a84e2f8c84e8bf91742500466f4d87a85e17eca24947f291e2f54a49843b09da0af430892a70f721bdc3c78d8722152f8e65c8be327f62e1a808c327231a0c8a683c031006a114a326c64d24fa4e72326c32f0c9a4e74a3e8d071a5a18d45cd4d07a8fa19349ce832f0c662e6ea3985fb219e40442ab84cd0576083490a464da73a5114197814b02b6054ca43864d061a51f49608d0718c2052c2fd877f0f72323c97e8b9b0c220c4404790cf25ea060c8c78652a5eb16ec68282b50a5a1a8497a52fd8bf61ea43aa94a29a0f521c2fd8d068c9b056ca43814b273a5114a3e92c125fa318464790390c99528e21d84af287713c4637464d8bf619345f993b5173519362fd87a90eaa1dfc3dc843b227a12bc5b8943b0c9a528a97ec5fb290e4b04a3e8d078f521d546618d071a5a10ec97e54a38b3e216aa4fc4d5160d4e76a4f939ca9431dfc3dc8650a8b70d1ca2d4d3b8c6618d469d549f89be510aa40c42908194e769ce8b15273a5114a40949d892e2c1aa40d44526f34de458d539da73a5202a4dc2bd20515206a409499a6e63232a40d44518d14e769ce9481092e52629c9c1fb27255266a22948109223292a40d4451966123466c539da9024dec9ce54978a5a1562a4ad09918f14bf697e84aea8ef17ac32d539da73a5114a4786370bf64b045448739203e51dc635949516d60af4167821314015256a22948f0c6e) (q (ReplayFast.packedGroup 6 0x129c2488abb062e133c31b924509ca2a2c2da85f704361ce480f876505aa470456ac0f915a917362dc85cc966b10ec596c7990f2e1d3c7e3903f095d2b4e29285b525792aee253890189222c2218bc3171202295e30089af89ca48d2480c317094e1e8c26f82d3294e178c91a45a789224ac458c4317862e4c7ca2084a6862f129c2d383170f47124424b8ca4862f129c197815b06460cdc18b85118922125c54d4317862e135424885150a223fcc5ed43178b72137c0ad86050bee19e427483168b4f1e8c2539245263e51fc2d38abb1556149430490bb135d169e922931f28fe1e8c2d384a7109a1244671484d84361394197942b021a213412e81a5012a11d49498eeb07321bb42ec92ce8f47081c4808ad3040e51bc25387a30922295a3d1c32f02b60c9c12e8323066e137c2dc949f0c9618cc2fb877f0f1a1e8c3dc877909d22cb491e913e95a7169c922931f290a2cda54ecad3092e2a72569c63304362b4c26a93ad17ba1444a544ad38b724fe424b8b7e8b4f2fec2538ad30c0a18cc2d384e5263e2d2c2dc8b3526761494a2a8465843616e42fb8465086e2e922d3cbfb15a6192c2538bb90b4e2a742468aaa8b4f18cc2dc8b3509aa12442d34bfb840e2404569864b040e51bc5dcc32f02b6137c8088c21062d2e9610d82bd059e1bec3b3916295a72b4c92284a7263e51fc5d0cba10c762a3497584e50436043499d8525174a10dc2ed847307323c248e04ba58bee11945b74ba1966a2d2e2488aaa966b124499d8b8d0c6a4fe2569d245040e240698f946e8b9b17dc10d87390eca407c16a82cf01f21764a5784728b4b086c15e8ba0894f16942678637094a336427282071a1e17dc1978901094e1ce43d3902315a613b42e6825d166a052ca318787043610dc2eb93e4966b17dc31b877f0f720cbc1918337266640bc55985cf29552b4e10385a512020cbc25384cf0c6e33646878ad30296081c26786371a1e17dc3d39023213252146804ad5873211d2569c4e50bee0cbca16832715aa097432086f3252602548fe44a7899e18dc68785f716962984597852525ba1d547e09099094e052ca168b4e92031694103907d15a6052c4804ad3899e18dc2528d0f0bee2cd4569821b156611048ec4b359a1e175c29291e919f92b4e2678637094a343c2fb8739275e3f3a480c2070b4a41f4267863719b2139468785f7065e0c9c12e89010a4a2cd410d8a7121562aca480cd0f15a624045dc4b35a0fa133c31b8cd909ca081c68785f70e72407c59a910b14e12cd61979299295516965fd8cd9040e343c98f9457157a3464670852520422cd410d84ef174a2e8c8d1825d121e4eac3118d150b76169496c4ba58a4a13942fb8ba527fa1ce2810c20719b24c7c55e8d0f065e4c2468e821b068e52241908ba3057a44325fdc20719b22fec0ad8b35157a086c086902097f72fec66c82071a1e17dc197832323ae0cdc67084ef0c1e4ff433c4bfba51a2fea984ccd9040e4c7c59a4bfb97f6081c984815b290a3472984ccd9040e0cbca1691d71a392fee66c84e5040e343c9b9815b166a515c55e8d1917f62e8c67093090a4a2e94a18537399b2081c197832323ae0cdc59a8bfb17464c247bb531f82b6475a984ccb716694a360868cd8a3af0cbc191860108924a34a53865723ad4bae304860b17194b3e3b2854ea043081c68c8abd17f6343c27294310eca408295ec58f259d4a5e2c789b8a4eb0d841578578a48b33641699215892e31aa66cc20719b23232908c2bd0c221e0a886c25d221a0b3a83ec2071629416e16985f1294d3366103937319b1413e37587109a1f16e42da8ad28b4b413c2d24cd9840e31a2169c2d319b233ae3268c8699b3336432682d3092e318a66cc2d3040e1934666864d040e4c62662d0f124652d0e2c0858f146d0b4e662832f05a6516c0ad907d290e52242fb8b4328a633ac6748b27171e33642da8525057a134482d4ceb85a6522483e832f28b6056c662848d1687521c2fb82070c9a34ac6758b3f25d650e45d693490a4a2d0a662c32f05a6516c0ad907d290e52242fb82071986331454f8ca719662e0429294530882343c58d51e9a8ae17dc8ec8525292634628ecc7390f5251643aa90991745169e2fb8a9b16fa169c6524aa5899e4852169d07d040e2a9416991d9290a4c2431a85b523d2118410d848d1559118622f8461279147a62fb8739091a407c5569161171d476683e8b0c85a7081c6958ac719d62cfc10d82d3290a2eb2169c4390a4a16d431a85f7057a185c169885a954b330c6628bdf153e2c6c6538aa50a4a086c3048fcd0b023304906833706ae3ddc5c0507d8c9a4d2483e849720fa13542fb820723b2515c58a8739203e1d942448cfd1dda2aca8ecc207193e081c83e8b15065e056ca1684d50bee18d42928739203e476410d8ab3263e29c28ecc207065e056ca16910b16f141f6103937518d12a962dc85b51549410612e827e9f9f2ee45388b9728922e8a3a0c74108cd0c36a2d94a6840f0c343268c87061a081c6454e3d858a4fc49324d0f8436119615e8e3c85a7149431a85f7087219cc3b086f5238211941694d0b9a16331a3f8c60f088213c478a902e840f081c186927d0fe2500c19b8c8f1a1e2c349608fcf151e31bc10d860f09e240bc3dc8763204352c48e04fcf840e0c3463d4d0f991e) (ReplayFast.packedGroup 6 0x1f9c30c82d9119e177c06480250032044c26e915305711f9e45088970fcd25be2d3886c8fcf23b42f488a112de4f243f3496f91da01b403593db1fda051c4b788dd1142032c063807100da4e6c2858eff08fe3ce29edc5e9279323742d388caa78b056c9d7c32f06450dae20e81f306d54eb61fe85aa91db23b49d5c8a1112f124444b539f81fe47fa476d4131169233e45088ed09de13b4467539b921613bc46e4d0fa626343c80b519da33a15ba9cbc32d22914e568a5826f27b94dd61d6918a91f30eb491348cb90da232c24488f89743137c5d0522f8b6a48ba893c0d7224d056626f8158a31713748c553278bf64c9a42dc5fb10b5171e15185c686d715a43d8836aa6e706ac81f534da3d2081a99dc63904f709eca0653338bee4e5a158c2b101a54c7e662920ca637016c1db531589f61962986c351069e034a984c08f0126132297ac2ef0be543d62f485eb01ed008e197808f0122030406190f500454bb629883ab0aa94bae6808c5b0916335a695cd2b0ab54b76358867ca5a310ec23352cf89d2147a964c42108694af6311857aa56714cc1108556a51b51149464e619ece093c730528da51a510a950c5330aad4a6601b815728c94a560ab86cf820e1b3a946c4e3092945560e09010978713a48aa4bc19782123424c8bc2a5034bb458352459fce050291ec10d22f547f62ff91e9865e32ca8ecc4ed151d475e0478091064d470663484d5191923f647e8c8ea0b7024c82d5173839e0c8a8b1c4d51791330e06182b882b3056466151518a16131a89fc2a50b593bb6297855720fa3bb289bc0cd0571447e81590a1a14214bc83e510d8bde07f497a50bb806244da83ec05d0aa9416e1c38036a08b002c3af503f81ba0462815c52f0b5940861c9840a9a1317b42ac4ce1a7e633842778d088df31be41674ff38bf64b227e7c2af04913f0618483129f2f18448b94f55a902132265dc2d3272a32ea7a7d10b0f6e45ca7a4c5eb24d2518278ac6231dd617ca39bc5a10e6d3c2610982569ddb14bc2d890a10aad3bae1638eea959307340a34abf8246050255acac9157e13ac55a4eeb859200da696c425086934ae1db85310aad23f626a8c6a82ab05540f0819e91db23f447684eb11bd349e2728fc3006e042c2374d19824a050268ac5f10601288627784ed14411cae034872a9a1f1c143dd4d0b89c6433a076c0ed01de17ca535c60514d533ae187830099c740ac9894cd9846a405a66ac3c31f2d331e51d82351a4d330e22884c4997b14bc8a54cb389c619221a2d2d125010d0e1a18344994b0064014806b00e20ef41fd44658c16119253fca7f093212345404a7f9536124c53f4c29a61a30a42498cac97832f042498bda984310ec2688a9e97f746a40a04be98b1e26fa5dcc21b28412e860ad84c896ff3d247aa85a11e9d2d2e218911e967b13446334b3785520d82570c35724192b16319863519a92aee19c8364956f10ec21c8be8955b1eec9894aa58dfe4c5254fd0450f4d2a76a52828494d7183c3088b969473183c27884411e2a194247ac32f06b6054c19145a58bee1692326c3590cb5144627d865e85a710ec9cf420785a6081c67544a789aa318a18bc49119b5081e103864d05a60c362488c70840f1934169820719290b4e10383170be20aec16582cd058a0c342888b3d1a562b145d5821b059e1bfc3d082d309ca182c47b88f50c521634237846d094e312a169c30d062e144459e8ac50b720b145d582d3198634b431993f920b64c6a288c3170be2169c51c8cd905a60c3418b82c50a2229ac6858a9d1696086c2688a9e953b181429285b508c22ee2535c5b5153a2a7c5358ab70c1610ec9a64a9d8b6a18d45bf93f9170128e666c830d062e0b1452d8ae10c162aea186c3170be20c342d3c4e522a10c361868cd9092e319a288d05b062d129e08883a7006d0c362538317058a0aec2f885a7061a2a742888ba509ca14942da8635155a133c975846509222e32288ca9d062e169c2f8830d094e0aec28885b50c6a17dc10d8aa50f45169e2d384e51472129c29285b50c6a0c5c16282bb0be22a745d084cf174a2ab62fb93da953b240425345a79472129c18b82c505a6169c5568cbd099e2a72556c5a7094e0c5c15d85110b6a18d42fb94008b4f129c10385a694730c5c82d85f102b6529c8b284ff09be4a82186c32f02b60c32253c4a7040e2a5a253d07d062e17c466c82bb0436139416786fb0ece47041cc9294862f0c5c2538c8a909b50742a544a7966e213430284a70b6a149485d8317140d213659b84a7062e16d4292884d155a182485d89b0909b0c5c64784a7166e14942da863514720c5c272884d28a611945b849238a6e248a59bc317040e323251cc4a7062e2cdc562821b0b7233641698d2d0c0a50842c78a3896ff16d431a85f716fd2ee685d8a1496ff1ce480f87651dd92d2e6598ab70436118259bc2d30a4a16d466c84a7062e2cdc30290bb142a12345114b37a566331a55dcad3138d2ac62788b2c894f2c3418bc32f094e0c5c2678abb09222cdc5bf84ed1562181431b85f70b722d2a5bfcb37094e124455d8317099e18dc9228ab10b724fe42dc8cff109a2e5259bc4a715760c5c267832f166e13b45bf8ba589222a2a5bfc6050b6a18dc2fb8b4b843619e439c87a9066e407c3aa8323059e052c2ed84ae966f))))) (q (q (q (ReplayFast.packedGroup 6 0x244047832d064942d61958324867f1e9485a833ea95f163c10b92f10dcd529e21b85d7295e3ee2a0cc33325053b4e2da8ed2969b48bc9d1876b0b9e2d329e5c32d05120aa419381c701a54e0631f922b8b1e529a8a4c32d21ce09ac61150e7806e058ca324e25a832322a5f8c0910126439a54dc26f065a27d6052829481f70b0407d82d092df135c3bf4675851219d21bbc5e50c8a475a0f0c37713ea07847044377a70217f42f187d312de23720f0ca9b06ee4e040e989f50bfa18048a481e1195e32fc5ed83690e221c4c37b879b245507869c0914915360ddc0e989f50bfe17f423181e1092e33cc5f88a29042e0da438888d58ec620fe71285d90a9907869c08a9b29aa4f2c41f88d503c210bc7e051498bfa18048a48b18a9ab4e04a6854d38c86191491b945f1f83177c2f285fd238e0ddc8578fc0a9a317f43008494a97b333410b8a1ca7034e0454d81e9297a534424c80ff08662572a68c60118b9533e30591e122154ffe1898e08a70317f43008b1927022cba9e5ca9b13ea04cc7045149a5622c9a52dc9c71672085452d4dd3a7fe4f2c5604a9b953617f46e9849718ed374e54d8c6f0bfa31dc24c8433182132b62ec82ce953703e46e98141029227d430094d129a62df42ff85e50c8a17f430082ed195e32a465f94cf196221345dc85b51536452465654d38c022c62a68c601163217f43008caf13ea182c31487990dee32fc88554cf85da49226e9c9f51ba6118c7ee8e109ba732fc4fa8dd31bce27d40408e09026a36bc9b986a50e3e3f741fb8e11117e385aa66c7270e8d32fe2ff8601140252fc10b8ca8963717fc3008cbf142a085c58d54cb82b634f29aed35d079542de85b939aa993424419e54ad8b7252b2a63c1eb0a3d531613791a29c771a2471d498f8bfe17f44c78996a98706dc81f54bd8bfa52f2582c5fd0c0230ac58280ff12c53fee2da8ffaa983190c0f281cf0a3d52fe3008b06a97b2cbc2fe8601195e03fc4c454bb8bfa18040698ca790da23725dac5fd0c022e145da849708662ea24c7c5ff0c02263c4bd49f58bfa23b46538a290932125c4fa94b98866288a653cca70bfa31da653c5ff0932125c2c78ce5086630ca476c5fd0c0223b465749bf937e03fc488498387ee4a92476c5ff0c0232a42c78a12917f011c476483f8c02260c59380ff194d1f4e30088bf0fa603fc41f4e1588fe11f470a54738c460c22847c61528e53c268478f08a96f0af430a8235287a15b43b6c76d0de952d60758804a9671804a58c33521350e4e1c984bd082152b610d884ca95709ac80450d1803e4342a53c217109945ce0e49172a94b187c2bb54a3806a00b4013801f065e308a899c1f922654cc622482c502c64cc25dcc6050b722ee29f6c60109ba1922977d2ef21e2409294dc4db09c60592939c4e527d9482e02580a69f63016c2364f218a6a16b2757cfb11e423aba7dcc4e508e53ec60b78eae9d3705bc0b48e9a847b0a7c11e4d158bd234527c3c41d25353e1601f837f24163dfe06a80789e53108c1ec4f23a4e6487a77ec5f909b21dfa774cee91f0a3ebc2b48fb89dd33ba47bf85611f0d3ba62b285631f613ac62b285691df93a86750816d02d23ac2750cea102de3c8a76cced91d1d3b467688e849dcf436c770c0211fcd3b5e76b816b1dcd3b66774816b1db13b46768816b1dc13abe75781691d3d3c860b68f20968b05bc0b68f28936f29044e6821b136d2b8e1098215168929365268ae3042629b2526c217042a2932a49c03d00ed52260718118a8df14bca37547f81c6053aa37d13f0d31518e19981a0a8b310a49255455894a05921c5c38b0771514e1958378a89b11fc24e544987e60f4aa22c03900ed510e305860916c15106210944ca8730ff42615431803a50c2a0dc05d006e0eaca0d4e9d8112021c74e543180660ee29c3c04f270d0aae10082ab048d332668f8cc9092e34c2a15c427071a0f6aa10c3f71fcd44ee2b192550db21c342cb400fa2760f1c0078015045d4d769ae85c4a7fb019403382e2a1ab0b8c9fe806521a9110e8348669088640faa0fc4db09ee1312a0ec4f50842130a426d41d0b962132a0ed41f0c511ede54587b7152e26a42c4858f0b262a4c5488a7d244e0eb42468a88a837017411647b7935218c43db830f14cd1ede3db927d15311ede3158a53057a18c42f3861b1526161411a8a910aae08341888a75202e1edc885540380ba15dc1218224a803181c2dd8650a7fb0b7c17181b70231478e8f1902ea7f310a420553f18a6a15da9f6cfc308d91ef63b987bca7d3134c3bf53e580ba416a8f9c5f723e54f8e036946501e200da7a7c6111e9d4f862548f2a9f3315a42b18f98a7bb09cc1338206a0db06f4047906ca7b70dfc024866ca5bb00ec06f816901b2053c96e8076a79306e423e903ea757106c92c41058d4a414c08250ef80d643ba9cdc41507060f12854c3f321c53fb606f81a9029d3ce61f691029dff144c0d792aa9df703c4402469d80761a7271fc1b102310db61b68648921706e485448ed86fa0f7c23183a091bf108405280210815233e26e8e3e8fef14d48a547e7a75622843fb88cf09de1f9a467c0c90c5623723fbc0c9119e1fdc46f48cf8c56242a44bcefb0f711fde24888a08fcf0b6445a40c98fce186416c88cf0bd21fdc8b288ed00da01ac7f6814111da) (ReplayFast.packedGroup 6 0x1ad62ff86012185198e1dd802500560acc0188cbf01d217fc8458ddb01d636e46d591c71b8e03646d28087007a018c06d80331a4619ec34086a30cc61ad4731837f02d6380c7028d6f07b640341448f208d6b06c47ff86b50d920464887814e9b5736942ef85e5060637fc1238ded049e07cc11c4d5991a201da691c8d1292532fe1dd8073004a00ac1598b1b01a617942f1812101ee06f40a04b1b8bfa180421784310929289e2ca81e0937f367c23f8de08b2b17f43008595137e12242488b20937f16542fe89bf163516562ff85fd0b2a2c6c2468d23042e28ea2cac5ff0bfa1804244849129790dae2ff8ddb1c02382c6d28e031bda0df423f856906d62cac10b8cee87770eec15b82b30b29258623f847b1b5922066d58d931c2a07822cac01d1fce17fc8458025005600c42f085df0c020fdc85f8433085e15d40698249034e04842ca8e111b52383c6ef8def0eea11fc1288a268b2b177c2f085750bfe422c06d85951bce367c6f0877508fe31ca2cac5e10bbe15d4024859511ce387c6d78e171bea0b5c032811706fa07cc2b48fff115a19b22cac5450b2a1dd63ba85630aca38623bacdf70ac237c22cac5ff0bfa180466443bb856e00742ff908b01b600cc01886010566352c61382d7024635144688d5d1abe25846a481ab022e1aac8288775077610cc1de8d550a8a16541248d4d0ac6094492a45959aba17fc300855d0b2a4adc9a88cbe8777036c15b801d184e048c6a282d7056623444b08d490356045c7ff8d5d00ca17fc8458d4b006617842ef85fd0c020eec6aa85451602314c4fc8881041e16249ed8c511ab23fd42ba49619aba309c2ff908b1a96007401985fd0c0225841dd8d550a8a314c722cc25091a30ca4b0c123004a00ac2ef85e5085e471c988830302722582613c5fd062635424f9c12101ed26fe2468b3e92c317942f188f1037e06f407b48f1886607ba46dc9bf13e5234647888db11a238441f28e0e91a30f744684903a3be475414a48db91b623c41ee890307a63552481c3f111e20f742ff8601076a3842478c3ed11e123de20f87ac91e30fac6ae88db11d30f7c70b48e78bfa4ffa471c035004247d246dc3dd1dcd23462ff86010769232600983c4918f23147a98f71049e399a462c8c504a6094472648c59e7e095472a48c1a48222561558f209117309c4b080ff160521be80481c70641218e0f2851e90974434113484584a2094c7294817902e3cc41298e44902f09541288e468a1314248a880d2901f15146124809937a4e344f54803a2e6142a3fac0511fcd1fbe8c283b48fc712dca2c459d81861f8c2ce827905711f6e00d802d29d91676a7787db0fc6167425287ef0fea030c060802f0056006c048886f0fa23dfa3fac08d01220cb49b480c301825394a6a833706c21f444258f7710c51fbe00d802d044a1fba3f1c2b729de006c0168ed921ed1f6e767858910051f5e296861f1e3615d23e8c52d2466187ca7185748f9317d47ea463d81fe18f22cec59d0f921f5c3e8801b0056044c26f808f011a0cbc0d047d18b3a1f5c76787d10fb647bc91388e70b12203a3edc8c1005e125c471843326351f4676787d1003600ac2ce87d7022643cc2ff8bf126991f5e8fd889e8b3b16743e4c89f1d9e47ec8f58093011e136c28d84c68b3b167476787c90fa323942c7880e8f9316744228ecf0f922344249849110f6229447147c9811a023c0cd87db17e223a43eb88c08b3b167441d808d011e066c76787d10f922fc48fd8ecf0fc63b7440488c88fc70adc00d802d01fe53b43f147d781fe3b723e4c7f50f911f468fd87d1091a1f5a3e4cecf17e20234047819b23f61f243f180ff1dba202624688da8fc73b3c4048589118d1f2676787c90b121f8a3facecf17e20234047819b0c4e006c01688710fea08943e7808d011e3b7475794e506251fd676791fb1192125c47884990866222a2cec08d011e066c76794f123f63b3c2ce87f501fe23123fac7f51d9d1676767859d0feb1fd4424459d902e3ad4756808d011e066c8fd88951d9e167447b88c5918a163c40448f78c6a17d477e87a90e721e6439f901f091a18f446b481d8126024404783250652191c2f884c8902f3b3c04888171e42240c2c7881c8feb163c3fa48f3a4121f3a44ac7cf09b22252478cecf012223dc5f88f2111e216044794eb5812602340478eb51db63c9c0b78ea4a9e31f842c787c89dbb3b6c756808d011e168476e4edb812602340478eb51db553761d69191232d2296270917490630adc87b82070bde5372417c8a5099e227a3f7cecf0fde163c2c4882f10e220c2a77cecf1152163c40150f3811a02448794817902e3b3aa76c22510e13c8e79192a6a9c742a49135151818a0304049808f22a14dfe046802b0036023c0898139034143de19591d69eff008c87b4f1b818a00bc21990028b3317ac2f78574807300e42cc8f7f0e1a1a1276fc4d726fd3b3ea7188b89037206c7674ea99d523c6c0b68edea9c740e4a7154eb888212baa74c0d50f21539e16291d69ceb159473a54e58122023c16290089d5705b47554ed9844a17bc2ab4eb39d663b62a71c0c301820244047862b282617ac30c83610651538674185451d19537e26d84c8a74f02440478357274d537604980910b61536e0b581dea9b30314060850aa9af024404790b4a9ab)) (q (ReplayFast.packedGroup 6 0x17f4073831300e603e40a08d1900da087658d83ba829b0adc2fe80e706261b8c144808d0052046c2f28279027204cc0a681e503d2087480486430bca191430085e302ca0c84a0e82eb1f8201c43e387d3049e368423f8df0843b190c2f286450bc6362c6bf821d1b020594190941d05d63f046c48071049e364c23f880a843b07d416b905f0d4a1aac83a90512552087a0a6c0e70bfa0adc099813906260b5c3718289005209e40a68d8b1afe16540fa821d02ce06048518d80843f363c17591151b11087691b81a7038204746c781dd8d4a41d4954414d944e00a2073c6e301ce0a242f2825f01ce1b8c04682b3056e053485c81bf0d690536300811b0dc6039c0a68073028905360c688da81cf00a407382551c11039e6e380d900521b8c1448df903ea00f413c80750cf619f437086af0d96087c10e888b02ce238c07c81851b724aa40d481dd06ca1c4437b82d101ce0532471c0730291222e89a8e010a8a38223cec8d100f51e466db8da31b8a03647e446e391a21914014820d052a046c30082b3056e09e437187910f3a044c02d94e90bfe17f43008d731af609542a291dd142e29042198daa8f3b00f432186450bfa059c0d0879d1ace036403b867b0d021a8c364831f1ae206b40ef8d6f0a1e0c4c09782d71ac6165408e4791812204e4095888b03821e440f48595163652ea3c8c601022600643c8488b8bbe179418182ab1b4a35bc6ff8ded01aa0b6ca2e479183821ad48dc46e391a21914014820d052a018c08d85e505660adc13c86e31ac2021406a879d288a36646cd81670cf609543c88d8321f6365c20f888b1b0206d43af82a30542363c6c481c100de2d2c0f7488b8bbe43ec32c831f25724b3421989fe8f23059c042816b1b020c7c6c781ad05461d7c89c841f1b2a20146cb46e391a21914014820d052a01cc32185fd056e09e437183130f22069468c88d10c8a00a41068295012217842ef860105661a842ba8903111610bc85887c704aa093c6fa488b8bc2177c2ba86011b52222c70f8e170ad237d23c8c0910bc2177c32282b302661e4435085751206238c6d48daf1c2e11fc0f048e38bfe1804219842f194a534a3c8c5e5037a070492d46e39ade38243ce816702de05b43488dc71b7206f4478402991a200a43c8828711c61b8c2f08b050b5a241c9ad8d76920f35f414385e10b5a35ec6b685ff23de177c15985a1197e1a846ba85750ac247544838da9085e0eea65fcd7d0c86177c2f181bd0382070c6b284c50cb635c46bc864f0952346a582c27929d11e4601482791ad20354468879091b7014c08946918bfe18045828e710b1e236a12fc181201100a601482910512376415982790d2223446f4829d04be0a2404685e50c8a32fa014c2910512376404686e30bca1914159827901622344014825f197f21bc350425f9bbe37a46f385e10bbe37842ba837d235632fc394824920ea07c412f4029811a17fc3008057014a0ed41de842f00524c42371c2b3056e1b8c06c80d51b82425c6b34d2380ba0ef23d8c05b02251eae2b28dd68dc7018c2f082b3056e1a443718dc11b96425c143803f11c637142d68dd5053a359c46887ab26b6373c2d08c1a8f5737542ff860104f210bc9ad8ca50776373c0d38419013d1b8e34888d10bc2177c15982b704f21b8c2bb857500de108c1dd87ab1bbe425c0fc91251ae601643ce816f1b211eae0d380630bc200fc3d58289052237642d68de9053a4d546f1928900ed1eae01f80730f5607e4824912500b234623d5c1a700de191413c82951ad20aac03b879d05ae19ec0b586a31b6604948608d9f1bca11f408e47378c9e307a371c8d100c617fc2f085fd05661cdc03791d50492477c6f38de9006a07c46ec85ad0dc60f5c6f085611a451b8e6f4829d011209e4217935b0776378c0d385a108321b8a39bc69111a20acc15b8cbf212e0a1c47187ab0e6e009c00c91248f570f5c6d48e1111ce387c6fa8dfb1c2e0b5c1be841d0f5615a43d84da98bfe17f43ba8d2398ae27ec2c78c508e6f17844688691197e0a1c2d682b70566425c471806304f210bc20683bb034e1cdc7088e1f1af6386c6fa803f0832399239bc5fd0e6e384c6fb8d7d1c3a094c7c28a0b0b02283a39bcd231416094c6f78deb1be60a741bf87369a47018c2b18d6b1bd637cca22829d251132fe6f38de91bae158c1298a0a8d2323442ff85e10bbe180415983b507e615d4348824925ce379c6f48de11bae0a841298f868d2317fc300801f214d198e15082530d210eee2ff864522ae42c404691f0823717fc2fe82b7003a422c1dd8cbf01d203ac33183130272041c16b811b1b3e36cc6e0905f01b23ffc34088d1288a02946b4411b8bfe180486183bb007a0adc2fe866306260b5c65f8107027203ac074801d1b52046c69182551c2136a606c80d5014a359a08dc2b70bfa198c18982d7197e03ac07483bb01b617fc30083ed292619ec3518da90866165408d8daf04aa151450b8a411b57125c51a4da98bfe47741f694930cf61a8c6d7905f1b7d348e6de8fc91b51198e65f80e907760adc33180250056455c6918073028d348e08386b5886207ba331c0cf197e03a46d280eb1b7217fc8458ddb0776009401580310c86178c1598dab039e471c70384c51b8e036435a8e011a46198c33d81f30d4637b482f82d72129) (ReplayFast.packedGroup 6 0x42ba468c031111622021c9c4bd0b660e4a445c1cb0251220623f8e7c90df39f415382491017202c7f383dd06063a0474a82d71fba50847468e8f1d2e0df40a690012355202e153806f1d120bac1738e9500a23a341f58e8b009e525ca70859d061601fc15c931f1d2e31543278e932182496a3e9c06f05f617cc7f780f31f86114a1eac37f080108fe1fb8ee11fb506de1ee83ef07aa0e147464011836e019416d87d320f6420c3698011047d1f4e005800d1f751f1e14b82a705523a1474581f705b608fc35492468f3b3a44a158e8e8cc712143314793a4aa00560408e828027004c00a81190d5208ea3c8c72d0e5e3ffc8288119002208ea371c06b01a50a6e044829b20f51b5e0998e8887230e447eb46cb84a63a5235ac41d1d2d1a461c68fd68d1f3fbc8d8468b9d120bc473e4671865e448a331c1291cf9190e19682948bc7007ca104595a4b23f7474644ab85e23a221ddc07b04a6095474292851d050dae1758e88860f417c73f4303827a3a22000c5630cc600040069054853301f471042918dae39f212fc1351d1108be1b291a5287908762dc8a9883e73abc76a41e197ce300c24b8c0c83bb0cb4437411b97ca255c07f8af481cf00d41028557077900a601480e7023635240f981390266350c6a281e108fe11f46ab8d5b00e207720f9c0291aa2046e15b85fd03e60c4c0738dc70262369408d8d8d00d6078423f847d1c06381c0eec1c303b907ce08d806b01ce177c2f281f3027a04d46c18d9d04be078423f847d061237346e881cf03b907ce08d8d8d01ce371c03581e10262039c6e385df0bca3694181847f08fa07047018e0703bb10ac1dd411b81ce04ec09b8dc681cf00a415b80e705ae309c08d804d025a3f9c2fe83131b4a17fc2f085df07ee239c7058e030aea12aa08dc2b70052039c16b8c270bfa0c4c0e986430c8a09e46c6811b034a35bc893868b20f23f7446888e71c16380434883f71c0605561be91aa82370adc2fe80e705ae0c4c6c68029184e0a449528ddb0866289a073c0e700de074c08d85e10bbe179432286010566077410e81f3028601340898155284243cc2ba890323be092412681850b5a00d4181935b21e236946dc8e0b1c06381470380e32256158470441f380de17842ef82b303e6534421783f7077615d4092824c843b074c10e814683bb039c0e980290236190c2ff86450bfa180415b831305e20bac1178d450282354c9bf91331a960a6430082790512236c6a7818503ea07746a34299805235746a581d30bfe17842ef86450bfa0acc48185750d420a6421983f30b2a0c1c6aa42998c86179432285fd0c0212548b9851e845f039c2f085df0c8a0a641b58903045e15d21b5c13b1fba36446cc85fd0bfe0a449528d8508661654183c54511da4adc679429981ce097e15b85fd06260bc42f085df0c8a0784117857523aa240c9528433144e26fa117cfd7043f0084a1041558bfe33e2073c02904f2039c6a68ded027604d46c48da103c244a423f8d6b130637c2073c0e702aa087603682b70052309c092821c82ab039c09681351b1a074c07382b7025a07cc09a8029056605520f9c06d0c86147c21881cd077505560e986430c8a09e45138ddb212e0a1c0d28d6f1bf2035c0b7912700821a3c4c7868b0da64134862858524724a2a0a6c1ab08fe0472073c8d102aa3f742ef814d00d6039c2f282b3056e2c6c1dd80c1043e07cc18490ef038e22044b0822f03c2035c6b0422f92c207846cd8d911b2e3604150867083e7177c2f0857b11ce07cc6d4421f8bbe17842bd85e5027601341828fe711ce07ce3ba8bb482ab05340148d451aae06ac23f811d0d5a1cc446891cf1abd053607380290c86177c2f286450bfa180415982b704f20534189830902aa35146a091291a864dfc03885e10bbe1a848788d5d0aee357ca608d5b0ac611f40edc51319cd05562ef85e108460fdc2bb8fe700420f520a6c0290bbe179415b8279060a309c6b78da522523634026942081cf00a42ef85e5056e039c0a683051306309a0a6c5e505220a2404680290bbe17f415982b706260c240a686a1038e260c6a28d4f1aba351c1288306829b260c6a540e78bbe17842bd88d10bca0a44144820b00520adc2d680e71fba05341b540e781ce177c2f0857b0bfa352c6a28d4f1abe355c6ae81f304a206ac044841d0ad236a489d89ed148a08bc21981db16850536046811b0c86178432285e300d6012c952813b1fba00dc2178397077602940aa908081cf0a641508dfc8053053406c80e7056e17f4189821f05da0bac16b86e3051200a408d88d1292619ec351905d04be389c150824f209a37f212fc6011b421e4c82f8d891b6a061446d414d81ce0adc2fe8313043e0bac0a682d70dc60a24014803d1b8a370c127904d20ba19ec3ce421f829a0adc2fe80e706260b5c3718289005200f4039811b0c02087c12f814111b6061435a879104aa37ea35ac6e300e617f415b80e7029a00a41448313043e097c0a086010236236c0c282d704f207d436580d90d691b2e6e48d9d03ba36c235ac6e300e617f415b80e7029a00a41448313043e097c0a086010236236c0c282d7007a1ad46d38dbb1f92095470641dd83ba417a35ac02903ea00f413c92a90dca19fc6ac425f85ae04bc1788d831b16363c6c480d90536389a10fc14d056e))) (q (q (ReplayFast.packedGroup 6 0x3a422cbc2011d1e019c73e80db004a00ac00080d3084a1084749912b1d2115ce01888d90296080403390f50b3215d42f680f6840315cc742802b00ce39f410082db1d160aa42cac0010d4115ce08a8200882342bc742436b80ce39f4012802b000243c474590af05b63a12100c42300ce39f406d8201054e0aa41528e971d0a3a2c7438e950ac6431482886ab22350a7e35490c484030094015800101a50456153803111e1019e74b829f054a0a9c7438e8508221b44033855d04022152033c411053e0a9c742806701e239fc2b98087047a0dac349825f1d12388406c8114882303c473f829f054a3a1c1538e8503ee15cc068823d01b600cc83a86b104ca05442cd85a1094a10447484573853e03440788e7f004a00ac0d481b31d02471c745429f804a00ac000829f01a512ae2ae942a853f0a7c74280f101e6109421084cb040239fc2108e91084a3a4c25484231d2e15e474284231d1e15a451842018d9608021c9c00104a61b8c710436b883a10643ce4307a4b609da14fc4ab053d08f674b823d052e00c412382a31d160dac11e429f8062091a14dd12b1cf90a4692d890f065108f674282a11d2d08e632c85e70b55087e36b8e808267188c1218576822b04cc74040bf81b201da003c6d920ba1cc433d83c7000e01ea05ec0bd1d1e3a541f2842500023a542ce8e8f215e3a147588579001e27ea05ecee121c1005600082970dc5003e1288014800b41448624001817e3a140008e2106063a0474a800f04a23a247418081026a0fdc0028e7d1d1e1cb47ff821e801f000471083031d0202fc7428115017a1ab411c8e7d001e087c74783f70f263a5a10fc0bf1d0a053414d8306801f3a540008e21017e3a142b2800f043e3a3a11cc0010403097c71041158db202f639880051d2a000471080bf1d0a3f747f380bd0042003a05ec0011c421cc400280810e1a3a5474694e107d6165a002ce950002388405f8e8507ba0fdc1fc8e8f1d1a15941e4847b08fe0014749400f8aba15947ed8e8e800b073473e40019d2a02fc74282530002036474081bf037a070473e8e7f1d160b6c08a82390d563ffc00290510d0208042ae823c800302f405f8e8504a6069c0008e8f0aca0fa4007829f1d160a6c82b807c80030004748808b017a02fc742825305223a4c1f8807d0cf619fc35191cd1d16072c0e38e7d1cfe11f48da8e3e800302fc74280bd034e3fd41ee8e9704a60a8400040bd817e3a1412980bd1d2d0a4605f8e85034e07340e78e7d250e3a2a05ec0b3017a02fc74281a7083e3a4c0e681cf05223a2a183c2db1d150a6e0d381cb038e073c73e91b511563a4a100c07b07de0fa47468fdf1d1d04560df81bd060e39f205fc201017e38842558114817f0e4c10081bf1d02036403181cd1d26072c74580bf034e01d433f857305563a1c14d841f1d2d15ce25582008727080406680c70182358401e803f1d063a340fc8249048e188c17d81270d1d080605f8e7d1d2e16542b98393040115ce73e80bf034e388410080d90ae604747ff868100fa0fc474a42019d02070474581c31d2606f473f80cd04020924123855d05ae3a5c82f86ab0eb2171a100ce81038206f41018201065115ce23e8e930ae63a522cac1150b2a178c43745958606050c73e811505ae3a04747847f029a1ab4398866b1d26106c2ca466b822a0bcc17382eb019a0724335820123be493492f4115819a091c1558203022a073c335c1c90651045605f82ab019a091c101801f0bc63a3c08a8e7d1fce11fc1818e811d26144ca5c41158396071419440bf822a39f412f80be822b045433580be822b0334123801f017e3f9c1fb8e8f019a091c00f80bf1fce0f740fc8205049a15740d38e9711a210747458e950aea187c23f83cb0e5a3ffc7ee811929c2525c8da811519e919ae40583031d020334124824d05ae178c747847f029a1ab439886b50b2902fe74a8e21019a15cc12a8e931d063a2494282f105d60b5c73e8e8b017e3a040de8e7f20be1aac38581bb1d2d15ce0e681cf038639f405f8e808ae312141e541158c9e04521c9c2d7019a091c155824d03f23a1c7418089053a0e4c47388d11c410e4e16b80cd048e07e4741824d0726178c747847f1fba3a34a4b8e950a8a28921c9ce95017f02fc74b411583923a4a05fce2101b202fc73f81c91d26107c4768e8b034e033406380c100c635841c982551d063a240fc9285022a475416b82f305ce3a3c2b885f301ea1a3c746905923b6411433d43939d26107c1c982d720923a0c3d682ab01123a1a1c9ce8b1d26193c20f80d9034e1a0c3ac85c70aba197c8ea88210f5a3a0a08ac0d9034e0fa4242841b0e560a8c74b40bf91da069c7108087022a3a3c2b0841d07d219ac05f825503f23a0a08ac1d3022a052c0e8808711da033c7108d6111ee00d410281f904023a0c1ed82550ae61eb4821841907263a4247bc0e311da033471080bf08323a4447b838d034e033c0668e21250a0b5c8ed8e8d07e6400a05fc0e3010e069c06680be91db033471080b1053a0a8c7438e8b0402072c0e38e7d1cfe23b447bce83007a09547e488f185ae091a476c3552091239e0e081cf1d0223dc74948d191a2178c74748d1803e3f9c1ee8e97048600c4016855d083a23441e588e7111639f2473c72d1ffe0c0c74081ab023246d40e388e3885e) (ReplayFast.packedGroup 6 0x163499e48e7985e31142778c3c91c73be481f48d186565192455c3f321a5099626082649103016481b486f81ae536a42ac1b12911211602b8387077120660e391b882ab0f840aa480b9cda169a3e3c70505bd1eb627787888f4b09248ea92a08f3b41243c9d4490af11e4627f86588f1307647914759821e0ebc2384749a4a64c041b447378c4250b4162835726091cbe2fa92c48e1b138ca63470ba31651048ac47098a46423a377c4e127311b6630091988daf162c11a8f828dab3f740a046d18bee17e461242af855609341578320841709d410546cb9e02467a35ac2350b0a3de2355d03305bd1aa6305869d8bea424a347c2170cd51a2e3b8908e8cd717ec3c686410ece1bfc33546838b72086c3b186f70cd732b42a54665802215da331d0c90b6119860d581de8c8717bc16482c71735177629186130bb910662c0860720fd003e20c800e8bc728247248a00816712743a387490e4e1b1c1e280bb0166077a2e8c41b0a2611ec1e294cd0939171e394867d078a02cc03b45978842102a2cac0df0d3915c620b91be8a930684029819e88271ce42e88548882303ac0b243d399c234ba1e8c15b24e2472ca3143c7842e0a7c16a43bb953a152a1c9c26f0c850e2e3b186f72462152a1b5c5b523e50cfe2fd8fd486070c0c7c68f63049e39ea181c8451cba09547a342539e86094c72743018d2e3c847f2926285e7049416292f685c317447e642a1a7ce18243058b8d0c060d5c32d429fa402153214dce3506410a660498429238909960e4942684bf45ac1c585aa847b4c54069421f84fa1bbc1674201875a464423841f788822ac20ddcff9285102f619780bc823f0aac7f28578823b0b8423e8788822b163c51140bda2ca2e848b9946680fb073c285407984de16c2033c32f002b180484d40138c6e17e461040118bde179c180400f86fe46f2003c491092e2f6a002c3dd1fe9000674a859d00020014742811508463a3c2b08e96800b00042b18e968003003c710800100de3a141298819000201c40378578800316740078e21000a00046b0800704a6095405e8e851d063a24857904903f20bcc178906108260b9c009868f1d1a0fbc0088f111d1d00467458e9708560f4474986610e6d001e74b859d001e388400080111d0a06ec85880d31d0e001c42a905d0cf601f400783f11c4100460338e970b3a003c7108001215e01e474783e9084210947488e93070600443988685002a4124741803d00f500560078e2107060044398868507d21674311801500f501e6153859d0b29019e2ce8001023a3a1408a82a723aa3a0c0338079023d06de821824880f3003c71083e9007a104c0028001226201e4748867b08521c9c74983cb0ae21a2c331411d9d2e16740078e2100020a840dd90b101a63a1c003885520ba19ec0db8e8f083a04720dbc00f1c4206dc007829883770a842ce800f1c420004068841300ce047408fc6a11d1d04761f4866480cf003c7108067002502f60078e2104a6095474291d51d0500560078e21000a3584001803f007a3a34741904903f21a3c16b82fb0535003e74b8e95001e15742b0823f1d1d003e0078e8f083a3a547ee8e8d07c20df41e3872f20a2005405e8e85023a1674035800104be39f416d8e8b055210bc069411d80d600048628e87085e42c205ece95002a167400088e2802b3a540078e8f1fba3a341f0808129c202f4749847b186a525c619400f8846005474a859d000242bc74283f7001d005674a859d0002104474a859d002a01ac00090b11d0e2154368907503ee09942cd85a126aa3a4208ac001215d036e297855880cf036410f40138b3a000403980070d423a3c73e847f1cfa16740008073000e1a8474783e9016602bc05880671d261a64212806f1d0a0e4c2b280130f220f1a033ce7d0b3a000403980070d423a3c1f480b3015e036c033857100de159474240db87d21cb43988fff0d0a047473182d700060eea003ce2101660a9c1528e971d0a3a1c2b1825310aa036c74783e9000d036e71080d91d021b5c73e82a71d0a0aa474582db04a63a5c2b182a51d0e215482e867b0daa3ffc0578117000601ec1ee83ef07a63a32033c0010b3a3a5c35080d31d1e108400883831d2100461f491aa800b00cc1008e8f067e39fc00284130836105474983031d21001608a8e930376165c14f8e8504023a3c0338e7d047a001474b856900220aa4745400581a2165c14f8e85022a3a4c1008e8f00ce39f406d80af06d60a9408f8e971d0e1aac2b480048b2f0804747806711010a7e153829e8ae710a4181c4c108150a7e08a8e930377009401580010d3104560dd8e850062045415385970aba092208ac1bb022a3a120ddc0671cfa0a7c16d81bb1d150a7e1008e8f1d2e15a414f8596837706ec74082011d1e3a5c2b4829f067e39fc0338e7d047a036c00e80250056000418f8e8701120c0c06c80d31c4210bc7f3430383721214833429f84023a3c0338e7d01b60a941548e871d160b6c14f890a83773a5c1008e8f00ce39f406d830305523a2c16d81bb0e12242a181c3031c4208047478e970ad2019c73e81b9090a0cfc73f823d004a41b474886cb0f221e9219fce97067e080474785731d0a15a40338e7d054a3a1c23f87c6867f080474785731d0a15a40338e7d01b60094015800101a610942108e93067e)) (q (ReplayFast.packedGroup 6 0x8e600c91ed047216ac87885e70cb521de2c489f890db0064310924921e2196225ec5e9097a196206dc32d1b59009e0138633183d02ae055921d00aa036a434c5f117411ffe8b784c28b67123461d4027a4fa009a16cc4891821009e16c8635004e30a462c402785b2125401385b30fcf179c14d45b3804e136c27b865f0b5a0a6c18a92da85b30b648bd802689ff13a438542d9a4fa0b6227dc01921910b66013810f05b20c4600c84dd089213dca0f829b144e42f42f383110e150b6627f8019004e47ec16c8d6f09ba112427d84c9063616c227dc019004e47ec16c8d6f09f513fe9f6802689f71024601831184ea16b216cc63500da316214dc4f70cb1009e31b8027187a49f46218491185d009e16c85e70bd618dc31a8c41004e0334068835904e616cc019829a804f18dc31a8c4105b2179c8a5802705710b663269315003218dc43d865b06b6034a037c53b27f1009e1a3865b0032009c03784f70c6e18d462084fb09fa0d1ca6b85eb1ada09cc069406f8c6e01bc31a8c410197009c8a385eb0bce403c064c2650b55031e1a3920c80df0064013850109fe0d1ca6b901c80db30dc625406b81fe2562013c3470cbd009631b8fd28033009400c8311004a006403682d909d21f9c1a392ba80331ffc43b8db50032009c26e8878804f00946da87e70192032c0638505289d0066037806b0032009c43f88690456231a434c86d075a21a42ad487f90da18041b9802490f3232c653486d916a36d443648698032009c11280250662006401391250c91214e31b869c906f38c4053406d804a01b403581ed028d205e26d86488ffb13748bb47c58c5617a481e4345902e3ccc725824f1e6d0c0e197928e813712942054071894a053a030cfa91ef615947d3402590a60184219802480c349b43f34025804a214c187809b26461ff441b80610136085c43f820d10d201bc036855710e217bc2f3888506121624303941680c300944298837061e4c8c04d87fd05ae0064013888d110a16246a186070f321e7c3b186f70ee60b3c2ec82bf058249b4447806100e208941a2856b060615b21a2c5bb197a2222181c09b24da223c442932300da15a41a28879090a3c62038c07100de01ac7ae8f450ad20c0a030c09b0ffa162441b87c500e201bc036806b00c20064013887f045635347ae8e511e8a3c0c01f837d068a199c352890a911b026c038806f0c464af4934853510fe4c842c7938125f9214e461809b1142223441b87fd1b6e214c10b918310fd214e04d88c310a62284446883710d24e946d94db78136214c41b82bd0ffa21a400c8027041a08ac8858f170dea22143808cd91b6749f44474d919b223c3a6a3c2bd1a8d36a629183c69a3302bc03b48dda0ae2152461c025062618ac21980c891433464012c025114236d446180c700da01ac6d48147021a07ba450c6311169009622a8025092e2284036806b1b650096318845500da01ac46e8147004a07a44654db39b66051a1a2c5690aca0d126dac43310ed36ce0f480249b6317c42288daf84ea0c9a0d1c05b034536b68b4916c9b5711247e24d319b5636b4698859118ad36b62c5858518a536ae4fe8a410b0629126d4c06b1cd5369e2e982d10baa176c8be4da58b0a3ef26d1c4e508e936863fa84749b3f14cc0fc855694ab125c52a4d9b809a3f9a52dcdd314b5206e6cd881a9b3b023c9634d9b9d5205bc0b48e988fa70b1488942fb85f6362c3e94d99810a022c75244bd897a10a48104d97865a0c826c4c1f91b1223626cac5f70bf23332613c609184d364e27084749b2311f423f8fa29b1f118c2e84d8d980611c25eec44117b90e9623180470749362e2f9845188a2113c01b4d899fba07e4027822b0a5a4e1a62ac5ed18a936169c489649b07123424b8a229b0303bc8d6822a9aff3cf479d85691e6d35f61e18eb284db14f413685ac9af717ec26c80ff12590a6e14d83289af3058c22880f69aef11f442a4d75983231941ce8c909a9b148c10b8d4c9ae74b5c6924d7189da13ac61d4d6f8a7614f46014d6d868e35ae19583209ad318cc9db459f8b3e273c6b3c215042e298a6b2cf9d1f323dc26b1cc6909b225ca598cb31091a2c8a6b0ceeb25e9357e23f939a9ab7174c1684d59963642cc9cd4d1b9a364acc91143bb8b7208541dd4d5788f611f47864d558bd617bc2bb4d53992a16e454b4d518b721eda6a7c35d241935362c2854c8d571834276902e86cf1aac1b34d498bee3fea6a3c60b1c6d35162fa927e9a87181c2c486289a830c4c0a14897912e4a9a68dcd1b0aa933e601980210225009600c802500d633e268dd15b0446156a5cdd2b31735331666286c69a33189c1894cf982260512662d06910a932fe80a87b0994b074c9674c5581ee248a622d215191d24ee59c893b03b22bc2613c60b0c0a2e62612ca6b0c2e2ef2610cce11a39300e084810f006d21be0d4886e8e1713743854be783524b725f2c60f2475260e3198982920f241c9064bb589b2453a5c6c4d722812c6e20a8e40960b14646964831a31220c257ac53529492ac606a9444953b11ec9d54a3182d23fb2011c02f0045289e26e915893ff021474e4271859609c24dfc5fb2069263e19792988ba717e42e949838bf648424b0c5b92525241e9358cc48047006c01148f78656516a478c4d121390b1e16393f691db) (q (ReplayFast.packedGroup 6 0x199633288ec90f321e44fc84910a6f14dc51a4c5586664d5a148c291110b21e444249f9944a162467749c59ae6340a476ca430b1234ca442cc910b12282243cc5810b1e282a332c5810b1e291a29bc5891a3d0bce476887911da37ec4fc429185220c2c311834105e60adc29b86648eb3050c6cd81468ccb0cac71e45758b3a2d8a29bc59d110a2d8a1dcc5ed09850e4626a8a0685ef32dc4e2429185220ee417b8e0485db0504176814885ef199409281c10c02188c2ce853705ee0bac0a38143072201fc08489230ae914de2ce85770af217b429c853707e63632332c59d0552381a148c3b91c0a19940928e0d0486188c2ce82910b3215d42f685370eb2300c491815d18a90a461dc8e050cca10cc0928e0d0486188c2ce83cf07ee0fcc6018141282a36348c592b90be20c041484e0d8c4616742bb8d550bda0c243ac812312451996311859d1c0e09142bb85791aaa19942f68309025e0fcc2384e0b8c02267c6e746658c461992703c42f01a538161dc811588660452701ca130922285208ac62720164adc2468497022937e61a9835501a5353e94b8ace98a726f42c78af090f7072426443b98772353c313887b18a50ee66fc83b90c4615d486d844b070a465a1dcc4e10bda14dc6ff83b9232d37e66fc8df69c0300a489b48b5916a305a6ffcfb108dd37f69a4877e9bf3164c2c68499142d37de43d8c169bbf4ca42614d4f893616349e64d37839e034a216cd4f085932968a6927098a30b141a093051a7910b6700842c987f0d04a294c3589b6147c27c842c98630e9c6014c2f89b213444c54c2d86ae0c0a5f4c24325792d960858036960718cc31a8d36960312445124afd8696034a570c32d27290a160b98284950f37d44ac48a19142303a542c2bd286919e681a8ca50cf12a0e270851e8b6716cc61649fb91ce13b42788c3093ef0b6460f495f89da43624aec4ed1e45230e15593ce910f25744ad4885a49a109c34b487d858a07340e48291061121de981830885b349f416c40c98cb6197c2f585e701920c8a16ccc1d10ee0d3443b82d9065621f41a3920d118624444af80671be6009c2fa87390f360cf4442888692bf21dc16c88c31222019c6f9832b10fa0d1c2fa8027150a1ce480f8b0124924fec5b2491186561b62461c2b710ed221e2fa802729922d9a442c0271606502454347918c4248b43c8850116c521de60e8bbf10ee21f419688839186305a43ec2d90db2305c46186d1116921de43b88830bea0b6443e88851222221c915895f09ae27da4afd22b0bea009c4af8edf066e48344fd495f804e2a0ca048ae09223009c2c086071bbe223e26b869c910b0b640338dfc90fb17d430080272966454c26686410efe1c643cc833d1bfa21f42488c35206121f643e888515c1221e0138aff1bfe2c0a441c877111d21fe2728c2e90ef0b6443b860109c2454c6f1831110fe48ac48888831bea138470088870c3e48343268357047a16746fb488789c238043009153004e2a1c44385cd0bd2380a441c0270b02181c6fc869c90ff009c57d8afd126618242698be90d3921de16c860109c2454c4418311187e378c4af84d310fe380443b8c510c3e380e326823c9c0313f44314de3865e378a6ffd20f1dbd37f6499922b122130d69078c349bf71624628474d8e9a12ca232c52508c937e61888df49bef009ca21869c862345ec087831090ff009c43f869c9beb134c6094df392b2135c60a4df189fa19726f7c3991b4537ae2fd8fd08a2f13ac28b4de3821a13940f481a52232368a6efcaff295a2a0a6d2d47115fd312662484911869314e4478c52988f4e04347488f911e311a36fc34729ae0ad436f45118a222d8a4aec963091a257236fc70d09fa1a6231ec6090d390b6616c8c0e85f70854929876b0dbe369216cc63d05b2305200cc01905f536c600c8db09b3b00646ce4d8b8032362a228c01908a1315600c8c549b1b00646c6488180322202601c0191805346e00c8d1a91a300644684d61803235825cdc0191735206600c88188cc7006433146438032190a14cc0190531248e00c8922847b006411e4dd9803241ba6eac01927c9374e00c93ca9ba300648a44dcf80323c526e6c01921cd372e00c915a8a1300642844dc980324bba6e3c01928dd371600c941a9b8700649394c238032308a158c0190561370600c930c931f00644c74dbf80324c426dec01920b50d0e00c83429a4f00646934b4b80322d2a6ddc0191dd536e600c94609b6f0064a324db580324cda6d9c019244536b600c92289adf00648584ca7803246e2625c019238d310e00c9156988300648964c3d803243c2619c01921812d8e00c901c81a70064069442d803210b201bc019006d267e00c8fc2910b009c4cf888495c32d8c5708c488da3452c13785ef0bce16bc80482650cb118f693e8c1d1866305c3688027114230f43bf87390f32407c39e89590c7a2bda61ec8b5118630ee4468c3784de452c03785e70cb130ce00c832f23ce47a42f285df11ea193411e4c2f865e1922465c5b911952e8627b9352921713ec8a548cb843635ea461c5b914f922d62da8c1a914313644ac488f892230ca446c4f705361f9c32f85e90b5a0c7ca0f4889842e148c15e921325e522164838c4890ff1824619469980321a62037c5af00de16b243dc58f13e121e62c7858113f5) (ReplayFast.packedGroup 6 0x182461242e18b920b82073c1f901cd38fe2f58e3e986347ec61847d78fae241a6ccc0871b3136562fa8d94823b183c08e444381ca110a209c5f708253a1e31991e287a3137c1e84dd3811a374a6e6c0431e7109c601682708f4b0a9c3d2436b8c6a0daa2eec5f70bb90b8631c82e081cf007c073481d903a3732742c5fb24253a0ea2893e29ba34cfc4ff4dc7a9aa37425f8cbf11b8d308ea288c229d0324d42698b0a8aeb15d424b93849cff50146434e3f8be238fca0f4e7d80be1a722d9c5b3092612646584bdd92aa134c5fa4bdb97ba2f6a738c97109a63202735d4231915392e4cf85a687230e445004b819c0625b25becb7d1c962e025bec49709222df2733d02d158139968328d8509a6317a4e3d49d138d35566aa89129c2b133c4b54d5589a628125cdc93509b22c1a442c97109b2319a3cec63317350bae0a480e9028d045661e865880bf1e7408a82eb00be22121e7c3ad0ab5080e6dc89f3006d031e1d7805908e9017e063879d085e045400c859d0566310c70a8203079e51241fb8d5503ba0914144826b00be267c6c6405f821e017a4e2d32b1389394e02c819a84070aac123820303b9393e59c8497163939363058607175d392e2468b8e9b130fdc6c48578822b1e7421781149b6f05846cd424598860a1c0ee41158f3a0454122415d865a00cc00e8c231b6e099c0ae80d2822b0454438879d018e167468d8033003a3d247254e339c664de2725c32d1886057480c42458866091208ac1150f39392699484c69c2b16642bc82ab03b92d562488b549c1f3b4474d8eab1e3937769b38c6288cb11946314d79a56e3d625c9c607172523b66d9855490f317fc9a644a7894e321a063c79d086623b4063879d10f2457c1d682010a661e2c2ad4d5b8c6a4c745624c5399a2125c6944b3b96762c7a4fcc2cd1af123b606382448a6f27e431388ed0a6d2d0e7ee855a8a6f2d0c29b4b03a93e2c3256ecb7109aa2daa063c79d0866081c0634a1b928a135c5b8498792ea1364635491d979213644a8463b940e135c489446589b225b2063c79d0b3a031c47c8907244e21c41cc820d08ca10cc9c745d39402136448944658f6e11942e9863b0f932c1c2468b088c7717d415e94290dfe407c48e848d0c761f244c3491da91e2b14320463b81fe12346ad85b718e9174e00c85d315b6123456e45d3928a2dac07f82d50ba616dc5bb44658032274c4e085f522161bfc80f863b08ca24743e4c6350b6e1ce231dd48f143618d4320446581fe174c230c5b71419031e06384611352163c54844618f3a11842c784332781118670a8a09141a2704266863b043611942308a00818f4d243db86270032031c18982270bea383c581858f1bba2c4c62986350f920cdc19c920d168d3776a1482130dfe37743204b039412006406386270626383c11389c12812086c6ee40c78f3a383c2fa8b030b1e031c39c901f285210cc9708b389c8f2c742468b2896071e7421989c3018e5024580cb011469270e4e384911385031e0638b029c1f00644e9858f16e52c0e3198635262e2c0a6fbc1d906d11dde3d387b90eee469a5c9c6090c162e4a3cecdf70f3a16244f8479d9bee1e7460c4df79c1e1e763ce8df69c83138491a4e1d94fa16dc60d4df79c3a37da71fc4f7063a197271ec6011c6b13848a94e2789c2388630090049c3b164c70e4e1f837a147a70ec4931405386e2698b6e9c33126c2498c6e9c2b00644e949f382ba27ca705d0bb02c9380e2698c7c8f3b21c491380190f39360e37a8701202d36062498499195108f6655862106be08f2660c33525052cae3048607165521b62ce886c99570d749244133875604ca63fc4e32035168e2d184e928712fae06883da973718d45244a239b06380a099c52d0766382a00cc1330866006250acc0320790ec62698c7e8697188c91388710a5a500a183c3ad28290a4618581e7187d04ce00c829102660bae1d68e14826704cc122c307048a12441754307892e1234673858914450c1609d907685d733042c48a14848b32ac2c48a12824b04941aa82fe82670064148852d048a489c3118871060e10bc2ce81331b7e0bac6d98b9b04123c8410342eb820e2afa122c623048a15da099c29100320d2c913862310e20c1c1d8852d0b3a190c0998b9b25660c146c082ea860f0fd46c4926685d70a44296859d173617fc91383b10752373c07a8abf1fd2188c148859d0c8617fc296922707624acc6c5862306024acc296857705d60c1c6cb4bdf800e2fac2468bde860b048c31183051b1236040a24133852200644389227076214b4099822492f351f424b948e8aeb4d1c4bc434ba44e0ec421788710b3a190c15b8575044a0d2c0928d9f28e5385e8d081ee9c2b4bb42ce85550bda14cc6c640198032383c4f88e138b123062707c5930b0e282a706c5ef221a155a3d7c4eb1a510e16040814485cf14cc60140198c4e0a44946922710e2017429686230b3a006497685770486382a00cc05d0a5a188c2ff859d29160edc8b7838524ce36248d687af00320b9c0a24df1819e07ba1afc62106be37c20d2c4e10c0204340f48da3065e454c88c81a49c0b16d464c4c31a2f630c48c54ca5994a0c0a6fdc3a71a4d366e22884ca97df30042488bee999328bc2c48d0c91db125c4768cc893f316042c78b43092e2862476c589142d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9dc7074e1b86420d84707c321038e0c9a6fec3e51f3d03de0af80f69b832b2487e4da582b6137c227840909913686068932e8ac3158c2b08f74872f17a42f383968f8f184432987c70f75360631994a09163318c2dc8a88905322c44144d7198f22db419c8bca9ab7135c63d4d138bee4d02670c6331ab530be8468d12984310a42d743d399c20f4c61084eb1a012fee3cf86dd185e095a40dc81b1c450f3671783cd17f530be6178b5e820b0374082903e91871a5c4618f209a8314cc2ac4d099b82197a40dc81b049e383a2b2cd090ac615947cd4d099ed615847b94cd399a6395c2b08e5c99fb16b42d7809309f50dbe15a836f04ee35aa669c5631ce930be11a8c18984f3e5478582db1edd27ee6148cfd19a6122c62c48e793f6239c6b88c4e8b4339dc72f85a11cf52fee7178e6e97df3edc7d785a11f212f867cd8f730aca3e725efc6db04b52f762468499182125264a48c6c952b24942698a8c9293134c4b34923985e32d4269897a850b18fc1b482130509239665484d913091f868fd87e109a62392443c60918dd111e2248447070e132242fc4d312d51fee8d789231b9d0e06303860518a5043e8c580f9073245e471b4007800e2ddc087800716da12345b542118d3a309c3e88b92821f1fec5ee800704220e043138e8b23160c44613805f0c521e6437b917b0756112408491fb021e00dca25862501f221c410682d5110d1fee00387fb2922217a3fdcbdd042217fc71a42118422001c5b94211952a2f74003805f0ff6084424c843316bd1fee31387fb17be180c3048c270536386c4a44bdfa7460e648c58e8a97bb001c5edcb7109222db257dd29f17052a560038a9510bf017c42f85f50c6a1ce43cd8c270c51217e2fa86350e721e6c31486091726217c4834a958b6a2dca003c0071626017c3058afb0c521e6437b8a952852001c50644138c521e643cd876308252bee0038afb17ba182c02f86290f321bdc5ed8b1297bb38f400385d697b725c49cf8c668baf503c64544678bae119a57dc00715f6189c3fd8b1998ea12346334afba6f6001ca598c6695f30244046829495db10cc946497789262a2a41dc83b033d2296667848d19e920ee9058bfa905f47ec41740e181c212642498b1881c32bec2468af8800f0384003883b0f92221ea6e8952907725544438da50402457c084810f1076372a443c49b278d115e31389770926221a070c0e100be001c22b8aed0866017ca67820d10e2182c31487990dee1e7c3b988a5273e3b8a070c05f000e115c576860b0c521e6437b91ff01f2189c0704aed8c1618a43cc86f723fe03e4a67820d15da15d49cf937c95db2bb41d68d0908e12bb670c8c110922305222bc60b00be18a43cc86f723fe533c10682bd000e1e5c31a845710f12ade24d849319cd115e19a94b32542115c290c4e32505115e438860b0c4e17d42ab85210626288c46c8673242e115c9d048a598ca303c62e88a50a4e3a4a4adc97712fa0f0c4ad48a598ca08d450040e1914a0c4c07040179b96155a003c05f000e005c723860b0c6a16d49d18ab708be1a7255bcb1909262be42198955a6ca38ca00bc60b0c521e6437b8627002e47fc6bc80f91a82318c9cf935e9263360472247fb821a350228ac10d065a475c74b8c02800f182c003805f0c521e6437b86350bea1fec28a8955156e06944988dfc8a2b182c02f86290f421c643cc86f70c6a2bb47338b010b6e0da4a1486a90a2a2ce2576c6350c1616d429293a31f9a005c354839914b6133c8c5946c8ff7180471a87fa956f03e474847fb80be52cc3fd495580be005c219895395ee124c5844931a2f62e023fdc30d002e4eec3fd430d861a321a3fdc6350b6a1aa2182ce3f0be503862708da11261001e003805f060a038430586290f321bdc4a98bc912aa1fec576495592a612345e44953a9ba2efc2498bca923b2adc5ed40e181c2001c02f860b0c521e6437b891d15e225549cf8be0923b16d431a891d0d5124c681e8149028a11340f2812881c30c14003805f0c1618a43cc84e10bea038407c917b08ea0e649d18bdd12a5038630586290f321bdc31a85f501c247fc2da93a312621dfc1cc84d323162bba5e2c6351d110c161828bc492a718d4902877e860b017c74c830517bd1fee9cf8952860b0eb410088f9079e457c08792ed060a04248e88dcb1ee22fbc11a87fa9d33001c02f93bd0c6a182c5e885b50d393a5e165826b064e07742084381865e0e02003c0071d2e03e4305805f0c521e6437b91ff15d53a5e3138d4189c607a46a091a9033e066c28f81cd23a60074094438189c607a40869175033e368c8d483b32489001e5e780070c16017c5e2838125fd111e2248f55119d0e06a0a83990ec648bc1838bd084232e0c56d938113a903ee30586350d3903868ff8af0802f182c31487990dee47fca6780450f2e1c0415e93fd0ef618d42fa85b50a4a45149d1821101c23bf4354878f01f6134c1c0866d002e111c39284930741038602286290f321dec31a85f50a4a45149d182110f1e03841c0909f21493a5610b910a9d270f0c2b7410b8222042c6e54af3846a2bca748d1ff161d3a3e9c68809042a293a746c39928153a2e70d89449d1316dc4b74e1584d649826e6ce1512d134c606a8dcc82bb00ac0ae49f3859a27ca43ec35510f90bce1798d30984b) (ReplayFast.packedGroup 6 0x1bdc53289b295432a8400b8bb69b7b480493d4d8d8ba63962550caa11a822a8400b8d87968e2ecc6de8ace9acf182c8f04d41953252b458b4afba95a2c8a550c911002e1b9c3cc876315422bec5dc912108662c069ce8b0695f71b9c3cc86f715f52a8637387990dee2a4467089c694cb1b9c3cc863314ca26d49994a658dce1e6437b84650e5e22c44b68f57161d26d69c08b9a93672a8452e892b273e29b21c5c0170c4e0e2c532866505e6295c2198d41136618ec3198b010b02272ca0489de936726cc2c089b49a83005c2c785891921299600b8a65176f2edc67fc9b9148652b44e74bb794122cee4d48bb9138129965db80171676391c5328d6721122d24a568ad094cb2d1c5d98a65159d2cee1c5801716764f52629d3c10efd2cee37387990dee18cc2fa84cd167233843bf4b398dce1e6437b8a9115f72c3ca148b7295833f7452ac13b08e9271e9158a5293573384397438b802e2bec29b8afb176e005c59c8fcb15820e2c52d8a55092e271c7588bb913550e2e2a8919f1676314c373879917720e2c2318aa294ab296c10a821714a933b6253938116052afe52d8abf16e133862dc8ed11d2a294a601ce6114112fee203932895f7189c00b843305e624c453f85b317720382560c4a715f618a43cc86f71c9e2b04a14872f14852b067578ac0967322c431484970f32296c71786f715f62afe8858b38944f31f42dc8a8c91e717fc8fd844923160b1c0994461a3f611246e7401790e2005c4798a2708c2155c2f785ed21e64a5468d4a27802e17fc897934c91e72a0400b479f89ea101c51347378c6e18d499c9486898b31cc2488c88828b18841628357065a371c43b8d870e6d005e00b948508c1048e2ff85f305ce11ba035c2752055005e897806b08c213141e7801727a21484319812316ce1a7470c8df282470f3ca7281230ab235042f685311b19048ea72832d07660eac4fa826b133e300c01b87f5024501b6992806c802f01ac1e7801718f2124c60f401780d60f3c89784c50dce1e7c3b993d109c217fc8a988f3028a005c76f872f1c3a124c5fd8c74802f0ecc62a8016828b15642f691968247048c55f89f3246e051262ac4dd189f058c22348f3a3f623cc414872e97f716dc54591e515252e86319863519fd0e065d08e6480d717fc230806b07024a8465582490c420b141968357285a4d4c8a984b910ed0e061c08979a6f64df21c0c06b08c213142ff897927a218a4162832d22a6205c266838092f31234035832d254223642ff881708c20b149e88bfb098a18a43d0871917960d9419b918110ed0e0662f8c6b03ee3172035cbfb00d6118465582b880d701ac9c7912f098a0e02035c43300d50e061c0897919c21a72035c06b0ab52f0645084579c3a1a72035d3d1073244bc5fd84c50c4e2f0476a89fb01c229fc2d986350dce1a7403587990f422f743758719050a115a25ec4bd0b55042e2f6810b1f712fee230834117f527468d18d3d23be27425fdc87108c20c2c2ab92a111b20042290d1c90a42313a5b3d47d09363872540c6272519276e2728c5493a34c0c17f4521892633b2230c9d1225e148410384608a43118429083331db5118623089db16d63b6c15b8a8110e211844ed9479098a2d9c2e98a6515112d9e23089db225e523c262872f18d63b6c2ab85e7228d2d8611a8cd0950311844ed8b06943744d42ad49db891a126423089db16c210cc5be49db93b64d949c189db9db6131430586290f321bdc15e8e3701fe244ca1482b712491d0607f8741273d11861e7846113a30adc76d446188c23b84262887113a2126c2488aff13b6084c54049db97f6350c60c49d190e2118477084c515fe276c897947c88c33b6c77084c508c218ec4e8863727ae28124edc9db1dd61724303860b14362d9a775c6290f321bdca14943d1436175434e4a65a3c250a24edca8f0936009c6f986a914c9118689784611351274635489db09362742771c5ff24693b8676d85ff1c812d9e3548ba909362d9a76fc94909262a1a57fcaff093651c2593ca9b00ae0e4a57fcb2709262bfa76ec1c901a53b6e89780069b7b084ca67406b8ba618a43cc86f70e7601ac39789f10932287a035c63f1402270424c806b25a511463318dbd08a20c6c2644ed9829205140df81289daf18dc642487790ee496a6c3d1df1b0d3b5670e8499291d3b462dc8a669cc316e44d44e598c661b9c3cc8a09266626a2262d12f00bd095626d84c484a739847a5425184a609541288e5891c706e44714eb199a2333c7588a1e823f3c8408f86969d9f14d475ad13f05713ac69298aa890c7079443181cd0da93abe24b8aa09d5b372c6c54eab884a197a13fc27f209e0d92754d42b0b5d3a960ee816489ab13545444ea18c2a08d42c2919d24a50d3e1a7920c9d3b25cc2698c829d3708546894e99a632333274bc5ed0b553a4e0ec83669d2316e46384e8989122e22102c24b055608142d64a3b944628ec5148489143923b66e588ec8daf0f0c36b4e778252050273ac99112fe12244c44e6f933e40f2733d10700bd397e2fb906280033a8476b80009cbb16b42d7853b0815395e54d80530725391e10e8c968cc700dc20486629c8b1cbc4524c3581a6079461a4e3f8c12181c6774e338b96344a654c43b195138be2dc8a8e9c474dac64f4d1d8c6618dc68e4277819a)) (q (ReplayFast.packedGroup 6 0x1c4455d479f9c7e1a7227fc4ff08ca2e0422486010fc24b6464882c726b22852182cc970c420c1231dc63b111a325a31dc017021e2e0423282bd067245ec07c84bda3fe175c37a44518bda12f2105c4e1058a1e7c2249331231637fc22890d10416090461a45d79f8e1c0408e43d1858a2e4a1c0c60108920b1c618410f870226ac08785d70f6e48ac3e4863b245600642098a23073203e43fe8d1707a11f264d58019021e1edca5685d70702174c54d8a8f09ae104c511839901f21ff43e447b7821e24022ebc10f0b6a175c1c085b9021e174c5d28e2e87a3006434e86091405043e1c084e10c0226ac00c8017021e0f441c587b7295a1fec310830512ee454c54a47fb803213844ba88bd12ee134c3fd8c848f6f00645898b170c6a214a1e8c10f070226ac00c87b70ba60f44a428b1692ef104c56a8a2290a718841828b091d0218f21e8d4ad07a2188418287c99516182442947b79356005c2e98b34821f0e0427086011356006400b810f07161cbc3db94ad1c7a1f223fdc2c509c2180400c844922f64cc48c58dff01f20e643fd88d3169a32623e4c0190e5e4e044d447b7803218147408b1327460e648c5438ba2a64d22087c9ab003218141c0838b0ba6043c00c89db089247ec16284e10c024cc46ff87fb15a50e2e1c085b90ba610cc4bb8a7c870326ac00c8381271e0e2c4aa87b70b6a35249158a2308c628023dbd30b18cd0e2e1c089ab07165214622438b87024e3c3db43819356189c1c587c90702261a3e4c9b11356006431387c91b0a29949158a2301fe2802532c5b516310e2e4d889ab0032299431f838b1735299637387990e761bdc39785b51626319c2a38970936326ac00c89b1173652b453283b9858a0ee24d8c9ab0032005c3db82c507722cd454d89b1295a288c07f8a88936326c44e04a9b95f624d21dcc393153645b49cb8dd3003a071c0b2929b229613d420383b8966b5214723435f8c420d7c8f68b348f6f26ac00c81e7002e181439786e70b721e8438c82c516aa2d645c98c030f6e294a5c9cffd272d151e07f82d50a8e4b4a5accbc915d603fca5789e496ab079c4a88925282e4e5a182c60108921f9c1824b398a6a373a59accab0d3219624d5cb3513564e0459c858f03ce001c9dd8e8115b2182c31487a10e322aec4468b1693572cd42c781e7000e189c18989ab0c1618a43cc86f71d2a26c41c987f720e6490446349b18b1e294c55f89b09357079c31383130b1e001c56c8217245626ac2e98e570b963bba59dc4a51fc92ce659a81e716a6182c2c78aeb23c23a5259acb350b1a27c42198a030922281a59ac9d30c16079c48980070c521e6437b89c1295a4e7c4d485d3140124064808b0c964f2d545ac45cb928a03fc5b544138bea104c2e585c91e3d214ea568a9510a62a32156c2ad0b592beea568924821f1b9c3cc876313b6043c8bd4ad393b6462c5298e8d16212afe2dc8a52954303fc5114a65951213644924a239a8a17242ea8e3693b71b9c3978799152a1a0c74049c78a463a82384c5850e1114f62a08e22841714f4105444789ba111a42fc4cf10bd19e631986789387134459a49b58bf64c1a221c065088526ce2d384948e9b134c3a648898c7e4cea36fc0c11b6d14462fd888883cf0adc36f81e713661444103835103cd1b7e0f389b30dbe14424d9c05f06a308e415a8dd906a2196c32f85eb1866403a4d7c59d120e23de21982f28a230adc0f3834d0a2223dc0f38017135d26c610a883a935f0cac1a380c9269226bc91594ad136212444d649af93860d1c19580c9162648345c98ad314a526ae6708d671da123de0f3834d002e14440f3834706564f04064920d269223dc9eb8d7891ef3934a4a869c8a23079c1a388f729ae0ad4288911d019e34222e9c26f15362c9c72b801d0ffa452c2f78ea522d90e2e91585d30e5d0a461858c3e83cf0adc00b81e707160a444d58e47003252b491589b893570a4458b483b85c238cc34e43d1a95a2a62148c38b03ce0a441e8891100322ee45d28a8e87a30a440f3838b14a60f4452b80190dce1e643198a6487a30a4430084e12036079c1c5829114a6006437387990ec618cc4e0912126660e648c58e808523079c1c58017052200646c683d11772271c3dbc8b1295e03fc49243d1936a006437387990c664ccc529438b802e325c0f3801715220f44033838a87a3005c0f38a910716180400c86e70f3218cc2fa83d11c82314a1e8cc03161e084c1858f528717005c504801905221b9c3cc86f70c0a18cc232869d11622c3c4b6821325f1079e00b838b07a2017c46181e71c8e1edc2c784331456124451e47b79a9e017c5a38a431766084ca1486fb1e42067482041e783ce017c790811f23160aac3c941e78f6e079c4d5858f1445079e4d789b309ca0ccc08689db03ce20ea4d9c9ab1af126be4d586330bea4f044d786410dfe2afc2488a25172250a459449af9d22124464349ab80be10cc46143d1802e26ac1e88b3b19fd0f4600b89ab1a82005c55083d1135618042fa86330dce1e6437b8ce113662ee4586896f135e24d2532d3bb266526ce00b89ab0dce1e6437b8ce10c66311c52949ab94122ce46c343d1802e2edc550801707a2361c54c948315f50f4600b8aa119da0e2c37387990dee26ac4d981e719da1cbc9a48f2107a2047a4d9c6e70f32) (ReplayFast.packedGroup 6 0xcac8d18275058a1a5c58c83410b560c2c00849d1861627420c1c30b0305290661f855683070cac941852f234609cc13a82c521ee531469e834106f206f40c18b6323860a645fd89d0936f089c6f38989936e262457193f514c126265208ae3159923460e78ca6917b1904965869c8fa7190c8d947b18fe2102a321c73b0dee3bf42a3c4d90a8d189611a85759e1250a217fc0191771082631185ff02661f4a0fec05f299d074602f92c282bf088c1108036824f088c6e340f78aea39d2079cdb9065103b6425832880d71084145852f220e0824925806b0866136c3f7913f119e387c6ec406b8516441c8978421249608242978093259203b4079862300d6375407b80e901d644fc70381d10272236417f4121a93231a207bc5e90a5e190c4cd812701ed01ae035828a81e7441c897805d0bfe024c297864302be362a076c09308420a2c297912f220e492c1c3805d024203b4964862b22be0fe407980e9006e1ec40fe93c481e746a4883912f00ba14bc4688db90bfe17cc07988bc81db0a2c8838121225e108492580ed00d627e46ea40ed80ba0e1c29780930bfe03b40af803682434b24145852f220e44bc1048989209204840afc1fb0b5904861f985790842492c0498dd502be44fc703812103a243d431281390c61057e0af899ba27e381a1cac47d1e0d0a2e9ad94410729082688387e3220e44bc02e852f0bfe19242d6828b041208924c4cc530cbe10a4883924b0a022fc2497c92f148a27f448f8d7d145124be40d894d125e24fc4c489631336084c1e182351e81314e98794810cbd314662b8c5b0b763162624c5550a6214bc9ad49a9a20e4d52404c9a910122bc41098a7884870b1c1218e14988f37bc2094ba58c76001a4e2cba5138a33d261fc2270bfe47a48508206986b017c302869c8efb0f5c1e640c9a3da08e421080c90efa16b42f38115822a196a3becd6f0a020d6c32f40c9847210842cb8e5d006a00843be8d6f045a0d6c087832f019101e68b685ef00f130be0ad926f0bca4022605c21b220124b62fd892c97fb043419781e922450c363cc874f061916ce2d992ea91931a8c3938485083623247314bdb9a0e3fda5dbcc9716e60ce45e84ba5938a30ba5c9cd571b2109461288b5d9ec239e41278f8896b3455492d4b55932a102a13bc27702ca4fba59fc99f08e114fe164853e966b478416a4b279ed6106c7b74b1d875a042c2aa400180020f7c7594b19a3be3f3c19045178c6e145a584cdab082240f257dccf920ed0b9e8af820125da0b9a3dec60f25b21ef48f24af58c122ca2569c44915a52b56304860719cd2b4e30093b92865048e224918b1bfe0eac6dd8122956f17ec4e447698bf217ec58e45518ed215423e0c91f0b0a266a32ac26f272e4dc419b87c10ca927464e8862318a12a6e55380ff125d29ee10b92fc94b34fac52f42f785ee32dc10a8a5894ef29ec1e18a76952b139408881a31f712a4608883af1f712a16162939694cf2cfc9588b2089ab135454749758c4225d2532c5411ae9276e1628357272d26c66fc815c935f4ee408749ab89ae133c248898090bf373442f8d5a935315047474977956e31224bac35724c925ae6fd8dc29203230c17948bd86263b62454c58d2959214e0ab83268ff7085c58947f1806a4b7a3f0c15b09be45942a48db08f1b0adc0f3463b856e15040f3c22703cd13fe2dc8e9a898b0e642a644519d7a15a476344199f4a15a47bc42ab9e420aac57a43d18a463a121dcc26f1c350c369d6922483c31504087820d08a20c341e884190b3a16042c68bdb22161bd415e8007098a241c27f863b09ae1e341dc81e08f1b1fdc6a8463b979e323c19c85d718dd13fe4b5849112cd1066087820d299e043c10694ad000e2dc44a28b5314ce13fc20c833d05761e842e5c26f26e1153e3058a85021d0f4608783d1044e017c2c685810fee10cc60c43d188a20c34087820d299e001c087820d109a3b441e884ff8fee2dd21e8c10f041a0cf43cc86f7065a0b5436c85ca861b2404186858d07a10c362288007021e0c34256c7f7044d0c3656c860b0c521e643b1810f041a2c441868523157e15342198af7073a2c1ca5f8e3488a3043c15b822687a310cc57b43b9841a21342ce8363000e3c8448381fb077214846228c31023d0ee61b180070d2e17d43198d690f1a19043b386ff059e0b542ec80f90a9e0e645be917b249e165a186c10f041a422458841e1841a189c1868f2103f60ee43198637004e07846188bfc877317d439c901f22162c9a186c5f518162d74319917e860b4eec34e420b87fa4892087c017021e0c340878017041611945c083b9060a043c00b820b08ca2e041dc80190dce1e5c7e383d109fe324a1e8c3b90416005c08781e717a22c3c4b680190dce1e8438c87990dd60f44548828514110ee6087801704162e040f38bd1161e001c5b9863b18e1082e00b810f161e0ee400b810f0416325c454823c8773005c0878b0f0416005c08781e7161e2dcc64b800718e212346318627135e351c07c84512079082e0f38017021e2f444b687e116e6006439786e70f321bdc3a78c71091a318c30084e107160ee4548820b05aa084c601420b8db2005c45480f9041640f463e84370bda13c49d684ac8fc31f2419c80f901fe318c638917b18fa13c43f881691e451f268ff86f70f6f))) (q (q (ReplayFast.packedGroup 6 0xc02181670a1e027434686c90cc205360f48f34820f10cc7fa400f9562035486e4003801e000c79a8191031e00e66f6864880070ab47b4825f001e00e40a683fb0c620bf40968f0503563dac23f804d055a3da41be806900723aec0218085001e000c049825f1bda28ec083814702d6435c0718f2b030e0624324416b83e2083c476822b1e7d053675d80d70086059c1ee83f7220639520a3c95514cd00e60a6800fa1f20ab47b4825f001e39541fb812d1ee23dac782847f00723cfc2a2855b0c62043c679403985fa18c451d825f001e39541fb8f6b025a3c1423f8f71026e3cd401c8d890aca076c7b74039801e395409b8f3504be18c41fb8f6b05fa04b4782847f1ee23aec0018421055a0f7401c91070af2107429b8c9b03921614795816b132d00e667c935a801f097c75d82ad1ed200e40a3800f055a000c624908a828f097c1ee8ab10cf600cc7b8872700e6000c21082ad1ed2231c624840d1ee612b40aa942b1ed500e603982fd0072421c4634039855a3da412f82fd210e003e7b883dd1d763cfc2a2810f0071000e0078ebb05fa000c0a3800f1d7605360cc8ded032d051e07488da801f3dc4001812d055a097c72a8f691eda0dfc1ee8ab101aa19eca7492790e3609e42a085451e7e01641148f65001e3dca001cf6d055a3da412f83dd1ee2000c029804d00b23aec72a8f3f118e15147c240039ee2167478282ad04be0bf4001847d08fe3dbc7b5842507ee05340a38c4121f6431c1a78afa829b39541568f6902ce34c475d818d028d000e7828f6d055a3da412f83dd0d860fdc7b5939b0e521cb43448fff10aa3cac001816702fe061479a8ebb008638a2001c25f07ba0fdc7b5939b0e5a3ffc42a8f2b026e3cd40d5814d02320b5c001825f07ba4e6c396874b0e521c7c1568f6906fe35641d184a503c2104425081c907211b0e78282ad1ed2097c1ee82fd1caa00fc361807b0cf61a8c42a87b280f7395403d8ab1118e028c75d46c3855a3da401f825f07ba059c6988ebb031a061479a8f2b11ba02fa156c25f07ba0bf402d83f907e639547b582ad1e0a11fc3618f6d1a0e4e6c75d872d226a3ffc0c28d088d873dac782847f1ee251041c38421077a01ac20e850b8382051a156cf710b3a016c17e80e90a1651041c3842109f60ef403582ad2211142e12f8f710b3a04ac79a83f31ed60fe472a83dd1eda21ec0e28cff02ce1b0c7b7842501a6142c65591a899ff071489a8ebb1a0e11ec8d48f6f12ea445a43dcf6d05fa097c0958f3507e63dac1fc8e5507ba3cac67f91351d76341c0b5847b01ee21ec7b74cff84be3dc42ce812b1e6a0fcc7b58f6d07f239541ee81670d863dbc21281cd01a63704282850b06ba137c68a84c88d8711ec3618efe987343e475d4acda0b23dc2316c2bd1b0647fa12fc2fd092a21b47b7862704be3da461c8f350a262b348668f6b07ae0f643168021019e18747f390fc987304dc0958e551e0a0fb423e8c1090f746546e0486d9fd6109488b90c7039a1d623d9cc391e551b0e361939a8e4b1fd40a34469825a395217ec2fd1ed211a48698d2d1ede3dac1ef847b182111a617e8f6908d23db41bf845507ba043487c8ebb00860e8438e87250e4e1a145588e5507ee04b47b58d5f1e0911a6210843507ba0bf422a918b081640842078fe5006a00cc010837b08da3dac6da846908fe33fc782446983323aec7b583dd08423dc41fd841d026e3cd42e88f6f100a07347958f0502d6428a17ec8ab1ed6097c1ee83f91ee211a47ec944108420bf420e87b302c2233a3d9c1c3159110762cd859d1ed6034c14b8f730aca10749ae42fd88fe11ec7828f6f039a0bf4436911688d3097c1fc8e5507ba22ac7b5846b08d211547b68d370f663dbc11c850310f6445a3d9c38308f6174468b8f350f663aea69bc8ab1a6d127ea66849e84bf22ac02d91a121fe376412f8d379ee218c42bc856500be326a68bc3e71a0d342642a8f2a9a0f42dc5584cff82563cd42e890071edd33b623f8c1099cf51247b54c99826e3cd2581cbe71e552b760b584a508223caa47ec12b1e09135672a83e99ed60fa47b843ef87de3dc21f8c3f11ee1129e4028f2a8723144c7b74303a602494a13fc4d5072209fc1098b0284ff2c0c26a84a719324b049c7863f11fa2b7419782c502b60c0c193833704ba09fa47ec4d5094e32641c892c1271e18fca148f770df60cdc0ce832f02b6410419244a791fa4e3c26694190c76129a62cd21b24a523f6266938f0666433c8e047b5803252b226ac7b509aa13349c7918723824b049c794cb0c762b742538017197a08340fe8b028f6b4e3c62c84d519ce47049608ced185a0c0c47e83370f6a13a49a54ceda58231648e084d5271e13340038ceb82b6036a673d1c100be339c65e84a699cf163c1c84ce180321ed265bc61d19d532668b18bce98b313549c784cd230d168e266863f0b46500262bcef11c72093c77a475f835a1d7a4dac43b01fe26d239fc5f91b4d198e0b1866288cf1cfc2334c538c664ed25f8ce1d21212c664a680ff17112b8e5078b1504262a5a566c47b07be2a74396874b0941026e04d814e9537109469b47698bee1da2522c4a50a052746008820686832a6c53040118022468c1398d3d1b3a0a42008ca4500220d0420389d0948b004416290f71a7a054c2108b628023) (ReplayFast.packedGroup 6 0x486414b82628073398c24286ad0e6243aa002c003000a3aec021804b00aa00e47b483f5031100e6038816700aa0e34213806f1e5600e47b781b500063bcc06f90a50d361abc04d4071800a3aec839804280ab001475d80430096029401c8f6f1ed6010c0018ef300de3cac06f816700a605aa021c0391ede001475d83fd1bda395402180d91e6a041c8768f6b07ce064c23d80031de644d40878f6908c6127c54e40398852000c779806f1e56037c0028ebb00e23da401c80a9014e482c0b380211caa42942ca840b0d3602bc25290de8073000c77980711ed2011c214806f1e56037c04380051d7609e401c80210096015420594811caa3cfc252859b00c60fb45f38f3505320a5c1348f6503ea0984372866906fa041c7b5403980e23da40028ebb014a059c04e8f35032a00e204ec0031de601bc79580df214a1a7c0964039866a00e2038c0051d7637b488c87e3077e44d2037c0051d760ff46f6806f1ede01c425d809d02ce41cc0548e550086036479a837505263f8c95c409d80e212ec001917b000a3aec779809d015244d40518f69021e118c4bf832d219d027603880051d7601bc7b7842101260ff40c081591e6a027420680b31caa036402140b38096482c1368036813b144c0018ef306f60e1c1c68f691ed6118c1ef847b016501c60028ebb00de3dbc21080031de6237c9258fe5081606047b48f6b06f63cd423183df0ba101be2608573081e008429d914b014d00160028f35013a3dbc0388f2b039237642608421210209cc0374071800a3cd40018ef302de037c0d4812d0d3e42940928f690d8a3f643588070800b024c0018ef30256395406a80051ed60f9c55881871e5605b42ca814f02263da20c3c12b07fa06347b784c11fe100161fe812b031a3dbc72a838d000a061a095c691000605ac7b581311e0a0f7c7b88f6b06fa000c779847f025615941e4412b88c601047348728813b0ff40c680031de6035c0d7816f0a26077c09586c71ed241e454e809c831b395406a8042820f000c77993551fca45ec7fa83f307ee3da47b8910708c643b479f88c50a8a285a021c0431ed901d60018ef3037e07145818f34808713a40018ef31caa00ec2108043086a0f7403b867b0e4e1a8c39993c91e0a01d44558f6b164e3dc423d8565079501d621080031ed22a747b593550292166c04990b9052e3dcc20f84ab0b89010e287842109d2000c7798e550076041c03a867b0d021c9c351874b27923c140c68f6907da118c54e84a31ed64d547f2838d28563dc429a80192352010a0c6c0031fb251048bd84330fde14bc1da41079caa000c0838fd922f60632083c0031de600ec7b483ed00ee19ec3938a9d020e3daa0c6c4330fde0ed42a988c6801f04dc0018ef30082003a0c4c38720e23f920c3c09315623f942b984a5029e3caa0c2c1311e09053e0018ef302da037c33d86af029e06d40d98f6f1ece10a4625417f80063bcc9b98e3b0d4904960018ef302d2037c09290a51caa05ae0958f68825b000c77986b3219504ae1c3805107f2390a092c0031de6036477f85951ede3da48548fd91ed612941f38be6822712947ec409d8d223daa029ca9d231a4292021c25507b617a42bb400380863dac21181132006010c7b5809d00a6000c1c7919719f1044e219800281df3da405dc3eb1ee100fe01f80be808702747b480530006143c1ef804308aa138423680ef01763c1423f944d0e8e1c9c35188c9273621547b784a71ed902ee0018043013a462c7b483df00a6143c09593031e6a3cac0968e55007e036403b86810d9221bc61c4043813a3da41ef805321f23aec05d8f6d00863c140968e551a622ac468b867b08f61c6c0958f6f16363cd40e68adc808702ec7b6841500a643e475d809d1ed2010c1be83df0006143c23f90eb1ab21ca439684a50e3e3ffc3a583a310aa128479581e1024a104205dc05321f23aec1e080030a1e02ec782847f02262c9c28d8f3502d652d4795416b998a21ba05dc09d1ed20f7c029812d1caa2ac433d8727153a3dbc77d80ba8227014c04e8f6907be000c287847f21d61cb47ff874b10aa1284795810f01d6421a04ec0530006143ca248f6b00d244d475d8085013a3db420a80e90226395455880d51a2e19ec340847b08fe1b247b78f05084a146c0e68f351b8221bc795808f01a637e414b875f1ecd044e07494491ed60fe40968ced1e0903a6a248f6b07ce04da04ed4491ed63f7472a83e71fba395402991351d7651247b5805b156219ec34086a30d921d2c04e8455022603a40758f051e5611fc42a409d80a6000c287944d093a3c1423d80e902563dbc4028f2b10de3cd2029cded0006027475d8053106d04de7ee8e54813b05fc795816b1e6a04dc72a809d1ed2000c04780d502ce143ca248f6b07ce2ac434086c903be3bfc0d68f6f187a3d9a0bfc16b1e6a04dc72a80030a1e21bc363867f07e22ac20b5c09d1ed2059c001817f1e5623f40d8851b1ede35dc35286b128fe12942548fd91ed904de04e8f6907f204b409b8724813b027406a80d71932395204ec16b1e0a027423480bb9e56000c28783ed15621a04364886f02563cd204ec16b1e0a059c04e8f6b07be010c0078468813b05fc79a804302ce000c287809d0d0e1a3438d86c903be02ec0d781ad1ede3d9c215924310323db490c83d482d7)) (q (ReplayFast.packedGroup 6 0x326c51483c313f904ae52689bb134a086c4ee41258b3e290c5678213168d041e49f899d132e2534769891e81df51dc19440e99312376a06fc90d14b6076440440dd8482236206bc3431ad502fe6068d2f03b2268205dc0030012326a059c4df016300a48a940af90d20c9a052c15f002d027621d830c8137017c9d1407b9cba36845704075846a000a038d38b226e35ba037c5ed0aa611ca02ac4f117e9014e2fd81ba8097017c31e404389be33aa01fd19f0ed61bfc16785d50cd500ee1cc8412801f138c08740099f322f82002ca1f16c22e2a001c041007e000c1f98f68800701041ee80031de6003c72a803b00123cd46f680050cfa0152002c0031de6118c0078e55000a3db41bf804100760f747344041801e00fc0048f350006012c801802f00660e3c02080531ede070c28d8ff1222e010c0f787911db1010602080ee80a7000c779800f1caa00ec0048f351bda014c02acab11d76064c03d4053800a3db420b803f0096400c01980411ed20dfc0018ef3001e395401d80091e6a19ec33e871b0e3e0e8c1ff85710a82129479582d9037a05940f488e68097108c01f4041a89200fa007cfdd00123cd40c280031de63da423180051eda0dfc023803f07ee002479a8f7107d60e8438e86a32792003c7b7403f80123cd401f81311caa0fa40258041000a3db47b580091e6a37b468381931d75012e02080091e6a00fc0028f6d1ed60e0c0018ef30262395401d8d1707ce3aec2e391350e3e22fc7b4404180123cd401f81bf1ed6000c020847b1ede012c7f8911722f63fac07b897500123cd40df80031de604a48d4801d1e5605b40528eba80973dac23d8f6f0012146c79a404390da26ca020cf6b00123cd401f81bf000a010491f91a90086137c264404388f63dbc0048ff11e6901060048f35007e06fc0208f6b08f63dbc0218e5507ce012c68a80531d76023488b835d1881014e0048f35000a3db47b58383082a2ac42128ff10cf636b4252871b2432100a025cf6b08f63dbc0048f35007e06fc7f8911709be4c246558c40808700240a6404180123cd4098803f9ed63c1423f8f05000a3db47b5803f00964e6a01fc0031de600147b68383082a1ca439687351ffe100442a94c31e563d9c18f921880733c147b580051eda000c7798e55007600fc26a8039273500fe782847f1ed500e639687311ffe1a1468c903e801f146c6964009801e3da40028f6d00063bcc00480431e5600e402080530176304201cc0051eda022c0078f690012105c0d78039007e39540018ef308c60dfc1ee83f70ba23daa029cded08f646a47b5842321b60f641c793588087037c0b484a9214a3eac5184039801200e40218e5500a601547738f6a80ab11ec004405387ee11ec7b5404381620a5c0078f69000a3db40048417008601bc02980551ed5014e1ee80031de6108c7b893c90b3a3c1402980d280df003c7b483ef001e01cc14b80031ed200240e9806f1ed6108c86d802f01a6014c09f406f816200147b684170782015678885651ee1014e0028f6d038a4f8403a40398162003c7b480391caa014c1f78c1080a7000c779800f1ed2011c00483dd00ee1a043a58513236d00e60028f6d001e3da41bf800900063bcc01c83dd07ee363c7b5403980723c1414b800f1ed2000c779805301be3cac04781c50d423dac1ef8c1080a7014c7b2829d1ee5014e01c8f05052e003c7b4800900063bcc0488f7305463d9c0e586a11ed6014c0018ef302ce05bc33a8eba8073003c7b480031de600249b980431caa05fc75d92a500063bcc06e80051eda105c1ee83f700723daa021cfff0d0202c40078acd1ed1003e074800f001206bc0018ef30a2604dc01d80bf210a4aaa007c0031de6059c0b791351d7500260028f6d1ede002420a8f6b001e42a47b4400f9ede00147b68009082a3dac00780031de6010c72a803b017e19f438f846306fe0e82021cf6f000a3db400484151ed6003c0018ef307ee438c7b484630082073487490db0c5e00cc9278f711856006409440418006074c0a1400f87ba438c07740099ee6003c7b381ad000a3db404580031de60a8c0048f6900863aec02080d700de04dc031805480df00247b48f6f21523dac025c3e51ee1010e0048f691ede37b402583dd084a446402191348097003c7b382a3035a00147b6808b00063bcc0258e5500c600ec06c8055a09602fa025c0091ed23dbc6f68425223244d41fc8043866a3f8421a4009801e3d9c15181ad000a3db404580031de6118c01f8e55008601940048f051e4a3aec02580051eda0dfc0018ef3008e0e8438e87230e361a541ff8103094a059c0b493031e55010e0028f6d0116003c7b381ad054600fc72a80031de6010c0258ebb01ae38ec349404b87ba4a92021c0051eda022c0078f67035a0a8c01f8e5500063bcc23183991ede010c06b8ebb1ee2012c38e872702aa3dac1fb8081160a3cfc2ad8475101d012e0028f6d06fe000c77983a50a8a43b479f4043800a3db404581ad05460dfc0018ef308c6011c83d8721074100fe03183ed01b2412c01f400f9ee6000c779800f1ed2011c7b781cf084a329c7b281d3053a30f4047808d1e56066c0f98ebb0f861a9a007c137001e0f9c673400f80063bcc01d8f6f017e010c75d816f001d010e33d86e1039e10946538f65000a023488c8a9b04f2) (q (ReplayFast.packedGroup 6 0x324c31f884c835718fc64b81e1013606ac4698d38849f048c127800908c9093e091812d049d07fe091812d03fe0904472824f8c7e043c4428987041a14940e842418012048a0ffc60123f645ec224918b00b60e641d383ad021e315401b888103fe180c638863f03c2026c0d588d319ed048e1208123093612444d5824f1821048e120885f048209fc266805f23f645ec8c580f90732093c0368b0d1a8e3efc5a68255002e048c10686031669093e13f918b073211248bd91fb0c020e9c1d68e6b021e31549e088810c06026a120c27f247a09fc12484cd049e01b42d3810d0896113423a8399035a221c04d824104ab4f3460b424f84fe092413f8307282a389444383990136321a124c4cf092248f46364241802e057c103422992f6256c4be8947138e249a112c6411cbe1bfc656420fa30e4ca426f918e83eb0cd49b740af82b602ba0f9cb1300be4a2a0f8c5ff02fe4d320f4c0190c5107962918e95042e161490141df89da270a0edc169251507362c2821518b107261818364838b085c16a83c708ce1bf20e1c5b5186906fe3b18217107d036e19784e5089247e48b2815b070e520406d8cdc81af43dc06b41bd8b72302a0ddc2c90d9d06d62148bfa83670044a1241b18a722fa20d7c4d125a106b6417827e8357180423041a989b21d020cdc009182d06662fa88bc832f00643734195a11605920c9cba91a520ce46004191850e365a0c7ccc7175906366fc8a8483130cb41dc4187963a4a320c2c0dd251905fe2978a41205505ae3038b3482d308340874149842e1a0c5ef414388a23b32096c88d09ee136c14d85e91bbd03b61d68e6681bb0eb4883402f8c2e26d2004c43301ba002426d8149098613dc00484db0bfe00bc01092ed1a56454c823402f8012136c2ff91530286002406e84db0292130c017813709ea400ca6f91a9025a03b41e6931b0da903b60a485ff01d904de0408b4281db130c274923501d904b68fe800909b6052498480dd098613e427a9003005e537c27485ff102e050c09b91971bfe0cac18d81631fba372c01b90fd0aae07e418990cd0259053616a8b10825b02a4076812d16f6327450886d718f104b60968bd517a6149c2dd814d15d627945a9858b296d05364d38a770b162fba096d27716ee2dd44e98ee90b1616ec3de8bef0b42345c76640ed977e307c93b8b5e81bb4c3c096405d94c22a9c1a0873e805f002426d85ff22a600240a4802f10e2212c8d6402f8012052407684db026e0a2c26184e9005e187464d8a0f193e30746518c770b161ef2017c00909b6052498481230c5647f409b80a90012136c0a4930901da050c218828b029a537c27484f90d3203746b18a0f193605a4a2385ff1fe637e4162944b02c649942f983091d5a14c409a812f02d6162c3be897300ba00bc62b816f068905ae0b58c5a829311248b740ed81da189c576412d826e4d6a076c017026e002426d81490aaa1f9c9a28531244e04b4076863500be4f4421980810efa2f020a4c01700ba04b42ff800909b610cca45817e825b002422491970012537409b80170892083402f85ff102e111c2a983190be6180c314917b0f3203e437b82d512a503b600480ed062204dc0968007001203b400b93b9089247ec106805f25da36ec8d693d10c521e6437b917b25222c4a096c00909b63b8a076c433026e30a201cc3431bf2001a016c0ff0e7d002601680410bce18ac0168041001210cc010852d07ae050c28f801f09c2138c01c80ed002e156c89a931b02820524981818506264c0c178812d12e5061615b830b11b224ba076c02d008200242f781430a3e191c00e801f09c604dc1118276808341f42ab402d886600240a1851f09c2138c01c85ff1a5600b42aa8041005a155400481430a3e13842199015291634ac271862b207232fc2f58225248a4c0c445925a80830edca458225197e05040a482b706260bd41748fee805b050c21980390012147c2708d2b0bce14c4315852d07ae154c1e6802c807310cc00481430bfe00e42ab855b0bde179c0288a83222500e62198080805f3ae475e824f1c5500b66088c1d091a303a015c2c510ed002600480c1018a143493e8009018600b406280c10a1a1f5c124802f0866400c00d8fe700560244047813701de4e9c44583470626001c4328039121208d440f400981da061c0c48431031a42bc21884330a1a1f5c0c28c9b21d20c4c0048040831b14642ff8649065a44da0c4c5ff1b92146432490ad23060a3c89b41878bfe0ad421981430d3214640e683730eb103b621980170bfe03b41478fe081db061c09b9137002e189c61e928d01d9061e15a80170102050c2ff85190d320dcc564418589fa32ac34c4181970a286458f94291545055658c8ae48287146c28e85ff030205541b68143051e46ea0c0c5ff1fc505560f281e9026e191c2198155028617fc8a980eda726382c076417fa2a608920a1d183028505b6306943e82d731446c041698c1a184c68041438a36050c8c08658828704dc28e851b0866050c0aac70b0299053e2988558829b0a2c3ff414383d2050c0f284331612059400e8d2a828704dc00b88710286147428d8e48828710cc6518c9f0a36326c2dd8c83183a3ca47da8c76825b206c0968eb2826f10cc8b5852f0aaa01ac3f786d9062a40aa05dc313017504c62b28d64825b) (ReplayFast.packedGroup 6 0x2002053c25f02a6081c2fe861d058a0a2c40580a703162654146418b811602140c5830f1d85062e107832f0316433a107c0870116083c05385fd058a18744ca880b04be054c103828b051b16a422993b0814f054c0438085003a055c18780a71d3d06ee0ab81ba8517097c18782c50c3a17f404580891f1e26542cb425f865e2f8a107c30f1e5d054e10780850116054c0448ec11b320c7c12f828b204a140a145c153011602141078ec901123b046cc831f25763b1414588ba82a7097c0a9826f081d054e12f820f13fe054c148828d15c2103a146c31d051a51a46d04291810a02241878ebe851b17f45aa861d0c322cda145c08b010a193c765420f8516083c043808b011202cc61b946b05123cb2107c28b066a021c0458be31176083c45388a310d622748ae84ed0ea61d543bc87bf228a4a9c4578857058a45b2107c0870116022465e820f1e5a0a348c1428b8316461a134c32f1a15098ea0988b684c34fb444984891131097e26f9186849f294c0218b0a849325e40b3c06703c1027619a8043179a13b404e85ef138500ee127803b02ce09240f08019295a250212ac541044d093e30286330b7209240f0801905fe0c12124c067049102f619784491b4a056c05e8a951b71036e06d87fc849300ec6228627028e18cc13f82ff28122df201dc27900760924a56403b84f200ec124c0c900bd00ee1278167092224dc12785b912aa5054124803a849f18ec13c824f0192001a127c7b51619059e127820d02ce043a127c16703c20064a5685b91076135c586424386922bf2120c97317ae0764646422184da08aa108c96316d22f1c62d8789189907f62728e2083db076451a4109821205020edc0371b7252aa0e8c5230b0a13fa0d5ca6b184a34020b5c2351f0105a622490ac828b10ac3ca41339b7a4582091c5850d9503ee266846d04fd02962fb8ab6813702940368911009701b4052804b013600240d2810f041a0982025c0070096029403686d9065e043c00491ef0479012e052809b01f6182402f804b0baa50bc95793bf1c6d03ee03680a509c21804004838a814b048c2468c67014a01b4091848d01f6026c2da804a814b01b4091848d01f6029404d8ccb2766012a091cc75014a026c02f814502463914099806d03da0a445d241238266048c052809b00be05a41a68ba482d30d343548b908267048c052806d0136017c003813318ea05140b4893111ae2ca434e819902d638fa0b4c1691082038434e92fd165605ae106800f085905a66a48a7b1446118c50941338c4e0294036809b00be076c099872f028b16d463841339662229465885b51a92118c511412380da18dc31a8ba1025a074207dcac5025a51ea052c00900db25e40368ba501f612440918d210c6a1824052809b1cf9048e00b820d00da03ec2488b7103fa2c3207dc0a500da026c02f8123171e03ec6744123814a01b404d805f0936304409193750e6e0842091c0a500da2e9404d805f172203ec67840a580da2e94052849b09223044099810d0136017c087820d0246093c6784133840231c2052c06d00be2c345b894cf041a005c0ff406d80be029407c810d00da31d40b4813280db0294086809b00be01b40b492fc80db01b431a80a501f2026c02f8145048231c20a2c69d14462bd2036c06d014a03e402f8017041a048c099c4910c122cd4586412391360b9a036c0a501f2026c02f806d15fe288c2da814d002e083416a86ff0f421b9c2908123002e1f44106816b12ed048e09182d8814b026c02f8243014a04cc10681ab00da09542da8c47021d04ce0528243161a45ec39b809b00be07fc0cc40a584862c34162917b0e6e026c02f8017014a08340cc947d29ca088c110832d04022cfc09983ab15aa0514314852118de07dc63d42438936124460882010922126c608809b00be06ac106825e835745ec39b86010136017c08782071b4653941cc83af12d606ac1218c470f3d098602f825f98ea093e97e8c708357026c02f81ab048312440ffd36d191506ae63a8d4918e102962d384e522f61cdc04d805f002e0c1c1068aff03322d9c19a945f089a112c052414d982e048e24d82548137048c0a6809b0866038204dc123029a189c0ed81ab0c0a0904091814d086624c404d93810bc5076e21989fa835709040a68123035604b44528c79091a2cc49c08a1e835706ac0a6c123034a05320d5c1ab024600246ee41ab83562cf40e8ccdf091a32e20d5c05f0356117c26882a1274506ae0918c5d092610cc607414d8356053402f81d10c1218a43cc876303b639c20e8c14d03a206ac49b9381122d06ae0a681ab129107462698c6c835705340918493035607442698df51c06227c17341ab83560746004892283572a1c5c087cf05cd05360d5814d1836124c63a414d835618fc0a6852503fe05a40e841ff824604b402f86270b6645ec8c580f907322d3496a809a829b06ac091812d029a002460b849319e905360d581ff22f603e4224805f049e001c0cb87990f2e1bdc3bd8fc70b4605344798260829b053460b849319dd053600b820d0299093e0d581ff0c02133491a41ff8246002449841ab824604b4266805f03fe1824127860123f645ec224918b01f2016c1cc83a7075a043c62788810bce06ac12f809b04c32c3c087820d299e2dcc978819684bf043c106805f1626))))) (q (q (q (ReplayFast.packedGroup 6 0xaf411740c98626032214ecaf315ad063e93e83131476000c64d818f046a3a245cb429b8522193406942999b3e236414bc7db120d053e1d5814e851b0a340048291039f196c32c81cf05522a6c8fd85048523109432c428d8c3e032c1418621000e179c8af92ed0aae0f5c098c61f0c32326c310831323a204c2141c0cb228e17ac2f38557272635b2065c009019614bc75a42818866081a0d9c30b036509f60368799003217d43bf872f1dad07a624d8c6080db01b400c81e90c121b9c63c406d80da098e1a6826280db09f4008806c84fb521400c804b03d2181c30486030dce14846228cfb07020c02131c35f00950986113810e833306642e485d520fd096693b8f4f09021442005c00b21ad08ee00590d4841f002c2214205801641aa0cec00b20cd065e005866c8317002c3334185801641ea0bcc00b0cdd015602a8c088193021464d407d9b4201f205cc4ed09e22e3a05bc5b90cd502d62dc821b2406442a056c2d50c7e1bec3b3800c81573214055927d190502ae05580ad016a0adc0f840b581560d4415b810f2726212c6b640ad8c7631f2055c0ab290a02b40038009019102b6a4280070c4e47b448382270626081408780ad05ee09246ed91e8815b2e746868075145d02ae61b9485000d029e07f82d505424782045ce5b1ce615a473d40899a3e28d411a8ba6810f18845bc4085972e01d45144083884a3b7203dc26f0cc645b2006c58526c1002e041807b010a1e6400581e90c0e22b4483807b010a1e64043800b81121fe404480850f721e643888703014e01ec055800b017202d4305862901160ce498992a7001a158c05682dd1cce45ac23e81190d5a1d6c90f8513022613ca006c0850e06029c2cd800d001602e405a80b70b8a1e1483486d30476444416e40ad80f602143cc833d1029022e03d80850f32022404588ad067a205404480a7197a0024053807b01922082045c0890106241c4104089810a1e64053807b0112022c30586290b1e164c05689051122002406e8c44815b02ac04287b70117022403d80850f32219c0bc843310ba1244430408980f602143cc8d43115a020c4834087832e07a430488e0810b20e4056874f0dee1bac043808b010a02240ce8185041e083416a82cf01f2176c3fe88270506062c44e420f833a01ec37580850112083a0c2c19d00f602b4375808501120614107c017114e258441341858732083410788a70d72029c055807b0c4e0024451818522861f32107c07b0dee0b3c2ec910b0dd61d8c042808912c2153400c8824833b02b403d832d1132124436c88a2815b02b4449418b8c7e12ca056c0ad0116021c3a7913d0d72029c042889d10722ed402187cc815b062c0568827041a1bac042808904f9062e45386eb010a0224413896124421fca0bcc07b0c0a065c03d86291a86017c46188ac815721ac055807b0c76229a055c2b7015505d625b932882a7002427340ab82a614bc2d68eed00f607c4055801704ea42ec6ea9227135205d418f806a82eb021c0428ea31ba23a9a0a9c07b0f02054c9c9801682a701ec02f808b01123e4a056c01700f5029e04d807b831601ec053882300f6029c3f6807b014e22dc0569039104902b603d80a704c202b441591430d76407c45b910b1d2a08348c1882c815b029c03d88b7015a02e405a80b7001220b481c8825219a0af43f688ad1d2a085c2c282350c2a148c37d86f50ece1b743b9870126c2353412c856f05c618e41f1872b09061442053c261010a0224148820f02ea074c0ec8811014e1af40ce8009102a25843f940a78ff209840438085014e201c5da87f2814f09840538087010a138428f84e90fe605e4406815309a64f620bcd17b025a03e444b882082eb083c1308087010a098c0bc817509a6136407c880d22f6201a131c20f05221fe435d901f04c6083488587f284c71aec80f820f05221fe445b87f322c2460c40a420f84c2021c0428089041e098c140863f02f2087e35f871706d1083e107821304c20764586820f042608540048846841f0a4413080a7010e0214044827d0dda1bc480f86bf2286098c0e9820f176a087c16a886110b203e48bd815284c7067438a8368841f0984042808904fa1bc435f9143033a1c5437490230522029c043808b03a62c3441a8abb10a204b4421820f227a05ec131883c843f0af404280890426087a03dc07b24fa22da107c84309a61f2a03dc20f014e021c045808500f623bc3f58297119a44f43ab86c105190a5e14c807b11fe029c3f5820f11de134c043808b010a238422084b30e9a1d5c0e986c102f6098e07c815280f70a64451829700f60a6c3ab86c1065a021c0428263176a20e214dc087011612d444c4263916e17f432484e1112501ee14c80a70fba098c3a9877900f61f948a280090fbd01ee148807a84c7083c053829b0fb101ee131820f04de01ea14dc087011612d43ea429984c2098c10780870116021414c88ef10ea07643a6844111c10a66043808b0316450c35b902322ba0a5e107889c852750b425c9352852340e445b428d976a2142145c26f22da12ec2d74261814e1f3212fc4db219d083e45b85fd041e4d8c451420f865a09820c5c26310d5054e2708d93207a44d47ec851f097e3662053c8b704c609a412f889d014e20e442b815300ce224c043808b227a1d4480f88272852) (ReplayFast.packedGroup 6 0x7244fb802702e60adc5df402793e22bdc60881830082305c013821704b208c45af423b88763a1a118d039030505ce0c1804102e6009c60b89f103a229440b98c17004e27c42c288830d1d07ce10b93a4839b17dc62941c98082060a0b9c173099a060c2fe915314f905ce0f984cd0306010460b852313e216140e48405219e2ba41978749077605cc49941c993e2060c0208c1724a61dac37f943d05761bcc38c84cd080a433c197823b050a253c0e481cd066e08c465b4285899a060c2028285177d08ee5a88285128507ce4f8818305f6010460b419b81420b148b6914b02ae13ea0c1cc1d030608ec0f9819b0bea009c2a08ba500da1e6445a877e83e730740c1823b00be0a1c60b8ba500da1e643b1829103e62c4c106922f160206940874291983a0a1c16c8c16850f002411dc23b182e0a4414384cd198237cc143429183060a1c1038df2850f30740c182870bea009c1488bf100d90a4660e818300be009c5af860b08ad0a1e11d8c17030600aa11dcc1d03062e9403687990a8217d401388b50efe09fc0338df28307060c60e8287047618045ee8c0e850f30740c1828705220a8c2fa806d0f36009c164873911062a1419b8677177d0b669c089f0859329f4266933511410a8e60e81830c76305a148cc1d03060a44143806d0f2e3f1c53e89f7182a2a143fb8043066e30643558c1285230a1c0bc8a7c850f01b43cc8019182e1a0c57b4183983a0a1c03687a10e3200249468959182a060c6fb8bbe850f30745af8017041a2bdca6789f11186384a016c4d90059099e8b3895e8477305c12491e903c108461658dae83d352140c881ba836f010c61b4191810e47b408a418f893207a20bcc0291c61057e3418a88820f14ac29486cd02f104060f0893c81c308e402f4087826e002409b808702be18842ef91e903c22c3a043c08701c204dc09686191fe6188430f86030c9606dc24680ab18e618dc268843b020e04042c094ad151504062468aaf17223a4442d82bd0d52526c3d385290a56157c08080fd0e0208ea083c1910c3218840dd8b1504ce084409b85df1c62186431081bb025a187c64d81b7031e515c65d80e11d0a1bd49cf89970f82041a133c6190c4206ec30f8c9b036e063c09b812d28ae32ec4c482111d0a088e37a910a842318643108b79037703cc00341b7801204da070c137001204dc09686190c42187c0708c9b19762c845c48ccd02a62872070c621026e177c0dd81e109c60efc0db8a7f05b222a407041bb926206de21981368323179c8a5418f8a46149c69a415f810e186458a4087810e057c065ccbd0195057e0158282810f021c30c8c94810f021c30c8a0f0c32187c64d815302be10e4634415f8c3231da0a9c5110c720792043c619010d04de30c812192f20482093c637153d03ce15b80f281eb18dc9f440f385061e32020d41300720a0c0208009019344dc88b4041a8260102045ccd30115010681c800900720104035d38b0869010601c913705062cdc661862b00d6460c2f585e71dda42ec0208555272636cc8c19047294603cc064832081e32e4c6398061851a0182064c647230618ac85d85e921c900e665e802a806745cc88b402b805604c419692b30012140c01c94d91a360074019881d05662a6a01cc02b001234b2015c02b0192155c196800901e200e49768495050e4ab419040f1856e03c406481311b42002421a40f1819200ac2aa85570bfe0b1409380f125da0e247f793b105f20bbc9468cf9070903c61aa82c529ca01042ab82b7001217fc0af81372012055c07a80f101d635841644137850e155a093c2c5005606442ab40c9805615541d480410aae4ca4098832d25660adc06481270dbe0acc70394e706c10326064802b0012457c15140c98056155c19685550752010415b81310046346c6dc8157050e0c9a05dc1631b3500e60208557065a0a1c611402b8bde00e46cb82870bce14c401c80bb0bfe14b42f685ef1b2e099c06481b7026e496c19691d71a36058c01580eb01e204c415b8009079e054c1e98313162a309c58c8ef6819304c42f7852d007202ec2f385310bfe17b46cb8267036e04dc31580c8826f0adc003802b024e005a064c2b72566002406482230ab60ecc24a40c999360f5c1968e831b8e0c241e983130192335410840bb8bde00e492d832d23ae179c0ab8d1b0c564a3201cc131056e00e46d0832d0bde475c29885ed265240e409b80bb0996058c18f815f14360a5209bc32d0bde475c2f6928d0376346a05dc5ff22a60cb42f791d7001202ec17384e6817700e409880cf056e00240f785ff22a6368429885ef026e0bb428a84e6807317bc29685e70bfe4d0c296832d0bde475c2f382b70f4a37e401c862b017504c619681310bde179c1744131831e0024178835b0262195c148850482630adca4280070aaa155c91986591fbe04c2178c2b30cbe0cb4a28855701060a1c192418f831e179c19685ef05d3475c08a418fa90a0acc95982470aaa1e4ca4282b32566091c19693ed056e0024003818e853b0a744de42e395ca08d44e642c9810207bc09f42ad865a3fa46f88d9d03de2d641aa8322854717fc273915285430ce49c84299a5c650a20ccc01903310a5e31b9104851b158420c4153865a054c86740b7843602da141c0cb290a0a0c0038299052e0a34004818e845f)) (q (ReplayFast.packedGroup 6 0x12c31590cd13ce17a45fb85a7123a14420e1d03901b9069608280dd28262fd20cac26f1b2e368472e41059616041406e927d190a06540f98a04833318cc2fd93b4832b037481c8b6e82e3066c1c9410598fa03a602080dd809603746428c8300ce07a206ec02901ba04140258c8301d2001c0b8827902fe47a40ca417180520414641804b02e238c40ca8171190603740748cbd000d065618b8d0282e3041464180dd01d2001c025817f157104160148c8301d2012c8f4824881d3320c074819502e201b43cc8763003204149454195990605c407485b70c9609f413c859b0096081c00481a51bb903a654681710b3600ac0ca85b501d10656014804b23d2320c32581951a06501413e419582e2166c64186330096019c13f81c282e300a40b8804b269a00a4025819502e2320c03687990c6617d48f4827f02fe289c3bf4195805221fc0254171805205c4a58804a82e300a4641806d01ba012c718817117f22f2404e8bf282e3320464180190c0a0466a0b8a84820b085450240dd990618ec06e8c7d00960adc0bf40dd98fa0adc43c804a814f0ce437a86f71f8e1c445e192a6809702ac0258009014e06546889039020a43346868615145e08d459982bd0bf6262c06e811903320ce431684e106ce05c433c41959616037408c80a7032a28cc81c927d13b232146aa81cc832b04640538217032a072464d85230b0a02ac3198e9d1a25072602581c903c610cc01341e3832a029c47581190096164411e8d1d1d3a1a3a0e4c195042e029c5d188eb023207246b48907190907260538e9c832b17dc06e8119207249f48668c850c6606545cf898d07624ed20cad27d190a18cc81c811903ca1614745868e8233046451381190082029c0258abd0b72065208cc0a7190600a402580dd22a6138481c804102322814866819916de07cc58541999666262c5ce8cb51a1a03fc11a862c823349f464240ed873a009a053c9690232006458580ed021e08340538c5e8233012c004811881db012c07681e100da00643cc810f041a2c2c37b87630afa0b3c07c85d9098a364a076c04b0392012c076804b0012012c27080290232043c701820d0332454c51341c980122cca0cac0091a2103b6004898a8097012c076927d032a2b7c64280dd161a24e43d68b24832b40e402540ed809603b40208c7c81db012c81c80ed0dee1c44025927d190a037455d8b6e81db2dbc025927d190a037474a8919145a28843c4404b809603760768bcc809731ec641804b01ba03b406b8c85023201b43cb8fc7032a262c01d8929150a464c4c0419580da1e8438c9031066e2a142488cdb00762aaa06ec04b0f46037408fc49b004d012e076804a823303b404b81e1173903b608c8c830136004407641199f6603b60768b0b023207845ce854f00be047c66440ed81da0466a098c8281db2c2c087820d001204645b794cf00be03b408f80270b0e126c6824119805200242739234820b01045ce40f7842a096a074c59b151a00ac63e40e186aa065206bd485021e001c0f480d7044d025e16b81e117a2025c0f482d7000e043c13080d78da20a3c36c409781ae025c16b81e1021e08342ae8b470cca533a06bc2d703c2025c64b80d705ae001c04b82ab0b3a0b5c0f08d3301c204542f384210b5a33bc6b7835b0cbe13f42488d1e81af153c16b809703c22d1c5a08849120d025e04b82d7000e03dc93b82d7020a078431380d705e610cc07440d785ae230c32582d703c2189c7908433138a035c61881fb021d04160f08993118610cc92b409785ae025c19c860b2752157431388f6812f182c0f080f70b12025c48d40f78c1618a415087a0812f0ce42c4810f041a07b4791921f0e221c4c38786b90dee1c147e3910b0ca6158c2e185c106ce0b74161847d037228d424b84ed033a046435286b102a22e3495f8097020903a668f87ad19dd00ce8d48d9d028100a60748033004e17fc2fe802905e635743fa8fe71c2200841eb88e8805303a401985ff0bc217f494e8ff50b563b9c6ae805f0052089c4c48d4a81d303dc1bb80330bfe17842ef90db1e52108c01a80290aee0a9c84a82b903ce03a207bc033004e17fc30083b51c5900ce1bb803281af35e474c403381ee00cc2ff85e10bbe17f40f180d7039200a41138989085e378407488c10af608ea0e4c0f70391035e07b81c903c603dc01985ff0bc2177c2f285fd0052089c4c48de10462033c074823b0af6243c06b423b8bfa326c92087aa8463078c15a8e0683c703dc01985fd1c020724014938b215e4a743ba8c9a839300a411840f781ee006411d804b1c0217844cd40f7886618042ff82491af100ce2f08033227e03dc70086a081ef00cc2ef80f7085e03a446093f1039103a6322830b01d20ac412181e306f108ee1858e0881ef17fc01481e68067026c2ef85e50c8a08ec219825901ee0a14019829b068e45cc32e40338bfe00a411385fd131234fc3008281006633cc5978caf11962aca142c5fd191900ce2f2864509de00cc6f242818bfa18046808cd7091234ba07bc6010bfa03da12cc029050108ee11d8e010bca19140698d6f05520c8211dce0101a21a82074c5ff0bfa089c07442318bfe17f44db41c98bfe00a411385fd03ce326c4c48dd71bce158c6f4418386720af425e41738bf213b411d4027804e43340c140279832) (q (ReplayFast.packedGroup 6 0x1e04d800700aa32f40bf400780be079c04d80550046004402f9137166e01bc139938b0dc630fc4608627000e005c1898bb704a501be008805f226e2cdc04d8055065e0c84036c5ef0b59017e0088055065e026c13782b3056e386c2f7914a80230154197823100da1e643a78055065e539c162809b002201bc003809700be4f1419b807b09d20dc43f0405f813a001c04d805500de01b43cc874f058a00444e2807b066e4ebc0a5805f075e505204ec0070136015403687990e9e027413a832f29ce0b1400889c500f60cdc9d7814b1c96017a03dc06d0f421c640038ce100f5027603687a10e321e643a7809b00220b140378055065e0c9c190814b02ae056c19b804b0b5a16bc67e85ed07fa2a4489e83651791025e19794e7058a010c137916d0096052c0ab914b121616bc2f68a9107fa39fc89e84b1199e13b4630406f80de015419780070462053203dc365181101be540805580de00e403d809b00aa276c037407b80f601540798097000e2e442488ba680f701540f4806f0136001c270807b020a043c063822080f7098c02ac06f056e001c03d8055114901ee03d806d0f42001c04d806f04de0b141968055133230249b886d91a49015604d807b00de2a1419b832d058a01b43d08719000e33841b28bed00aa0a2c0e1407b800e025c0378b9102022e0c19684910db22e9a037c261021e447c04d405f809609fc4e284af29d632a201dd0bb0bce14cc0378ad30c8e09da00cc77d004d005e01d809d00f60064287803b040e017c00b85f50f3a29244dc89210b6e2f1444787990c1601b44f1409da90a06ea01dc0171422032c01d407b807632f403d4017807600e400b407b805600ea00bc019092e00ec00b91f700f600ec3138913030e280203dc019023e006403d882900760b9c24b8a0080f700ec00c84d70e5e126c7338497004e0eb45004019803200ee0038a0880330024503400f839a0a02003c09d001e001c19686d90c762f2c2488bce800f02741b18007001e1504a5980d6800f001c04e800f065a1b6463c8491191d001e04d8007013a003c0b38a85066e33841368e3d0032012c974943a80330b14a72803b135e01ea003c5410032001c2198248813b003c06e809d0476046404e801900da1e643b1818f041a4a2c0708c6682330274007817900da1e640c7820d00321d8c945809d02322c4c070c00f0a820cb416280e08233006403687990ec6083494582e1001e1bdc2a08643059e25c415d832d01c32a148b6825b01c1027600c806d0f321d8c0c7820d251618ec39d86f703d2003c0d2811917b22bac5e78bd5043a02744a84119831e083400c806d0f321d8c0f4928b0dee003c0ef8b1719420b3c2e7811883bf063c0d2827f03be063c106801900da1e643b181a52516003c3d081e111aa118c2be41e1858a2c3458985cb1269077e106800f066a006403687990ec64a2c13c82c503c22c3458981df049d0786162800f066a01b43cc87a10e321bdc167857d0bb603e4652804b03ee2cb42768c6e834b18ec00c806d0f321d8c0c7820d2516003c5e48c6100da1e6437b87a1003207a45838c6b18ce0b3c15d8a8504de0cdc9b892e912ca010c025418f834a009c0c7800f02f2043a0d2c433034a003c08790f30a82012c10f85b5001e043c19a806d03d21504162817103fe328427689c318cd069600780b3021d0436261804a817b233c025403b985a02f2007c00f0075036e02591d9156900ee2a08260801f036c007832f046207a42a08249007609fc00c8aa911621cba06dc32f021a378c12480db290a0924036879b0f32012c1628019007617d40f081a50c7e07dc54541e1852e2a3a007c4550bea003c0f0801900da1e64087820d05c2095455f8b9b0efd09560f0806d0f321cec37b8019295a249410ec54709b22a82007c32f04aa09ec00784df043a012a13dc32f0385087612482c500da115413f81e9094a09f410e81df1c5d087e0f4804b04fa377494084d127022802105c48b004d01e62208be514721ee40a5874f041601e20bec21f04f605f2151c3472169087e31f8889043e4bea150c2c5008645b4025814b06ca1c44387874f1f8e4cb43c3429194c6273c57382fb16910a1e93e8921035210e4515418b83161ca2014c02917b50a16014853e850300a459c425b8052205a12cc02918fd090e014934c847700a48f44231805232ca0fec02926b107b601482c683cb00a41b941e3805248d20e6c029235d07260148fe2838700a4324418d925a526c095415fa9ca09bc610818c800f001c013810502be037601480dc82bf16340af849903d22b6c5c58bb914d1057e2c6860b0c521e6424c815f160d037606e81e0834b2c5c3418a98800f04140f0810d000d03767188248800f041412481e101ba001c2d38bfd282a0cbc8f385ed108a015c2d882751cdd041606e810516e6019c04b410581ba009c082809709322e0a082c32f005232cc0c740e990c6364a06ec1e701d218ec0138105034a043c106849b174e0374a6741a5804e04140fe818e820b00a408284e32009041608280e90c76017c087820d299e2dca082c02906621924007820d1c4e03a431d8627004e12645c18901299d03a631d8b0e81bb189c01385930032161c02f88c3146e02ae00482f2809703a406e9413038606940828aef020a2d5c055863301ba) (ReplayFast.packedGroup 6 0x3f742f4832d23ae08fc0588043086610bc03f880300b2024459b81c713e6076a048c62b0bce433411f8fdd072e452c9944059865a17ac8eb8321272e05741358059072e00da046c3eb1bf9021e7ff8196810707dc0208b0e80eb079c0208bd080e32ebc5658c05045e2d0202fc2ef000d010e021835b00be51dc47a405f80be0cb4021835b019e00bc03881cf0cbe17ac8b94071805e010c1ad805f0162021c32e850109cd017e021835b0cbe030408a85eb019a020c194900f00e1010e0178043018603443268359204a179c09b865f227e141400b84dd21fe01d4058915f06b2197c8128cab005e0a940778227058e0c4c1328b7e8087017c04680430d323724014865e811b376411c4075868e3aac5b14043a4fa00bc103805f1c0e009c02182c9002e0a0c13680070b060b1c97e405f805e023c048808d0b3a47b49d382a300be081c0f7927d002e055c130824f0492095412986350b6e0af426b902903b22d1475b405fa3da04c4196920680b305d4207405592ca122c4b3404fa0ee0062001c04f05a6000a027c21300ea0382021c61f0c56098c483402f825a012c93e81e9088200bc10e81f704c600240038043002e149431b85a5047a087a017d27d0012001c02180170a4a04b4025863702f207dc0dd81e91c7a08840178055043d010e61d812d009649f4004800703221b640fb81e9290a0874220821f0436010c98a865b062a3972021c12d009618dc93e861f05920f44111402b83ee086c10e4029866e0adc0a380290086005c31a802b000e17dc2da80b1296613340db4043828e06843688f210592010ca728355009e0e4c62191d502be16bc754840705263e2a027c029065a4fb40a380290da2068402194e50336174c65e832d06a60d5415b93de8087051c01486d1056e01f402180670146174a021c14700521b4415b8da103420cb415983931c3617bc18e85b1119e00e43d84029828e0cb419b82b700522be40218cbd000e1b44027863903ce047c11081f7019605340f98171043d013e0218cbd000e051c19b82b7009e18cc05f82dd01e5013e0a382b71fe609fc19b827a8087010c00b86350056017c15b832d034200a414a809505662be40a3804f00b2386c03e85f1063a4ca426540599bf203740da80ae809f010c00b802b000e149431a805f056e0cb40d08029052a02541598147066e013c70d80dd028e010c19681a1066e00ac02f80170c6a001c292804f064e00a40fa80b0809f0aac7f9827f05760b140e581050356216c0794043865a00a457c8147039100a60d0814701660cdc15b804306b60d5c09b86d1002e00ac02f863505120cb415b829b185e04a4014822b06260164027813e808706840a38337014232f415b820d017e3c8416480070a46079c0f0811f044207dc306814d0086012c0b984ed05760a840ca414d83ce09043e981ba817f18cc2ea82a701e6053437c8043017d028615b8337028e00ac13e805f051206841968c2f01420c740e0427b9faa079a050c2b7066e051c015827d00be0a240d080b3201209ec0508e5285370b3442942899fe609fc0db427b80560b2c11541cb80960a4c14081ab1d0d0706025802b00be09f40a3827f03420cb4193814b05260a042578deb03ed03767f9827f066e0b1419386411faa052c36080dd023605ea0d0c0b305120c7c0e0826f00560cb40d082b7066e005c266805f0c6a0bcc0fb41c986b604dc14d41c184de00ac02f9327002e18d40a38337056e09b40dbc1e7048240d20a3c0b3056e051c1aa81cb062610cc3ac4147828e0cb415982b706c20b145a5414780120cb41ad82f5240e310a059c337056e070419682f1166e051c0e480b1099a074c15b81ef007202cc0db827b00be26fc0f34147865a0acc15b826101a60bd40f78067028d0bd698a86d9010d0bc60fb81c1056653940698357056e0cdc17881ef05ea09bc21085ae85eb00e400382b7002e09f403385b504fe0bce19f81e685e30cb40e442ef8b0a032a176c0ff03750ba62fb81e92156087a173c363002e00ac99380070b6a019c171c63504da190438c824105c30da40f342dd842e059a16cc1d902f9001e0038c9485a7001c1714085800e02120aac00702a906ae00381aa8483001c120405d800e017205fc007017d0b260038c9a858f001c4c442c3800e2b8a158c0071d390aae0038cba854f001c68e4297800e14f2149c00707a50a2e0038d62850b001c6a9411b800e046a140c00705a509f60038d3a84f7001ca2b4277800e511a139c00727e509b600393c284c7001c45c4261800e213a12ac00710c9094e00387e8849f001c47d4249800e21ca118c007165d08860038c68843f001c5bc421d800e2a5a0fbc007162907a60038c7683cf001c5eb41e1800e32320efc00711650736003891e8377001c4b941a5800e26420c7c0071641059e0038a4a82cb001c5534159800e2b1a0abc007106505360038c0c823f001c6514119800e3402087c0071a5d04160038bbc8203001c66b40f3800e2d3a070c00714e10376003895681af001c4d040cb800e283a063c00715650276003893e8137001c4e64097800e287203dc00712fd01be2c1802680bf001c71140558c420d5c9a7887d241a0b14196925b026202c425f8293050a059200bc007193d00560ac804a80231124025400780aa0cbc003801503d1)))) (q (q (ReplayFast.packedGroup 6 0x5fc34b827f18c2001c6ca83fd09da16e40c7821b0c822a940124015815e0052025c8310045005602180a3002a024c06080c3018a008c02582590a11005611d80a30026081c036801501923a5c069406d865e4f740368326802b028c0098207014e0cbc1088dbf0a92263c6dc8037064e234400a40a7814e02ec069415781ee18d4220821f0c2e216a0a6c5250b6a18d41744013808605e400941499306087a009c039000e052400b85250026028c05785f7065e0a5c0148323296617c413f80d307fa45c20a4c013015e0cbc0a64013865e004c0a4814d84de00a4192414981ee004c08f8039000e0a5c15b802924ba07dc0f38199043d004e0a5811f0072001c0f084ed028e0a5c03380130441051e0148ae0809702bc051804a827f0154496413d81e603fc06b4091a8260244110813d282603fc0fb413d827a504c0dd413d81f21c3415a81eb09c60ccc619819e812303e402186ef207a02440b4405fa826385a019c05f219a00ca046c0a10219022644a857880bf0e64019805f01120ebc1d383f3019610bc21980071fba010c033812d011a0a1409a8633023d04d602a81f7015717dc112408d8b3a0adc05581b1011a00da096c007042e07da055c59d062602ac01b822b118e091c7f482ea81570c4c2cc8043006202ac09692b928e904b62ce81db06523b3c113890f118d02ae018888b0a1649d2044c05f000e03a4065405f801200cc47c90ff10e21e4c1d980330b3a07e41049284806700cc164805f01de032a02fc03305920eb402f4033815604d40198089025a04f4277927728262f4c2c2941313c904f65038585191104b601980431422161464e4089806631cc2c28a02806704f431586030bd6504c21783f91cda010409a80ab101600cc0448bcb18e633945128b29130a0ce411a82bd1d2500ce02182d7148630246998b471a4a266411a82bd03b20a641b38acf066e02c4159925b08d600ca044c04305ae04fc5ff8b0d011249dc3168d7301f204b209fc07509de49da09ec135015604f409f806f146e036c639413f808228d406d8a24827b010402180ef01d231cc6998d1f09de504c93b8c04826b40e409a8041026f2dcc2c289d2826b40e45ba4131802204b6050846e815710cc0558631282618ac3e2861d02722a0c0968009026201bc07789dc8263277c0748bae825b13a493e8009025a01bc0778a08825b04b460292771a6504b60748a0a822b09cc08784eb023103de26781e0816f07dc10e811f0c6602da03bc3dd00ed03d61ee83c4804f0f9c01340f187da009a077c58b004d03a62c8802681c30f8401340dd8786009a06dc48f004d012e263804a81a7132402540c9880e012a05fc161009502ee204804a8167058c02540af82b6012a053c44f0095028e26f804a81431374025409589b6012a048c4e101d10236a7289b081031854813407188aa01c203fc041030d01f626785168017019400540738c6603d43bb407180aa09fc268833304b6012a035c1f703c206ec02a81e7048201840be405380a6032a030c63300b3010c08f405584da0a2c03082b123f6112402c81ed00aa285202cc1f7043e0af402c82b1051609b4266917b01f20b440f180a703cd0186136800904da10cc1648007004e160c16480070a460ac4030828b0c7e08740fb821b0a961dac37f941080c31334058405984da0ac4096811e80ab113c0fe401f8eda0b52002d413219a08fc02a903900860164318801f086601ac09a924100e20184039800501923e2a039cbcb14560ce44eb4071808601f47c58a03000b11ec002406b80aa18ac2f48fdd086603ec21786310276504c866823f207201fc09a806b0082089c2f5804323ae200c1578f8b00e627142c2807080e7179c4fc913701a609c489f803726520e5a038d1370bce010c069913f26520e5c2918f8b04e200dc05d942f09fe036a035c0410c56179c2f480430c8e490415c9137227e445c7c59329098650bc06d81d11389007e81c90cd00b218c409d8fdd282608fc02a8fe701024a9409e801f00e601ac12580270b16050c6bf862b0bd211c402080710ce2009c2c58043011a02441148c6b02de0ce40958ef08123122c6b8407180e2009a046cbc909162f2a039d039219a18c409d8fdd0c5617a42388027282608fc02a806b00e601c68dd807080e701042f1804304d2023403989e4811b287c4f18287139d01ce19c89d280b3282c11f941300aa40e47ee80410086016421980271fce02040268d93152646ec0388073180a2ebc19c8d3280e7009c2c88a65042a3d6a038c08d1f4a0f7c7d0405998e60164266827f158218c202cd41300aa40e47ee804100e6010c31586310bd204ec238876900b201c46a88c9d0c66190437f818109122c345619161175101c60218071012213bc04a848917910256319809514de297c52c94a8812b03dc99986da81230a440a48ad080e32c340a48ac280b301040218c05175e34cc19c807080ab504c000c63102763f7431585e908e240e48669241047e02c41968041008604f409a805901024a9414a8001086a34b46d080f11ae2009c866924100860154247819280ab3e2c1e1800588fa0b92000c0270a32097c685804b00aa000418f80f11ae211040488f8b078613c41ca848b000902466ba8b7518ca06a4588405580aa009a02cd0390c62433431585eb0276) (ReplayFast.packedGroup 6 0x27d457c800108d6310c1358202800311b48cb80fb08e249440018013001243e407c80a10c8e504c0218001219a2914481862b009e17ac2f3861d0fe204e400c83fb002a2cec1a285ab003a005c128401d800618dca09801d127600940ff949b174d00762c28b5d0a262c340ff868e80333ca49648396802b000ca0980f9008600a405290cd07f62cec2d58015003a008400c8921147a07644f74029923627ac51a89dd14864a8c4e440218086007400c8a3d00fa28aa00cc00328260064489401d8b6a283200cc9e518a601cc4f040159396277c52389ed147e38140cc40138c62000a007c0030042003c86683af08e2013483b400f802611c4026800e8027000c6ff84e509c20074235805100be4684315861d1ced003e001802100b6433400c40098082000e0538002800f023c049400383d2001c0048015043a000c01481e100d603e410080da800f003c053821d005a001c2fb8055002601640f484f10072110409386330f4e1d0c307802b090e038c811940700620cec19c81f700ca17dc32086ff0436252c05582cf008e0dfc15f8087022d00c605380308027000c0218013050900b60218003002600a400885a7043a0164003863300aa00b4014402b801e00aa01cc00303cd00ae05380590c660a140038039005604d201cc0590006010c02a80070072090421980e1016d00e61428633000e17dc00186410e320b82018c043023e000c0f3863300aa0a1400385f71fa900b605080110b9a07da001c04300520adc0018031002a015401c832b007609f4016403b8d2e022402e81c280730adc0018623036500c601482b700060a1413b88f90071000e15b804b0052000c8fb803b00fe00c43c54003809600a41e7814f07ae0b24065800303d20374161830b1e99000e014804b079e49040a783d7059201b4001808501ba3d32036c02900960f3c0048043029e0f5c03680a103c901b608a8a45059249040f4821f01ba05aa016c02d03ed00ee01d91f700d900ee025802900760eb406583b31c1a155c897853311b23f9c1b788c680db012c014803b075a4a3485d8dc500630cac0f18031014100ee0148e0d0ab6155488391f7021600ea030c0110119012e00382c905de012c15b8284809700a415b82c70592001c2918a5700960154689405d96760282029c0cd0eb900b610e8053043d00a60908221005a07dc004812d017600240038029012210cc03880e901da1542016c09b00520adc02181670c6602ec51d800901220b1c09f8009001d00a60fb801503ce01740148ff3008602ec016810118c2025c03d402d805a4ddc0d2405d844207dc00480070052010c05d8061001e18cc02a8029008602ec055821b00260172030c02d001e035a014c1e7002a0e647f980430176015404f822100c2031404e80c3005201b449682d904260732036c489019100a6021806d0c6600a2061c489018d00a602a802926ed027602180f3013a025e319896f0185018604f81f700120b1c02a80970176018449640c98c660462062cb0d0086043c31981a502b202ec4658d7b000e08342ad40c38e2237da060c2350f8d02ee053828500120482053c2b7013f010c00940398696230a014c0ff05b1005e63984f10f5d004e01480490072001c0a380170b6a17dc00982e28093025405840298052029c1628d9704ba03040a58039000e051c00b85b504fa17dc0098055065a09e408f81e70c821ce41b586c10e7a16f42df81f700921b64173404983be06ec02a8097044206bc0bb817b125a01240ea81d7013d029e01c8007028e005c2da827d002601540fb80c3017614942da85f70c821ce405386ff256a0522061c1f70072001c0a380170a4a16d419686d902ae0b9c5e540c1828e005c0148039000e004c02a925d029a07da05dc05502aa046c0cc806c814f526c082409785da0882036c13d0201012e31b80a103c500c601882cb202607ec7079454806f202452d81250256037c4ae402580ea25b49728b72804702943d3818d1f8e273c4de93131375005600981f1001f0304009832f000e08ec053800f0086005401182c70b7204442fb86370e721d94a53811502221394093814b0346368a011c06d017607da007c0130476081c0118043009600dc00785eb058a36e429a8f210d2e4f741c6857e801f004c06080070b7208ec10380c3014e008c00a8043009600dc1168a45022a001c2fb82c70d2e3d441fe8313004a10dc0074023859208ec05380c30026081c06080070b7217dc19780430046005431b87a903a21d5401b80c500da10ec0b3860d1dca025c47882bb04cd025e11d80c1012e2c3201bc031006a00da062c23b014e001c06080130186005431b8023040e349c29d80c9018a2c32064c99f09ca1732062c23b014e001c0608013002a18dc2dc85f70f521d5410380f309da16ac1fe94070461030e11d80a7000e03040fb801313a2081c0218067035600541408115043e18dc2dc85f7057a00941fe86971dca0b22053c0a704fd024e04980d2814f004c10380f7035a029a01bc03704ea33f2060c0130439029e19780af00222a54272832f015e029c1088b65291902ee009821d012f00542688637012e001c2dc821b0156118c4964097802607c2036c01302ca005431b8097048608ec0bf806d04fe001c0e882c880db010c080801302ca005431b82430476)) (q (ReplayFast.packedGroup 6 0x13840048085014a00948cb8033289201f403d802f0162089c013802d00160492000c0250002029404d4001800e000400a80cd0162024200ac001016201f42f580430035001e000802508de03ac00380b100ce51540668090800f00940508007002a02f403080b3017e50ac00e83fb075e0e9c9ad84fb1335007600a80610142029c012846d00124f4a00ac015003a0cb402180530121007602188030bd601f200dc02b011a01fc6b78328802700c49d7400b802e002c0028c9080170014505800500ba002c00281f31621004600b8bae8017001400b8b74800b00ac0058005001204da002c00b13a6002c2dd85c10b8615740238005002250ac03e85e7086616ac5c38b9509122eaa008c097013a000403a80110126007421880b916b9001603e85e9000a000423780a30026029400d801d1eba3ccc7818e5101b211fc102401d8012089c14781c28037000400480b11499001603e85e70012157401a804b003a293400283fb011600f400d83bd070e16ac3fd8bb08037018c217801b00ae310c0a181a701aa01da025c0090fe2348c0254035849600d4073804b800a013a023c55d1e5200240058047000201f405885e9044e04ac23780a5004d011e2ae924100120ed42ae8f29008e0014078808a808f3eb42b48f7c803b3d142b48f5c8017007400582d70b7615743258b1300120154023843300722c342778059011e49042c28f8900a602dc0484047803a002c2dd8b130012015416b864b00b2011c05b804a808f271c06e8038803b0b5c00585bb1626007413c83390aba490404882a5055216bca15828c803b0ce400585bb16260d943898705003a002452e82d70aba49044d180870d69007616b864b0566007416b864b19b20aec044401d816e268a005c047003a15a42b1800b0a460af42fd860d0aba18cc035864f05b602543c78745090e00e204ac099086e00e40618441014202547898013026101ae023806b0f720af4381811d007101ce14f910a80d7002c023860d057a18cc2fd85230f1e1bdc8ff80f9013200e42208130808f002c29182bd0bf61834319833901523e5c93b83650e221e3c24080ae803b02ac00e800b0a460af42fd85bb00e602ec19b806b15c2011a061c039088210e403681310022004c23b84791e2502ee306863305be1c0c383878f0ee615bc23b803880e701cc005409980da10e401c40738b0a019200ec00b057a17ec31991610b72086c37d86f5203e1d9c38083d1037a467c21b83990ac6405c39c84cd08b211b4036400b8b76007413c800b001201cc048913f0bce01f2005c339003a0af42fd85c10b86183431980bb0ace08dc0618f97018a407c3c1910b23fe086493b83650e221ae424081b901ca083c81f819d00161acc352843d088a0544829810311c602645c640c5867240ea061c339015102ee19c82bd0152405a00ec2bd0b76007405d83390152336205dc00905ae192c0398049016f2b848a5826f011a17bc0ee401d803a0024038401d803a0ce415e85fb0c1a18cc05490171f2e159c93b84810f1e1eda057c039015608d450140ab857a0ce430682df01531c1481d40a381460004053c02508dd004e0978012814b04ec00940a38272004a04fd2770a460ce41b282bd0c2217ec31987110e261e3c3828f970902245a04ec01300020fd452a40038146000a04dc00108dd01de03b867f0309025e125824d006a2faa04acff521d20432049c42b00eb00041ed8507089611b2007c00f00e9008e00780228123003c15c408f801e0a72046c00f166d02260078188810f003c8dd4003a30e000a042c7c5000501fe007938a80fb18ac001407b8c3a000a039c00f180d01c600789ea80db003c5e4406b801e2f52032c00f13c9017e0078aea80bb003c5e9405b801e2ffa02cc00f137901560078af080a3003c5ad404d801e27a2025c00f149d01260078a78808f003c53a4021804225ea020c021122900ee01089468073003c5e540378086284200ac0cf01a2109400a401180060284008846d074e43340a2942b00c1009e72880271eb900c60a59099015d00b67db80271cf50096736800280433174015802d0062318413f800f00062f243d681d913aa18cc0208b830c5600942f5861b14d219545c28585004100c6021800f164600ac5c58bc9005a31840ec8a1f001e2f24a068031000500b6001927d005a287c001802b24fa00b45c58c5d164601048668c6319a2054c17d844100922aa2018c6f71d2a0104631402d960e3174016800f179249dc278809509d20af419c851f03a6487c2eb870e805b2dac015d039000500a60018041142d0096999940c80432e1c53d8ada803b0024512401981da071200acdd900c1003ea0980028003000c000862b0bd200643238041240e13842f584e5085e003c1228014801f000c93e941305590006001862b0bd20064007800100821394270941321a208ac70b80148033000c315861d0bd649f405084e509c2191ca098019226e001480891a928aa385c08440198006010411380a109ca504c270927d0c56187401b80a9148a001400c83fb0066044c7b08eb91eba39447af847b1a2d00660019413085e18ac2f385eb0142191c59d8795006a470c8dd8320800b00140014017a19a000a00ac00320720104000846b09c20054a1887f502824684094401580020e9c2178647001e) (q (ReplayFast.packedGroup 5 0x1e015800b002a000c00381f300022dd2003c02b000250dc4ef400580020042001c001002e0172000c001000e003a000c0090056005400080070006001400c8b728007001c0218c96800300040038015001a00dc004800300562772001c009102601c400282792626338c3dc86f7273e47fc48d804501fa000c083843b003500060008007002a004c00e8041006e00240218633000a246c26c80ff0056300c011401d8002004c00380150012008400e892b01fe00240248043159e2abc0c1802b14d900760038009002a00ac00e8b730426002402193a5192d0076000801d0026001c004802100721224219805a803b03bc0158009000e005400e862500a1007600a8007005603bc00e8005042600246718b72803b010c00486251765004e015801d006e001c00a800900862b3c0928bb3221608d42ba86f501de408c380807d0866020467a85eb1a4a0cdc009401d800e00740048a08803b002400e800700562dca00ec005000e005415e82351a1e003a00cc2bd06720302006c0010052001e00080150a82001c036801f004e161410b8019001a22c400e823b00020092006c001000e01b400f80270b0a00640128001000e01b400f8005004e161400c800d0b6a2dac6338a85066e05b2006c01f000a00543068027042e1614006801d0ec23f1c32884e92335009e000800714010096015803a803f001c000804318d50076000827f007d001e0158015000e03fc00e8945008600745bd8001000a005400f82170b0a007411d827f16e200fc97e8ed116ee000c03c8b6c800f005400f801d0086085c09180270b0a085c2be85230c7216e42da8da9000e0b541cd839f0dea1bfc012802d00562e62016c4390bba0aec03e807b0bce2eec539913f011100963dc876f0c1a0014328856b005a11ec012402d8bf60b0421f8672804f085c05640258f721dbc00286510ad615b420d80690466062c07a401f803a00ac4e9401d802a007401b85230b0a085c0398153046a085c2c2845d0afa1b6c12b401d802a001400e8585042e054c384802508ba007a00ec005003a148c00a8027005a10e401c8ce30f92150c22d8198805b00143198615057a17ec3c7801b0f7200e42198be50099009e291802d016a009a016c01b00c9009e21d84390186009c4d6401d8a46005403780ed0266082c00e8005004a00e44d6801b0876009e3e4800301fe027a012c1bf0ede1c2200ec0ed00de148c0218a11042e01ca00dc00513062ab200ac9c1002a020a00cc005046a0ce498987c70f761764345401580862c5c01585410016017c00b8ad926261eec3b887091621001e07480188003005c00084330002) (ReplayFast.packedGroup 0 0x480170086000464e802b0006002c00394370009)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32770 : (runProg 6 (evenMask 217) (s32770,get4 s32770 0) p32770).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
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
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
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
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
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
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h38 h44 h64 h76 h84 h90 h93 h102 h107 h116 h118 h119 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u108 := (R u44 Z2242 44)
  have u56 := (R u120 Z2878 120)
  have u104 := (R (R u120 (R (R (R Z2925 u116 116) u118 118) u119 119) 120) u128 128)
  have u88 := (R (R u120 (R (R (R Z2926 u116 116) u118 118) u119 119) 120) u128 128)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u72 := (R u104 (R u88 (R u71 Z370 71) 88) 104)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s32770 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4147 u38 38) u84 84) u102 102),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z849 65),(R (R (R Z5138 u38 38) u84 84) u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1894 u38 38),Z5633,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6538 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z4491,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R (R Z1100 u24 24) u30 30),(R Z5249 u107 107),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2202,(R (R Z5728 u38 38) u102 102),Z2202,Z2202⟩,⟨Z3355,Z6886,Z3355,Z3355⟩⟩,⟨⟨Z460,Z4676,Z460,Z460⟩,⟨Z1389,(R Z5357 u90 90),Z1389,Z1389⟩,⟨Z2443,(R Z5816 u107 107),Z2443,Z2443⟩,⟨Z3572,Z7206,Z3572,Z3572⟩⟩,⟨⟨Z680,(R Z5021 u107 107),Z680,Z680⟩,⟨(R u1 Z1668 1),Z5466,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2668,Z6106,Z2668,Z2668⟩,⟨Z3809,Z7615,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4187 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z897,(R (R Z5157 u84 84) u107 107),Z897,Z897⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5663 u107 107),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u121 Z3057 121),Z6713,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z290,(R (R Z4526 u38 38) u102 102),Z290,Z290⟩,⟨(R u7 Z1148 7),Z5271,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u44 (R Z2267 u12 12) 44),(R (R Z5749 u38 38) u102 102),(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z3417,Z6924,Z3417,Z3417⟩⟩,⟨⟨(R u76 Z520 76),(R Z4920 u84 84),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z5380 u90 90),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2507,Z5839,Z2507,Z2507⟩,⟨Z3635,(R Z7297 u28 28),Z3635,Z3635⟩⟩,⟨⟨Z702,Z5056,Z702,Z702⟩,⟨(R Z1734 u38 38),Z5484,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2735,Z6182,Z2735,Z2735⟩,⟨Z3864,(R Z7774 u116 116),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4280 u90 90) u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z954,(R Z5181 u84 84),Z954,Z954⟩,⟨(R u57 Z2095 57),Z5683,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6764,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),Z4560,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1245 57),Z5292,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2336,Z5769,Z2336,Z2336⟩,⟨Z3458,Z6976,Z3458,Z3458⟩⟩,⟨⟨(R (R u76 Z594 76) u108 108),(R Z4951 u90 90),(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨(R u93 Z1580 93),(R Z5403 u90 90),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2560,Z5954,Z2560,Z2560⟩,⟨Z3715,Z7494,Z3715,Z3715⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R (R Z5077 u38 38) u84 84) u90 90) u102 102),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1765,Z5588,Z1765,Z1765⟩,⟨Z2842,Z6294,Z2842,Z2842⟩,Z3886⟩⟩,⟨⟨⟨Z88,Z4343,Z88,Z88⟩,⟨Z1046,(R Z5206 u90 90),Z1046,Z1046⟩,⟨(R u44 Z2149 44),(R (R Z5710 u38 38) u102 102),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R (R Z3263 u119 119) u125 125),(R Z6839 u28 28),(R (R Z3263 u119 119) u125 125),(R (R Z3263 u119 119) u125 125)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4619 u107 107),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1364 u28 28),(R Z5320 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2386 126),(R Z5794 u107 107),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3517,Z7069,Z3517,Z3517⟩⟩,⟨⟨(R u93 Z641 93),Z4997,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1604,(R Z5445 u107 107),Z1604,Z1604⟩,⟨Z2619,Z6030,Z2619,Z2619⟩,⟨Z3775,(R Z7564 u116 116),Z3775,Z3775⟩⟩,⟨⟨(R u76 Z785 76),(R Z5098 u84 84),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1821,Z5611,Z1821,Z1821⟩,⟨(R u121 Z2951 121),Z6374,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4152 u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z856 65),(R (R (R Z5142 u38 38) u84 84) u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1914,Z5642,Z1914,Z1914⟩,⟨(R u57 Z3021 57),(R (R Z6562 u28 28) u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4498,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u88 Z1105 88),(R (R Z5258 u38 38) u102 102),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R u44 Z2243 44),(R (R Z5733 u38 38) u102 102),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3373,(R Z6891 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u76 Z470 76),Z4704,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1393,(R (R (R (R Z5364 u38 38) u90 90) u102 102) u107 107),Z1393,Z1393⟩,⟨Z2451,Z5821,Z2451,Z2451⟩,⟨Z3609,Z7224,Z3609,Z3609⟩⟩,⟨⟨Z685,(R Z5027 u107 107),Z685,Z685⟩,⟨(R u65 Z1694 65),Z5471,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2675,Z6118,Z2675,Z2675⟩,⟨Z3824,(R Z7630 u116 116),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4212 u38 38) u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z913 u84 84),(R (R Z5163 u84 84) u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2018 71),Z5668,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6724,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R (R Z4532 u38 38) u102 102),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R u88 (R u71 Z1163 71) 88),Z5276,(R u88 (R u71 Z1163 71) 88),(R u88 (R u71 Z1163 71) 88)⟩,⟨Z2310,(R Z5755 u107 107),Z2310,Z2310⟩,⟨Z3427,Z6932,Z3427,Z3427⟩⟩,⟨⟨(R Z545 u107 107),Z4929,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5384 u90 90) u107 107),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u57 Z2521 57),Z5846,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3644,(R Z7305 u116 116),Z3644,Z3644⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5062 u38 38) u84 84) u102 102),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1741,Z5489,Z1741,Z1741⟩,⟨Z2764,Z6202,Z2764,Z2764⟩,⟨Z3874,(R (R Z7796 u116 116) u119 119),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4292 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z966 u84 84),(R Z5189 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u121 Z2115 121),Z5688,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z6786,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 Z328 71),Z4576,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1277 121),Z5297,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2346 u125 125),Z5774,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3472,Z7024,Z3472,Z3472⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),(R Z4957 u107 107),(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨Z1584,(R Z5411 u90 90),Z1584,Z1584⟩,⟨Z2581,Z5970,Z2581,Z2581⟩,⟨Z3727,(R Z7502 u28 28),Z3727,Z3727⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5082 u84 84) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1789,(R (R Z5598 u38 38) u102 102),Z1789,Z1789⟩,⟨(R u57 Z2938 57),Z6314,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4052 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4426 u38 38) u102 102),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1053,Z5212,Z1053,Z1053⟩,⟨Z2171,(R (R Z5715 u38 38) u102 102),Z2171,Z2171⟩,⟨Z3321,Z6853,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z415 65),Z4636,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1370,(R Z5340 u90 90),Z1370,Z1370⟩,⟨Z2401,(R Z5798 u107 107),Z2401,Z2401⟩,⟨Z3527,Z7075,Z3527,Z3527⟩⟩,⟨⟨Z653,(R (R Z5004 u38 38) u102 102),Z653,Z653⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),Z5452,(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2632,Z6046,Z2632,Z2632⟩,⟨Z3782,(R Z7589 u28 28),Z3782,Z3782⟩⟩,⟨⟨(R u76 Z797 76),(R Z5120 u84 84),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1828,(R Z5617 u107 107),Z1828,Z1828⟩,⟨(R u121 Z2956 121),(R Z6398 u119 119),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4163 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z873,(R (R (R Z5147 u38 38) u84 84) u102 102),Z873,Z873⟩,⟨Z1923,(R (R (R Z5654 u38 38) u102 102) u107 107),Z1923,Z1923⟩,⟨(R u57 Z3031 57),(R Z6622 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4511,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u88 Z1114 88),(R (R Z5262 u38 38) u102 102),(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨(R u44 Z2248 44),(R (R Z5738 u38 38) u102 102),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3382,Z6895,Z3382,Z3382⟩⟩,⟨⟨Z484,(R Z4909 u84 84),Z484,Z484⟩,⟨(R u76 Z1439 76),(R (R (R Z5368 u38 38) u90 90) u102 102),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u44 Z2455 44),Z5826,(R u44 Z2455 44),(R u44 Z2455 44)⟩,⟨Z3615,Z7275,Z3615,Z3615⟩⟩,⟨⟨Z691,Z5040,Z691,Z691⟩,⟨(R u65 Z1701 65),(R Z5475 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2682,Z6138,Z2682,Z2682⟩,⟨Z3837,(R Z7671 u116 116),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4236,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z917,(R Z5167 u84 84),Z917,Z917⟩,⟨(R u120 (R u104 Z2064 104) 120),(R Z5673 u107 107),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R (R (R Z3123 u108 108) u116 116) u128 128),Z6733,(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R (R Z3123 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4540 u38 38) u102 102),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u88 Z1210 88),(R Z5281 u107 107),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨Z2319,(R Z5760 u107 107),Z2319,Z2319⟩,⟨Z3443,Z6938,Z3443,Z3443⟩⟩,⟨⟨(R u76 Z577 76),(R Z4939 u90 90),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u126 Z1541 126),(R (R Z5389 u90 90) u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2541 121),Z5855,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3651,Z7398,Z3651,Z3651⟩⟩,⟨⟨(R u7 Z716 7),(R Z5066 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1754,Z5495,Z1754,Z1754⟩,⟨(R (R Z2770 u118 118) u125 125),Z6234,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨Z3878,(R Z7822 u119 119),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4311 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z974,(R Z5196 u90 90),Z974,Z974⟩,⟨(R u121 Z2128 121),Z5693,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3232 u64 64),(R Z6804 u116 116),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4592 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5306,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u62 Z2354 62),Z5782,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3500,Z7055,Z3500,Z3500⟩⟩,⟨⟨(R Z625 u29 29),(R (R Z4980 u38 38) u102 102),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1589,Z5431,Z1589,Z1589⟩,⟨Z2586,(R Z5990 u28 28),Z2586,Z2586⟩,⟨Z3737,(R Z7528 u28 28),Z3737,Z3737⟩⟩,⟨⟨Z754,(R Z5090 u84 84),Z754,Z754⟩,⟨Z1797,(R (R Z5602 u38 38) u102 102),Z1797,Z1797⟩,⟨(R u57 Z2942 57),Z6338,(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z4084⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4462,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u93 Z1060 93),Z5220,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R Z2186 u108 108),(R (R (R Z5719 u38 38) u102 102) u107 107),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3326,Z6866,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z424 65),Z4652,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1375,(R Z5346 u90 90),Z1375,Z1375⟩,⟨Z2413,(R Z5803 u107 107),Z2413,Z2413⟩,⟨Z3533,(R Z7093 u116 116),Z3533,Z3533⟩⟩,⟨⟨Z665,(R (R Z5008 u38 38) u102 102),Z665,Z665⟩,⟨(R u88 Z1640 88),(R (R Z5457 u38 38) u102 102),(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨Z2655,Z6066,Z2655,Z2655⟩,⟨Z3787,(R (R Z7595 u28 28) u116 116),Z3787,Z3787⟩⟩,⟨⟨Z811,(R (R (R Z5127 u38 38) u84 84) u102 102),Z811,Z811⟩,⟨(R u44 Z1838 44),(R Z5623 u107 107),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u121 Z2963 121),Z6422,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4126 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4170 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z881,(R Z5152 u84 84),Z881,Z881⟩,⟨(R u7 Z1993 7),(R (R Z5658 u38 38) u102 102),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3045 121),(R Z6650 u119 119),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z261,(R (R (R Z4519 u38 38) u102 102) u107 107),Z261,Z261⟩,⟨(R u7 Z1141 7),(R (R Z5267 u38 38) u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u44 Z2256 44),(R (R Z5743 u38 38) u102 102),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3390,Z6918,Z3390,Z3390⟩⟩,⟨⟨(R Z515 u12 12),(R Z4913 u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u93 Z1479 93),(R (R Z5373 u90 90) u107 107),(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨(R u104 Z2482 104),Z5833,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3619,(R (R Z7292 u116 116) u119 119),Z3619,Z3619⟩⟩,⟨⟨Z696,Z5046,Z696,Z696⟩,⟨Z1712,(R Z5480 u107 107),Z1712,Z1712⟩,⟨(R Z2692 u56 56),(R Z6162 u116 116),(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3859,(R (R Z7752 u28 28) u116 116),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4271 u38 38) u90 90) u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z938,(R Z5174 u84 84),Z938,Z938⟩,⟨(R u57 Z2086 57),(R Z5678 u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 Z3181 62),(R Z6746 u116 116),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4548 u38 38) u102 102),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u88 (R (R Z1229 u72 72) u84 84) 88),Z5286,(R u88 (R (R Z1229 u72 72) u84 84) 88),(R u88 (R (R Z1229 u72 72) u84 84) 88)⟩,⟨Z2325,Z5764,Z2325,Z2325⟩,⟨Z3452,(R Z6957 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u76 Z584 76),(R Z4944 u90 90),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1560,(R Z5397 u90 90),Z1560,Z1560⟩,⟨(R u121 Z2548 121),Z5865,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3703,Z7471,Z3703,Z3703⟩⟩,⟨⟨(R u7 Z723 7),(R Z5072 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1761 u102 102),Z5504,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u62 Z2790 62),(R Z6254 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3882,(R (R Z7842 u116 116) u119 119),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4331,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z994 u28 28),(R Z5200 u90 90),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z2141,Z5703,Z2141,Z2141⟩,⟨(R (R (R Z3258 u119 119) u125 125) u128 128),Z6815,(R (R (R Z3258 u119 119) u125 125) u128 128),(R (R (R Z3258 u119 119) u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4602 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1355,(R (R (R Z5316 u38 38) u90 90) u102 102),Z1355,Z1355⟩,⟨(R u62 Z2367 62),(R Z5789 u107 107),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3506,Z7061,Z3506,Z3506⟩⟩,⟨⟨Z632,(R (R Z4991 u38 38) u102 102),Z632,Z632⟩,⟨(R u93 Z1594 93),Z5436,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2611 u118 118),Z6006,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3756,Z7536,Z3756,Z3756⟩⟩,⟨⟨Z774,(R Z5094 u84 84),Z774,Z774⟩,⟨(R Z1816 u107 107),(R (R Z5607 u38 38) u102 102),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u57 Z2946 57),Z6354,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4091⟩⟩,⟨⟨⟨Z164,(R Z4478 u107 107),Z164,Z164⟩,⟨Z1076,Z5241,Z1076,Z1076⟩,⟨(R u44 Z2193 44),(R (R (R Z5724 u38 38) u102 102) u107 107),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3341,(R Z6881 u116 116),Z3341,Z3341⟩⟩,⟨⟨Z440,Z4666,Z440,Z440⟩,⟨Z1379,(R Z5353 u90 90),Z1379,Z1379⟩,⟨Z2431,(R Z5809 u107 107),Z2431,Z2431⟩,⟨Z3566,Z7145,Z3566,Z3566⟩⟩,⟨⟨(R Z676 u30 30),Z5014,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R Z1655 u128 128),(R (R Z5462 u38 38) u102 102),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R (R Z2662 u116 116) u119 119),Z6090,(R (R Z2662 u116 116) u119 119),(R (R Z2662 u116 116) u119 119)⟩,⟨Z3801,(R Z7603 u116 116),Z3801,Z3801⟩⟩,⟨⟨(R u65 Z840 65),(R Z5132 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u104 Z1857 104),Z5628,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6454 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4131 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4148 u38 38) u84 84) u102 102),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z851 65),(R (R (R (R Z5139 u38 38) u84 84) u102 102) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1897,Z5637,Z1897,Z1897⟩,⟨Z3018,(R Z6542 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z194,Z4492,Z194,Z194⟩,⟨(R Z1101 u30 30),Z5251,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2204,(R (R Z5730 u38 38) u102 102),Z2204,Z2204⟩,⟨Z3357,Z6887,Z3357,Z3357⟩⟩,⟨⟨(R Z462 u12 12),Z4680,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1390,(R Z5358 u90 90),Z1390,Z1390⟩,⟨(R Z2448 u107 107),Z5817,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3574,(R Z7213 u116 116),Z3574,Z3574⟩⟩,⟨⟨Z682,(R Z5022 u107 107),Z682,Z682⟩,⟨(R u1 Z1672 1),Z5467,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2669,Z6110,Z2669,Z2669⟩,⟨Z3818,(R Z7616 u116 116),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4191 u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z909,(R (R Z5158 u84 84) u107 107),Z909,Z909⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5665,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u121 Z3059 121),Z6715,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4527 u38 38) u102 102),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u7 Z1149 7),Z5272,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u44 (R Z2268 u12 12) 44),(R (R Z5752 u38 38) u102 102),(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨Z3422,Z6925,Z3422,Z3422⟩⟩,⟨⟨(R u76 Z522 76),(R Z4921 u90 90),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z5381 u90 90),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R u57 Z2509 57),Z5841,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3637,Z7299,Z3637,Z3637⟩⟩,⟨⟨Z703,(R (R Z5057 u84 84) u90 90),Z703,Z703⟩,⟨(R Z1735 u38 38),Z5486,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2740,Z6186,Z2740,Z2740⟩,⟨Z3866,Z7779,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4283 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z958,(R Z5182 u84 84),Z958,Z958⟩,⟨(R u57 Z2097 57),Z5685,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3205 126),Z6772,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4562,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1251 57),Z5293,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2342 u125 125),Z5770,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3469,(R Z6995 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R (R u76 Z595 76) u108 108),Z4954,(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨(R u93 Z1581 93),(R Z5404 u90 90),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2573,Z5958,Z2573,Z2573⟩,⟨Z3716,Z7498,Z3716,Z3716⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1773,(R Z5589 u107 107),Z1773,Z1773⟩,⟨Z2843,Z6298,Z2843,Z2843⟩,Z3898⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4352,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1047 u29 29),(R Z5207 u90 90),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u44 Z2151 44),(R (R Z5711 u38 38) u102 102),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3317,(R Z6841 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z398 1),Z4624,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1365 u28 28),(R Z5321 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2390 126),(R Z5795 u107 107),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3519,Z7070,Z3519,Z3519⟩⟩,⟨⟨(R u93 Z644 93),Z5000,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1606,Z5447,Z1606,Z1606⟩,⟨Z2620,Z6034,Z2620,Z2620⟩,⟨Z3776,(R (R Z7566 u116 116) u119 119),Z3776,Z3776⟩⟩,⟨⟨(R u76 Z790 76),(R Z5101 u84 84),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1822,Z5613,Z1822,Z1822⟩,⟨(R u121 Z2952 121),Z6378,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4154 u84 84) u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z859,(R (R (R Z5143 u38 38) u84 84) u102 102),Z859,Z859⟩,⟨(R Z1919 u102 102),Z5646,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u57 Z3022 57),(R (R Z6566 u28 28) u119 119),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4500,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1107,(R (R (R Z5259 u38 38) u102 102) u107 107),Z1107,Z1107⟩,⟨(R u44 Z2244 44),(R (R Z5734 u38 38) u102 102),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3375,Z6892,Z3375,Z3375⟩⟩,⟨⟨Z473,Z4730,Z473,Z473⟩,⟨(R u76 Z1426 76),(R (R (R Z5365 u38 38) u90 90) u102 102),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2452 u107 107),Z5822,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3611,(R Z7254 u28 28),Z3611,Z3611⟩⟩,⟨⟨Z687,Z5030,Z687,Z687⟩,⟨(R u65 Z1695 65),Z5472,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2676,Z6122,Z2676,Z2676⟩,⟨Z3830,(R Z7631 u119 119),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4227,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5164 u84 84) u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u71 Z2021 71),Z5670,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u128 128),(R Z6729 u116 116),(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4534 u38 38) u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u71 Z1167 71),(R Z5277 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2313,(R Z5756 u107 107),Z2313,Z2313⟩,⟨Z3428,Z6933,Z3428,Z3428⟩⟩,⟨⟨(R u76 Z573 76),Z4931,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R Z5385 u90 90) u107 107),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u57 Z2522 57),Z5848,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3645,(R Z7322 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u7 Z710 7),(R Z5063 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1746,Z5490,Z1746,Z1746⟩,⟨(R (R (R Z2766 u118 118) u119 119) u125 125),Z6206,(R (R (R Z2766 u118 118) u119 119) u125 125),(R (R (R Z2766 u118 118) u119 119) u125 125)⟩,⟨Z3875,Z7800,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4296 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z967 u84 84),(R Z5192 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u121 Z2117 121),Z5689,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3211,(R Z6791 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u71 Z329 71),Z4582,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5298,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R Z2347 u125 125),Z5775,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3489,(R Z7026 u119 119),Z3489,Z3489⟩⟩,⟨⟨Z599,Z4962,Z599,Z599⟩,⟨Z1585,(R Z5413 u90 90),Z1585,Z1585⟩,⟨Z2582,Z5974,Z2582,Z2582⟩,⟨Z3729,(R Z7522 u28 28),Z3729,Z3729⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5083 u84 84) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1790,(R (R (R Z5599 u38 38) u102 102) u107 107),Z1790,Z1790⟩,⟨(R u57 Z2939 57),Z6318,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4059 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4427 u38 38) u102 102),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u93 Z1054 93),Z5215,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2180,(R (R Z5716 u38 38) u102 102),Z2180,Z2180⟩,⟨Z3322,Z6856,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z418 65),Z4644,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1372,(R (R (R Z5341 u38 38) u90 90) u102 102),Z1372,Z1372⟩,⟨Z2402,(R Z5800 u107 107),Z2402,Z2402⟩,⟨Z3528,Z7076,Z3528,Z3528⟩⟩,⟨⟨Z654,(R (R Z5005 u38 38) u102 102),Z654,Z654⟩,⟨Z1633,(R (R Z5454 u38 38) u102 102),Z1633,Z1633⟩,⟨Z2634,Z6050,Z2634,Z2634⟩,⟨Z3783,(R Z7590 u28 28),Z3783,Z3783⟩⟩,⟨⟨Z800,(R Z5121 u84 84),Z800,Z800⟩,⟨(R u44 Z1832 44),(R Z5618 u107 107),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u121 Z2957 121),Z6402,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4165 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z875,(R (R Z5148 u84 84) u107 107),Z875,Z875⟩,⟨Z1977,(R (R Z5655 u38 38) u102 102),Z1977,Z1977⟩,⟨(R u57 Z3032 57),(R Z6626 u119 119),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4515 u38 38) u102 102),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u88 Z1116 88),(R (R Z5263 u38 38) u102 102),(R u88 Z1116 88),(R u88 Z1116 88)⟩,⟨(R u44 Z2250 44),(R (R Z5739 u38 38) u102 102),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3384,Z6898,Z3384,Z3384⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R Z4910 u38 38) u84 84) u102 102),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z5369 u38 38) u90 90) u102 102),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u44 Z2461 44),Z5827,(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3616,(R Z7276 u116 116),Z3616,Z3616⟩⟩,⟨⟨Z692,Z5042,Z692,Z692⟩,⟨(R u65 Z1703 65),(R Z5476 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2686,Z6142,Z2686,Z2686⟩,⟨Z3841,(R Z7676 u116 116),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4248,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z921,(R Z5170 u84 84),Z921,Z921⟩,⟨(R u120 (R u104 Z2073 104) 120),(R Z5674 u107 107),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6740,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4545 u38 38) u102 102),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u120 (R u88 Z1212 88) 120),(R Z5283 u107 107),(R u120 (R u88 Z1212 88) 120),(R u120 (R u88 Z1212 88) 120)⟩,⟨Z2320,Z5761,Z2320,Z2320⟩,⟨Z3445,Z6939,Z3445,Z3445⟩⟩,⟨⟨(R u76 Z578 76),(R Z4940 u90 90),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u126 Z1542 126),(R Z5391 u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2542 121),Z5856,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3661,(R Z7409 u116 116),Z3661,Z3661⟩⟩,⟨⟨(R u7 Z719 7),(R Z5067 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1758,Z5498,Z1758,Z1758⟩,⟨(R (R Z2771 u119 119) u125 125),Z6238,(R (R Z2771 u119 119) u125 125),(R (R Z2771 u119 119) u125 125)⟩,⟨Z3879,(R Z7830 u116 116),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4322,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z980,(R (R (R Z5197 u38 38) u90 90) u102 102),Z980,Z980⟩,⟨(R Z2131 u107 107),Z5696,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R Z3233 u64 64),(R Z6805 u119 119),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R u71 Z333 71) u72 72),(R Z4594 u107 107),(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨(R Z1312 u28 28),Z5308,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u62 Z2358 62),Z5784,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3501,Z7056,Z3501,Z3501⟩⟩,⟨⟨(R u93 Z628 93),(R Z4982 u107 107),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u93 Z1590 93),(R (R Z5432 u38 38) u102 102),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2596,Z5994,Z2596,Z2596⟩,⟨Z3738,(R (R Z7529 u28 28) u116 116),Z3738,Z3738⟩⟩,⟨⟨Z758,(R (R (R Z5091 u38 38) u84 84) u102 102),Z758,Z758⟩,⟨(R Z1813 u107 107),(R (R Z5603 u38 38) u102 102),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u57 Z2943 57),(R Z6342 u116 116),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4086 u107 107)⟩⟩,⟨⟨⟨Z141,Z4464,Z141,Z141⟩,⟨(R u93 Z1064 93),Z5221,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2187,(R (R (R Z5720 u38 38) u102 102) u107 107),Z2187,Z2187⟩,⟨Z3327,(R Z6867 u116 116),Z3327,Z3327⟩⟩,⟨⟨(R u65 Z428 65),Z4656,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1376,(R Z5347 u90 90),Z1376,Z1376⟩,⟨Z2423,(R Z5805 u107 107),Z2423,Z2423⟩,⟨Z3534,(R Z7097 u28 28),Z3534,Z3534⟩⟩,⟨⟨Z667,(R (R Z5010 u38 38) u102 102),Z667,Z667⟩,⟨(R u88 Z1643 88),(R (R Z5458 u38 38) u102 102),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2659,Z6070,Z2659,Z2659⟩,⟨Z3789,(R (R Z7596 u28 28) u119 119),Z3789,Z3789⟩⟩,⟨⟨(R u1 Z814 1),(R Z5128 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u104 Z1845 104),Z5625,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6426,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R (R Z4127 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4172 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z882,(R Z5153 u84 84),Z882,Z882⟩,⟨(R u7 Z1995 7),(R (R Z5659 u38 38) u102 102),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3046 121),(R Z6666 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z268,(R (R (R Z4520 u38 38) u102 102) u107 107),Z268,Z268⟩,⟨(R u7 Z1143 7),(R Z5268 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u44 Z2259 44),(R (R Z5745 u38 38) u102 102),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3412,Z6919,Z3412,Z3412⟩⟩,⟨⟨(R Z517 u12 12),(R Z4915 u84 84),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u93 Z1481 93),(R Z5375 u90 90),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R u104 Z2489 104),Z5834,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3620,Z7293,Z3620,Z3620⟩⟩,⟨⟨Z699,Z5049,Z699,Z699⟩,⟨Z1720,Z5481,Z1720,Z1720⟩,⟨Z2719,(R Z6166 u119 119),Z2719,Z2719⟩,⟨Z3860,(R (R Z7753 u28 28) u119 119),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4272 u38 38) u90 90) u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z940,(R Z5176 u84 84),Z940,Z940⟩,⟨(R u57 Z2089 57),(R Z5679 u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 Z3182 62),Z6757,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4551 u38 38) u102 102),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1235,Z5288,Z1235,Z1235⟩,⟨Z2330,Z5766,Z2330,Z2330⟩,⟨Z3454,(R Z6961 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u76 Z586 76),(R Z4946 u90 90),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1563,(R Z5398 u90 90),Z1563,Z1563⟩,⟨(R u121 Z2550 121),Z5871,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3708,(R Z7472 u116 116),Z3708,Z3708⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5073 u84 84) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1762,Z5505,Z1762,Z1762⟩,⟨Z2836,Z6258,Z2836,Z2836⟩,⟨Z3883,(R (R Z7852 u116 116) u119 119),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4334 u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z996 u24 24) u28 28),(R Z5201 u90 90),(R (R Z996 u24 24) u28 28),(R (R Z996 u24 24) u28 28)⟩,⟨Z2143,Z5707,Z2143,Z2143⟩,⟨(R (R (R Z3259 u119 119) u125 125) u128 128),(R Z6816 u116 116),(R (R (R Z3259 u119 119) u125 125) u128 128),(R (R (R Z3259 u119 119) u125 125) u128 128)⟩⟩,⟨⟨Z387,(R Z4608 u107 107),Z387,Z387⟩,⟨Z1358,(R Z5317 u90 90),Z1358,Z1358⟩,⟨(R u126 Z2377 126),(R Z5790 u107 107),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3509,Z7062,Z3509,Z3509⟩⟩,⟨⟨(R u93 Z635 93),Z4992,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u93 Z1595 93),Z5437,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R Z2612 u116 116) u118 118),Z6018,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3757,(R Z7544 u116 116),Z3757,Z3757⟩⟩,⟨⟨Z778,(R Z5095 u84 84),Z778,Z778⟩,⟨(R Z1817 u107 107),(R Z5608 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u57 Z2947 57),(R Z6362 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4092⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4484,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1095,Z5242,Z1095,Z1095⟩,⟨(R u44 Z2194 44),(R (R Z5725 u38 38) u102 102),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3351,(R (R Z6883 u116 116) u119 119),Z3351,Z3351⟩⟩,⟨⟨Z446,Z4668,Z446,Z446⟩,⟨Z1381,(R (R Z5354 u90 90) u107 107),Z1381,Z1381⟩,⟨Z2435,(R Z5810 u107 107),Z2435,Z2435⟩,⟨Z3568,(R Z7156 u116 116),Z3568,Z3568⟩⟩,⟨⟨(R Z677 u30 30),Z5015,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1659,(R (R Z5463 u38 38) u102 102),Z1659,Z1659⟩,⟨(R Z2663 u116 116),(R Z6094 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3803,(R Z7604 u119 119),Z3803,Z3803⟩⟩,⟨⟨(R u65 Z843 65),(R Z5133 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1868 u108 108) u116 116),Z5630,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6486 u116 116),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4140 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4150 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z853 65),(R (R (R Z5140 u38 38) u84 84) u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1908,Z5638,Z1908,Z1908⟩,⟨(R u57 Z3019 57),(R Z6546 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4494,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1102 u24 24) u30 30),Z5252,(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨Z2207,(R (R Z5731 u38 38) u102 102),Z2207,Z2207⟩,⟨Z3359,Z6888,Z3359,Z3359⟩⟩,⟨⟨(R Z464 u12 12),Z4691,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1391,(R Z5361 u90 90),Z1391,Z1391⟩,⟨(R Z2449 u107 107),Z5818,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3575,(R Z7217 u28 28),Z3575,Z3575⟩⟩,⟨⟨Z683,(R Z5023 u107 107),Z683,Z683⟩,⟨(R u65 Z1689 65),Z5468,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2670,Z6114,Z2670,Z2670⟩,⟨Z3821,(R Z7621 u116 116),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4195,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5159 u84 84) u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5666,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R Z3069 u107 107),Z6716,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R Z4528 u38 38) u102 102),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u88 (R u71 Z1158 71) 88),Z5273,(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,⟨Z2295,(R Z5753 u107 107),Z2295,Z2295⟩,⟨Z3424,Z6926,Z3424,Z3424⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z4926 u38 38) u102 102),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R u93 Z1497 93) u125 125),(R (R Z5382 u90 90) u107 107),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R u57 Z2512 57),Z5842,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3641,Z7300,Z3641,Z3641⟩⟩,⟨⟨Z704,(R Z5058 u84 84),Z704,Z704⟩,⟨Z1736,Z5487,Z1736,Z1736⟩,⟨Z2741,(R Z6194 u28 28),Z2741,Z2741⟩,⟨Z3868,(R Z7780 u116 116),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4284 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z961,(R Z5185 u84 84),Z961,Z961⟩,⟨(R u57 Z2100 57),Z5686,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3206 126),Z6779,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4568,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5294,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R Z2344 u125 125),Z5772,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3470,Z7003,Z3470,Z3470⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R (R Z4955 u38 38) u102 102),(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨(R u93 Z1582 93),(R Z5406 u90 90),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2576,Z5962,Z2576,Z2576⟩,⟨Z3718,(R Z7499 u116 116),Z3718,Z3718⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5080 u84 84) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1787,Z5591,Z1787,Z1787⟩,⟨(R Z2848 u56 56),Z6302,(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3927⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4364,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1049 u29 29),Z5210,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2154,(R (R Z5712 u38 38) u102 102),Z2154,Z2154⟩,⟨Z3318,(R Z6845 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z402 1),Z4628,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1366 u28 28),(R Z5325 u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u126 Z2393 126),(R Z5796 u107 107),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3521,(R Z7072 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z647,(R (R Z5002 u38 38) u102 102),Z647,Z647⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),Z5448,(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2623,Z6038,Z2623,Z2623⟩,⟨Z3778,(R Z7568 u28 28),Z3778,Z3778⟩⟩,⟨⟨(R u76 Z791 76),(R (R (R Z5116 u38 38) u84 84) u102 102),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u44 Z1826 44),Z5615,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u121 Z2953 121),Z6390,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4159 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z864,(R (R (R Z5144 u38 38) u84 84) u102 102),Z864,Z864⟩,⟨(R Z1920 u102 102),Z5652,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u57 Z3029 57),(R Z6594 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4506,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1108,(R (R Z5260 u38 38) u102 102),Z1108,Z1108⟩,⟨(R u44 Z2245 44),(R (R Z5736 u38 38) u102 102),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3376,Z6893,Z3376,Z3376⟩⟩,⟨⟨(R u76 Z479 76),(R Z4904 u84 84),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1427,(R (R (R Z5366 u38 38) u90 90) u102 102),Z1427,Z1427⟩,⟨(R Z2453 u107 107),Z5823,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3613,Z7258,Z3613,Z3613⟩⟩,⟨⟨Z689,Z5031,Z689,Z689⟩,⟨(R u65 Z1698 65),(R Z5473 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2680,(R Z6130 u28 28),Z2680,Z2680⟩,⟨Z3833,(R (R Z7632 u116 116) u119 119),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4231,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z915 u90 90),(R Z5165 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u104 Z2061 104),Z5671,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R (R Z3120 u108 108) u128 128),Z6731,(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4535 u38 38) u102 102),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1169 71),(R Z5278 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2316,(R Z5757 u107 107),Z2316,Z2316⟩,⟨Z3430,Z6934,Z3430,Z3430⟩⟩,⟨⟨(R u76 Z574 76),Z4933,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z5386 u90 90) u107 107),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u121 Z2535 121),Z5849,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3647,Z7337,Z3647,Z3647⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5064 u84 84) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1752,Z5492,Z1752,Z1752⟩,⟨(R (R (R Z2767 u118 118) u119 119) u125 125),Z6222,(R (R (R Z2767 u118 118) u119 119) u125 125),(R (R (R Z2767 u118 118) u119 119) u125 125)⟩,⟨Z3876,(R Z7801 u116 116),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4306 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z968 u84 84),(R Z5193 u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u121 Z2119 121),Z5691,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3228,(R Z6796 u28 28),Z3228,Z3228⟩⟩,⟨⟨(R u71 Z330 71),Z4587,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5301,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2348,Z5777,Z2348,Z2348⟩,⟨Z3495,(R (R Z7036 u116 116) u119 119),Z3495,Z3495⟩⟩,⟨⟨(R Z620 u29 29),Z4964,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1586,(R Z5414 u90 90),Z1586,Z1586⟩,⟨Z2584,Z5978,Z2584,Z2584⟩,⟨Z3733,(R Z7524 u28 28),Z3733,Z3733⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5086 u84 84) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1791,(R (R Z5600 u38 38) u102 102),Z1791,Z1791⟩,⟨(R u57 Z2940 57),Z6322,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4079 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4434 u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1056,Z5216,Z1056,Z1056⟩,⟨(R Z2183 u108 108),(R (R (R Z5717 u38 38) u102 102) u107 107),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3323,Z6860,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z421 65),Z4646,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1373,(R (R Z5343 u90 90) u107 107),Z1373,Z1373⟩,⟨Z2404,(R Z5801 u107 107),Z2404,Z2404⟩,⟨Z3530,(R Z7081 u119 119),Z3530,Z3530⟩⟩,⟨⟨Z657,(R (R Z5006 u38 38) u102 102),Z657,Z657⟩,⟨Z1635,(R (R (R Z5455 u38 38) u102 102) u107 107),Z1635,Z1635⟩,⟨Z2635,Z6054,Z2635,Z2635⟩,⟨Z3784,(R Z7591 u28 28),Z3784,Z3784⟩⟩,⟨⟨(R u76 Z803 76),(R Z5122 u84 84),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u44 Z1833 44),(R Z5619 u107 107),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u121 Z2961 121),(R Z6410 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4123 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4167 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z877,(R Z5150 u84 84),Z877,Z877⟩,⟨(R u7 Z1990 7),(R (R Z5656 u38 38) u102 102),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3033 57),Z6642,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z247,(R (R Z4516 u38 38) u102 102),Z247,Z247⟩,⟨(R Z1127 u118 118),(R (R Z5264 u38 38) u102 102),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u44 Z2253 44),(R (R Z5741 u38 38) u102 102),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3385,(R Z6899 u116 116),Z3385,Z3385⟩⟩,⟨⟨Z493,(R Z4911 u84 84),Z493,Z493⟩,⟨(R u93 Z1475 93),(R (R (R Z5371 u38 38) u90 90) u102 102),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R u44 Z2467 44),Z5830,(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨Z3617,(R Z7277 u119 119),Z3617,Z3617⟩⟩,⟨⟨Z693,Z5043,Z693,Z693⟩,⟨(R u65 Z1704 65),(R Z5477 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2687 u56 56),Z6146,(R Z2687 u56 56),(R Z2687 u56 56)⟩,⟨Z3854,(R Z7738 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4255 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z926,(R Z5172 u84 84),Z926,Z926⟩,⟨(R u104 (R (R Z2078 u72 72) u102 102) 104),(R Z5675 u107 107),(R u104 (R (R Z2078 u72 72) u102 102) 104),(R u104 (R (R Z2078 u72 72) u102 102) 104)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6741,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4546 u38 38) u102 102),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u120 (R u88 Z1217 88) 120),(R Z5284 u107 107),(R u120 (R u88 Z1217 88) 120),(R u120 (R u88 Z1217 88) 120)⟩,⟨Z2321,Z5762,Z2321,Z2321⟩,⟨Z3446,Z6940,Z3446,Z3446⟩⟩,⟨⟨(R u76 Z580 76),(R (R (R Z4941 u38 38) u90 90) u102 102),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u126 Z1546 126),(R Z5395 u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2544 121),Z5858,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3663,(R Z7413 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u7 Z720 7),(R Z5068 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1759 u102 102),Z5501,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u62 Z2777 62),Z6242,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3880,(R Z7831 u119 119),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4326 u38 38) u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z986,(R Z5198 u90 90),Z986,Z986⟩,⟨Z2136,Z5697,Z2136,Z2136⟩,⟨(R Z3234 u64 64),(R Z6808 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4596 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5312,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u62 Z2360 62),Z5785,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3503,(R Z7058 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z629,Z4985,Z629,Z629⟩,⟨(R u93 Z1591 93),(R Z5434 u107 107),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2607 u116 116) u118 118),Z5998,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3739,(R (R Z7530 u28 28) u119 119),Z3739,Z3739⟩⟩,⟨⟨Z761,(R Z5092 u84 84),Z761,Z761⟩,⟨Z1814,(R (R Z5604 u38 38) u102 102),Z1814,Z1814⟩,⟨(R u57 Z2944 57),(R Z6346 u119 119),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z4087 u107 107)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4467,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u93 Z1067 93),(R (R Z5236 u38 38) u102 102),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R Z2188 u108 108),(R (R (R Z5721 u38 38) u102 102) u107 107),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3328,(R Z6868 u119 119),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z431 65),Z4658,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1377,(R Z5350 u90 90),Z1377,Z1377⟩,⟨Z2429,(R Z5806 u107 107),Z2429,Z2429⟩,⟨Z3563,(R Z7105 u116 116),Z3563,Z3563⟩⟩,⟨⟨(R Z673 u30 30),(R (R Z5011 u38 38) u102 102),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u88 Z1646 88),(R (R Z5459 u38 38) u102 102),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R (R Z2660 u116 116) u119 119),Z6074,(R (R Z2660 u116 116) u119 119),(R (R Z2660 u116 116) u119 119)⟩,⟨Z3799,Z7598,Z3799,Z3799⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5129 u84 84) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1848,Z5626,Z1848,Z1848⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6442 u116 116),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R Z4128 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4176 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z885,(R Z5155 u84 84),Z885,Z885⟩,⟨(R u7 Z1996 7),(R (R Z5661 u38 38) u102 102),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3048 121),(R Z6670 u119 119),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4523 u38 38) u102 102),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u7 Z1145 7),Z5269,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u44 (R Z2264 u12 12) 44),(R (R Z5746 u38 38) u102 102),(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z3413,Z6920,Z3413,Z3413⟩⟩,⟨⟨(R Z518 u12 12),(R Z4917 u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u93 Z1485 93),(R Z5376 u90 90),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u104 Z2495 104),Z5837,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3632,Z7294,Z3632,Z3632⟩⟩,⟨⟨Z700,Z5052,Z700,Z700⟩,⟨Z1726,Z5482,Z1726,Z1726⟩,⟨Z2729,Z6174,Z2729,Z2729⟩,⟨Z3861,(R (R (R Z7768 u28 28) u116 116) u119 119),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4275 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z942,(R Z5177 u84 84),Z942,Z942⟩,⟨(R u57 Z2091 57),Z5680,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u62 Z3189 62),Z6761,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4552 u38 38) u102 102),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 Z1239 57),Z5290,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2332,Z5767,Z2332,Z2332⟩,⟨Z3455,(R Z6969 u116 116),Z3455,Z3455⟩⟩,⟨⟨(R u76 Z589 76),(R Z4948 u90 90),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R Z1574 u29 29),(R Z5399 u90 90),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u121 Z2551 121),Z5883,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3710,(R (R Z7488 u116 116) u119 119),Z3710,Z3710⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5075 u84 84) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1763 u102 102),Z5508,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2839,Z6262,Z2839,Z2839⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4335 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1023,(R Z5202 u90 90),Z1023,Z1023⟩,⟨Z2145,(R (R (R Z5708 u38 38) u102 102) u107 107),Z2145,Z2145⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z6817 u119 119),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4614 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1362 u28 28),(R (R Z5318 u90 90) u107 107),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u126 Z2380 126),(R Z5791 u107 107),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3512,(R Z7067 u119 119),Z3512,Z3512⟩⟩,⟨⟨(R u93 Z637 93),(R Z4993 u107 107),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1597,Z5438,Z1597,Z1597⟩,⟨Z2613,(R Z6022 u116 116),Z2613,Z2613⟩,⟨Z3759,(R Z7550 u116 116),Z3759,Z3759⟩⟩,⟨⟨(R Z779 u12 12),(R Z5096 u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1818,Z5609,Z1818,Z1818⟩,⟨(R u57 Z2948 57),(R Z6363 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4095⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4488,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R (R Z1097 u24 24) u30 30),(R (R Z5247 u38 38) u102 102),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R u44 Z2196 44),(R (R Z5726 u38 38) u102 102),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3352,Z6884,Z3352,Z3352⟩⟩,⟨⟨Z450,Z4670,Z450,Z450⟩,⟨Z1386,(R Z5355 u90 90),Z1386,Z1386⟩,⟨Z2437,(R Z5812 u107 107),Z2437,Z2437⟩,⟨Z3569,(R (R Z7172 u116 116) u119 119),Z3569,Z3569⟩⟩,⟨⟨(R Z678 u30 30),Z5016,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u1 Z1663 1),(R Z5464 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2664 u116 116) u119 119),(R Z6098 u119 119),(R (R Z2664 u116 116) u119 119),(R (R Z2664 u116 116) u119 119)⟩,⟨Z3805,(R Z7610 u116 116),Z3805,Z3805⟩⟩,⟨⟨(R u65 Z845 65),(R Z5136 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1871,Z5631,Z1871,Z1871⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6490 u119 119),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4142 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4151 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z854 65),(R (R (R Z5141 u38 38) u84 84) u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1911,Z5639,Z1911,Z1911⟩,⟨(R u57 Z3020 57),(R Z6558 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4496,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u88 Z1103 88),Z5253,(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨Z2215,(R (R Z5732 u38 38) u102 102),Z2215,Z2215⟩,⟨Z3372,Z6889,Z3372,Z3372⟩⟩,⟨⟨(R u76 Z467 76),Z4694,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1392,(R (R (R Z5363 u38 38) u90 90) u102 102),Z1392,Z1392⟩,⟨(R Z2450 u107 107),Z5819,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3577,Z7220,Z3577,Z3577⟩⟩,⟨⟨Z684,(R Z5025 u107 107),Z684,Z684⟩,⟨(R u65 Z1692 65),Z5469,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2674,Z6115,Z2674,Z2674⟩,⟨Z3823,(R Z7622 u119 119),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4211 u38 38) u102 102),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5160 u84 84) u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z2016 71),Z5667,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3071,Z6723,Z3071,Z3071⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (R Z4531 u38 38) u102 102),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u88 (R u71 Z1161 71) 88),Z5275,(R u88 (R u71 Z1161 71) 88),(R u88 (R u71 Z1161 71) 88)⟩,⟨Z2304,(R Z5754 u107 107),Z2304,Z2304⟩,⟨Z3425,(R Z6931 u119 119),Z3425,Z3425⟩⟩,⟨⟨Z531,Z4927,Z531,Z531⟩,⟨(R (R u93 Z1498 93) u125 125),(R (R Z5383 u90 90) u107 107),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R u57 Z2518 57),Z5845,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3642,Z7301,Z3642,Z3642⟩⟩,⟨⟨Z705,(R Z5060 u84 84),Z705,Z705⟩,⟨Z1740,Z5488,Z1740,Z1740⟩,⟨Z2744,Z6198,Z2744,Z2744⟩,⟨Z3873,(R Z7781 u119 119),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4291 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z964 u84 84),(R Z5186 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2105,Z5687,Z2105,Z2105⟩,⟨(R u126 Z3209 126),Z6780,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4572,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1276 121),Z5296,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2345 u125 125),Z5773,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3471,(R Z7020 u116 116),Z3471,Z3471⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),Z4956,(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨(R u93 Z1583 93),(R Z5407 u90 90),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2579,Z5966,Z2579,Z2579⟩,⟨Z3725,(R Z7500 u119 119),Z3725,Z3725⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5081 u84 84) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1788,Z5596,Z1788,Z1788⟩,⟨(R Z2850 u56 56),(R Z6310 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R Z4050 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4367,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u93 Z1051 93),(R (R Z5211 u38 38) u102 102),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2161,(R (R Z5713 u38 38) u102 102),Z2161,Z2161⟩,⟨Z3319,(R (R Z6846 u28 28) u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z404 1),Z4632,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1369,(R Z5326 u90 90),Z1369,Z1369⟩,⟨(R Z2396 u102 102),(R Z5797 u107 107),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3524,Z7074,Z3524,Z3524⟩⟩,⟨⟨Z652,(R (R (R Z5003 u38 38) u102 102) u107 107),Z652,Z652⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5449,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2626,Z6042,Z2626,Z2626⟩,⟨Z3780,(R Z7588 u28 28),Z3780,Z3780⟩⟩,⟨⟨(R u76 Z796 76),(R Z5119 u84 84),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u44 Z1827 44),Z5616,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u121 Z2955 121),(R Z6394 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4160 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z866,(R (R (R Z5146 u38 38) u84 84) u102 102),Z866,Z866⟩,⟨(R Z1921 u102 102),(R (R Z5653 u38 38) u102 102),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u57 Z3030 57),Z6602,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4510,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u88 Z1113 88),(R (R Z5261 u38 38) u102 102),(R u88 Z1113 88),(R u88 Z1113 88)⟩,⟨(R u44 Z2247 44),(R (R Z5737 u38 38) u102 102),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3378,Z6894,Z3378,Z3378⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4905 u84 84) u90 90),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u76 Z1430 76),(R (R (R Z5367 u38 38) u90 90) u102 102),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2454,Z5824,Z2454,Z2454⟩,⟨Z3614,Z7262,Z3614,Z3614⟩⟩,⟨⟨Z690,Z5036,Z690,Z690⟩,⟨(R u65 Z1700 65),(R Z5474 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2681,Z6134,Z2681,Z2681⟩,⟨Z3835,(R Z7646 u28 28),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4232,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5166 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u120 (R u104 Z2062 104) 120),(R Z5672 u107 107),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R (R Z3121 u108 108) u116 116),Z6732,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4539 u38 38) u102 102),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1172 71),(R Z5279 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2318,(R Z5759 u107 107),Z2318,Z2318⟩,⟨Z3441,(R Z6936 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u76 Z575 76),Z4935,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R Z5388 u90 90) u107 107),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u121 Z2538 121),Z5852,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3649,(R Z7356 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u7 Z714 7),(R Z5065 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1753,Z5494,Z1753,Z1753⟩,⟨(R (R (R Z2769 u118 118) u119 119) u125 125),(R Z6226 u116 116),(R (R (R Z2769 u118 118) u119 119) u125 125),(R (R (R Z2769 u118 118) u119 119) u125 125)⟩,⟨Z3877,(R Z7821 u116 116),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4308 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z973,(R Z5195 u90 90),Z973,Z973⟩,⟨(R u121 Z2126 121),Z5692,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3231,Z6803,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z331 71),(R Z4590 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5302,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u62 Z2351 62),Z5778,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3498,Z7054,Z3498,Z3498⟩⟩,⟨⟨Z621,Z4979,Z621,Z621⟩,⟨Z1588,(R Z5417 u90 90),Z1588,Z1588⟩,⟨Z2585,Z5982,Z2585,Z2585⟩,⟨Z3735,(R Z7525 u28 28),Z3735,Z3735⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5087 u84 84) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1794,(R (R Z5601 u38 38) u102 102),Z1794,Z1794⟩,⟨(R u57 Z2941 57),Z6326,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4080 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4452,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u93 Z1058 93),Z5217,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R Z2185 u108 108),(R (R (R Z5718 u38 38) u102 102) u107 107),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3325,(R Z6861 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z422 65),Z4647,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1374,(R Z5344 u90 90),Z1374,Z1374⟩,⟨Z2407,(R Z5802 u107 107),Z2407,Z2407⟩,⟨Z3531,(R Z7085 u28 28),Z3531,Z3531⟩⟩,⟨⟨Z663,(R (R Z5007 u38 38) u102 102),Z663,Z663⟩,⟨(R u88 Z1637 88),(R (R Z5456 u38 38) u102 102),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨Z2637,(R Z6062 u28 28),Z2637,Z2637⟩,⟨Z3786,(R Z7594 u28 28),Z3786,Z3786⟩⟩,⟨⟨(R Z808 u72 72),(R Z5126 u84 84),(R Z808 u72 72),(R Z808 u72 72)⟩,⟨Z1834,(R Z5620 u107 107),Z1834,Z1834⟩,⟨(R u121 Z2962 121),Z6418,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4124 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4168 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z879,(R Z5151 u84 84),Z879,Z879⟩,⟨(R u7 Z1992 7),(R (R Z5657 u38 38) u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3034 57),(R Z6646 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z258,(R (R (R Z4518 u38 38) u102 102) u107 107),Z258,Z258⟩,⟨Z1129,(R (R Z5266 u38 38) u102 102),Z1129,Z1129⟩,⟨(R u44 Z2254 44),(R (R Z5742 u38 38) u102 102),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3388,(R Z6900 u119 119),Z3388,Z3388⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4912 u84 84) u107 107),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u93 Z1476 93),(R (R (R Z5372 u38 38) u90 90) u102 102),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R (R Z2478 u40 40) u64 64),Z5831,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3618,(R Z7290 u116 116),Z3618,Z3618⟩⟩,⟨⟨Z695,Z5045,Z695,Z695⟩,⟨Z1706,(R Z5479 u107 107),Z1706,Z1706⟩,⟨(R Z2689 u56 56),Z6158,(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3858,(R Z7751 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4266 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z932,(R Z5173 u84 84),Z932,Z932⟩,⟨Z2083,(R Z5676 u107 107),Z2083,Z2083⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6745,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4547 u38 38) u102 102),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u120 (R u88 Z1223 88) 120),Z5285,(R u120 (R u88 Z1223 88) 120),(R u120 (R u88 Z1223 88) 120)⟩,⟨Z2323,Z5763,Z2323,Z2323⟩,⟨Z3451,(R Z6944 u116 116),Z3451,Z3451⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z4943 u90 90) u107 107),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1553,(R Z5396 u90 90),Z1553,Z1553⟩,⟨(R u121 Z2547 121),Z5859,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3668,(R Z7421 u116 116),Z3668,Z3668⟩⟩,⟨⟨(R u7 Z722 7),(R Z5071 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1760 u102 102),Z5502,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u62 Z2781 62),Z6246,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3881,(R (R Z7832 u116 116) u119 119),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4327 u38 38) u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z992 u24 24) u28 28),(R (R Z5199 u90 90) u107 107),(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,⟨(R u44 Z2140 44),Z5700,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3256,Z6811,Z3256,Z3256⟩⟩,⟨⟨(R u7 Z336 7),(R Z4600 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1341,(R Z5314 u90 90),Z1341,Z1341⟩,⟨(R u62 Z2364 62),Z5788,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3505,Z7060,Z3505,Z3505⟩⟩,⟨⟨(R u93 Z631 93),Z4989,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u93 Z1592 93),Z5435,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2608 u116 116) u118 118),Z6002,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3741,Z7532,Z3741,Z3741⟩⟩,⟨⟨Z772,(R (R Z5093 u84 84) u107 107),Z772,Z772⟩,⟨(R Z1815 u107 107),(R (R Z5606 u38 38) u102 102),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u57 Z2945 57),Z6350,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4088 u107 107)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4470 u38 38) u102 102),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1072,(R Z5238 u107 107),Z1072,Z1072⟩,⟨(R u44 Z2191 44),(R (R (R Z5723 u38 38) u102 102) u107 107),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3333,(R Z6872 u116 116),Z3333,Z3333⟩⟩,⟨⟨Z436,Z4660,Z436,Z436⟩,⟨Z1378,(R (R (R Z5352 u38 38) u90 90) u102 102),Z1378,Z1378⟩,⟨Z2430,(R Z5807 u107 107),Z2430,Z2430⟩,⟨Z3564,(R Z7134 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R Z675 u30 30),(R Z5012 u107 107),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u88 Z1649 88),(R (R Z5460 u38 38) u102 102),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R (R Z2661 u116 116) u119 119),Z6078,(R (R Z2661 u116 116) u119 119),(R (R Z2661 u116 116) u119 119)⟩,⟨Z3800,Z7602,Z3800,Z3800⟩⟩,⟨⟨(R u1 Z823 1),(R Z5131 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u104 Z1851 104),Z5627,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6446 u119 119),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4130 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4184 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z887,(R Z5156 u84 84),Z887,Z887⟩,⟨(R u7 Z1997 7),(R (R Z5662 u38 38) u102 102),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3055 121),(R (R Z6710 u116 116) u119 119),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4524 u38 38) u102 102),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u7 Z1146 7),Z5270,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u44 (R Z2266 u12 12) 44),(R (R Z5748 u38 38) u102 102),(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨Z3415,(R Z6922 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z519,(R Z4919 u84 84),Z519,Z519⟩,⟨(R u93 Z1487 93),(R Z5377 u90 90),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2503 u108 108) u128 128),Z5838,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3633,Z7295,Z3633,Z3633⟩⟩,⟨⟨Z701,Z5053,Z701,Z701⟩,⟨Z1732,Z5483,Z1732,Z1732⟩,⟨Z2731,Z6178,Z2731,Z2731⟩,⟨Z3862,Z7769,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4278 u90 90) u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z943,(R Z5178 u84 84),Z943,Z943⟩,⟨(R u57 Z2093 57),Z5681,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u62 Z3191 62),(R Z6762 u116 116),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4554 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1244 57),Z5291,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2334,Z5768,Z2334,Z2334⟩,⟨Z3456,(R Z6972 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u76 Z593 76),(R Z4950 u90 90),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1579 u29 29),(R Z5401 u90 90),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2556,Z5899,Z2556,Z2556⟩,⟨Z3713,(R Z7491 u28 28),Z3713,Z3713⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5076 u84 84) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1764 u102 102),(R (R Z5587 u38 38) u102 102),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2840,(R Z6286 u116 116),Z2840,Z2840⟩,Z3885⟩⟩,⟨⟨⟨Z87,(R Z4336 u107 107),Z87,Z87⟩,⟨(R Z1044 u29 29),(R Z5203 u90 90),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u44 Z2147 44),(R (R Z5709 u38 38) u102 102),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R (R (R Z3261 u119 119) u125 125) u128 128),(R Z6827 u116 116),(R (R (R Z3261 u119 119) u125 125) u128 128),(R (R (R Z3261 u119 119) u125 125) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4618 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1363 u28 28),(R Z5319 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2384 126),(R Z5792 u107 107),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3515,Z7068,Z3515,Z3515⟩⟩,⟨⟨Z638,Z4996,Z638,Z638⟩,⟨Z1598,(R (R Z5443 u38 38) u102 102),Z1598,Z1598⟩,⟨Z2617,(R Z6026 u119 119),Z2617,Z2617⟩,⟨Z3763,(R Z7555 u116 116),Z3763,Z3763⟩⟩,⟨⟨(R Z780 u12 12),(R Z5097 u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u44 Z1820 44),Z5610,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u121 Z2949 121),Z6370,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4099⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4490,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R (R Z1098 u24 24) u30 30),Z5248,(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨(R u44 Z2198 44),(R (R Z5727 u38 38) u102 102),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3353,Z6885,Z3353,Z3353⟩⟩,⟨⟨Z459,Z4671,Z459,Z459⟩,⟨Z1388,(R Z5356 u90 90),Z1388,Z1388⟩,⟨Z2441,(R Z5813 u107 107),Z2441,Z2441⟩,⟨Z3570,Z7199,Z3570,Z3570⟩⟩,⟨⟨Z679,Z5019,Z679,Z679⟩,⟨(R u1 Z1666 1),Z5465,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2665 u119 119),Z6102,(R Z2665 u119 119),(R Z2665 u119 119)⟩,⟨Z3806,Z7612,Z3806,Z3806⟩⟩,⟨⟨(R u65 Z847 65),(R Z5137 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1893 u38 38),Z5632,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6534 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R (R Z4146 u38 38) u84 84) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32770 ok32770)
