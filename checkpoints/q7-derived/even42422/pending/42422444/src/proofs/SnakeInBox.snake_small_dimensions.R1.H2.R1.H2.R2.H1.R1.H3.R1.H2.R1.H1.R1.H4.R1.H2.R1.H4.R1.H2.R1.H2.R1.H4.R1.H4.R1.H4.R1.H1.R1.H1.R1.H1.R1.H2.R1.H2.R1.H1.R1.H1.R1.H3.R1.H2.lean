import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s25654 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 954865381221548056) (lf 90117) (lf 90117)) (node (lf 135802102669479) (lf 1053965465221333044) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029675162) (lf 12349038640) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3391773) (lf 12348686384) (lf 3391773) (lf 3391773))) (node (node (lf 7748434236364146507923) (lf 918820092602056732) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 17248559289) (lf 1116994970223149114) (lf 17248559289) (lf 17248559289)) (node (lf 8121032807) (lf 972858889278226440) (lf 8121032807) (lf 8121032807)) (lf 3457357)) (node (node (lf 1335331) (lf 1035937872303685672) (lf 1335331) (lf 1335331)) (node (lf 15571026121) (lf 14630551642) (lf 15571026121) (lf 15571026121)) (node (lf 7315529777) (lf 999880487445102604) (lf 7315529777) (lf 7315529777)) (lf 85763786211339)) (node (node (lf 128655344107691) (lf 8265042159511796252716) (lf 128655344107691) (lf 128655344107691)) (node (lf 12544308434414017740820) (lf 1103472078591655956) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1007707) (lf 1044916484390387732) (lf 1007707) (lf 1007707)) (lf 13690830859))) (node (node (node (lf 1597603) (lf 1117009263874179096) (lf 1597603) (lf 1597603)) (node (lf 136352328261814) (lf 105565330604086) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101321435) (lf 12349038672) (lf 15101321435) (lf 15101321435)) (node (lf 3244331) (lf 1044942878038360132) (lf 3244331) (lf 3244331))) (node (node (lf 84022336846697872777953286) (lf 819749693805658152) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 55530505183301) (lf 1116998268758032448) (lf 55530505183301) (lf 55530505183301)) (node (lf 15638249672) (lf 909817289648668680) (lf 15638249672) (lf 15638249672)) (lf 3391835)) (node (node (lf 55528357437477) (lf 14227767336) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535388921925) (lf 136354877866086) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023669) (lf 12348424204) (lf 2023669) (lf 2023669)) (lf 1116978477548142603)) (node (node (lf 1062952877763674276) (lf 8634085127377715462188) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16577667223) (lf 765696607303057434) (lf 16577667223) (lf 16577667223)) (node (lf 2007261) (lf 828753601236353050) (lf 2007261) (lf 2007261)) (lf 15033171979))) (node (node (node (lf 188423) (lf 819740897712603164) (lf 188423) (lf 188423)) (node (lf 9224227823600260169882) (lf 8486511180285328752694) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15504007363) (lf 138002265882694) (lf 15504007363) (lf 15504007363)) (node (lf 3408183) (lf 972885277557702724) (lf 3408183) (lf 3408183))) (node (node (lf 120407060603027) (lf 119852807651368) (lf 120407060603027) (lf 120407060603027)) (node (lf 954875284410613892) (lf 9150593976835685220424) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 129207851638955) (lf 107764488110088) (lf 129207851638955) (lf 129207851638955)) (lf 3457383)) (node (node (lf 88859811120682653817520134) (lf 1117021358502264872) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 129757137707204) (lf 12349038600) (lf 129757137707204) (lf 129757137707204)) (node (lf 991349) (lf 7010438369321756573716) (lf 991349) (lf 991349)) (lf 94564711235595)) (node (node (lf 35737416605737) (lf 100062269456436) (lf 35737416605737) (lf 35737416605737)) (node (lf 66526963769417) (lf 134701180911652) (lf 66526963769417) (lf 66526963769417)) (node (lf 3318163) (lf 90165322580004) (lf 3318163) (lf 3318163)) (lf 10469212184))) (node (node (node (lf 253963) (lf 981870486713958428) (lf 253963) (lf 253963)) (node (lf 105565935583414) (lf 9150449853951027707962) (lf 105565935583414) (lf 105565935583414)) (node (lf 108203214782563847118798886) (lf 1130534363252768862) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3547567)) (node (node (lf 12684861595) (lf 918836583665713192) (lf 12684861595) (lf 12684861595)) (node (lf 57729259986953) (lf 13691027532) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726093) (lf 118753162035208) (lf 15906726093) (lf 15906726093)) (lf 3408249)) (node (node (lf 57727649128485) (lf 819749696892747820) (lf 57727649128485) (lf 57727649128485)) (node (lf 6107603027) (lf 84670649942028) (lf 6107603027) (lf 6107603027)) (node (lf 2039929) (lf 101165002260500) (lf 2039929) (lf 2039929)) (lf 981886979388424203)) (node (node (lf 29140480991253) (lf 1008916274136809524) (lf 29140480991253) (lf 29140480991253)) (node (lf 1117015867454554312) (lf 1130514568285077542) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3162383) (lf 1071947978161651750) (lf 3162383) (lf 3162383)) (lf 11543085080)))) (node (node (node (node (lf 155659) (lf 12885426200) (lf 155659) (lf 155659)) (node (lf 135802505322647) (lf 128649974808628) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101305051) (lf 16442245168) (lf 15101305051) (lf 15101305051)) (node (lf 3522845) (lf 104458973855792) (lf 3522845) (lf 3522845))) (node (node (lf 46731190542357) (lf 9150539909450900865052) (lf 46731190542357) (lf 46731190542357)) (node (lf 5033730115) (lf 136351925076026) (lf 5033730115) (lf 5033730115)) (node (lf 7047258185) (lf 101165136265224) (lf 7047258185) (lf 7047258185)) (lf 3211601)) (node (node (lf 11208532131) (lf 981896874993221672) (lf 11208532131) (lf 11208532131)) (node (lf 99739700883462732043010058) (lf 1035951066443448416) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1657384043480219696) (lf 765694402843820044) (lf 1657384043480219696) (lf 1657384043480219696)) (lf 119852807421963)) (node (node (lf 26941055131661) (lf 8633995055385167888428) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510599237781) (lf 882786899080019988) (lf 121510599237781) (lf 121510599237781)) (node (lf 2056379) (lf 738672805482364950) (lf 2056379) (lf 2056379)) (lf 1053958868151468043))) (node (node (node (lf 1409359877) (lf 14630469656) (lf 1409359877) (lf 1409359877)) (node (lf 34638576050203) (lf 7822338321638029361206) (lf 34638576050203) (lf 34638576050203)) (node (lf 1585320401457315920) (lf 127555697860712) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3457325) (lf 127555697705030) (lf 3457325) (lf 3457325))) (node (node (lf 12215050386) (lf 954857684640038952) (lf 12215050386) (lf 12215050386)) (node (lf 97926681079912863791333380) (lf 128655746220096) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61030211084331) (lf 91262686642184) (lf 61030211084331) (lf 61030211084331)) (lf 3539291)) (node (node (lf 88253503491431971867082756) (lf 1117012562409111592) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 59928820162573) (lf 134700106678280) (lf 59928820162573) (lf 59928820162573)) (node (lf 2007219) (lf 104465953177612) (lf 2007219) (lf 2007219)) (lf 112155286634507)) (node (node (lf 129754989961380) (lf 1053936877919043628) (lf 129754989961380) (lf 129754989961380)) (node (lf 122060287918230) (lf 1130507970409906202) (lf 122060287918230) (lf 122060287918230)) (node (lf 1810621) (lf 101165405175834) (lf 1810621) (lf 1810621)) (lf 1117021358502264843))) (node (node (node (lf 9740061028098481635332) (lf 981870486713860124) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12953559213) (lf 1035927976699265078) (lf 12953559213) (lf 12953559213)) (node (lf 1053968771877191842) (lf 134706147213382) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3473723) (lf 8560262135479863541828) (lf 3473723) (lf 3473723))) (node (node (lf 119857237680274) (lf 426024) (lf 119857237680274) (lf 119857237680274)) (node (lf 12027736546106405347334) (lf 9150620998433449492552) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 9224435015574619766954) (lf 118759604551688) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3457387)) (node (node (lf 12215181474) (lf 837764092583641132) (lf 12215181474) (lf 12215181474)) (node (lf 7449747535) (lf 16844898312) (lf 7449747535) (lf 7449747535)) (node (lf 2040053) (lf 738671705970737172) (lf 2040053) (lf 2040053)) (lf 109955995041803)) (node (node (lf 11215908654132681343016) (lf 981886979388424244) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 12691900407449987481672) (lf 1130534359360454692) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3383707) (lf 909828290805055524) (lf 3383707) (lf 3383707)) (lf 116553870016536))) (node (node (node (lf 1543675923) (lf 8264961085922410414108) (lf 1543675923) (lf 1543675923)) (node (lf 12819316918) (lf 918836585276473402) (lf 12819316918) (lf 12819316918)) (node (lf 131407277777063) (lf 91262015340552) (lf 131407277777063) (lf 131407277777063)) (lf 3162439)) (node (node (lf 990895282651873428) (lf 1116994970222805032) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 57730333745221) (lf 136353133035596) (lf 57730333745221) (lf 57730333745221)) (node (lf 1957999) (lf 693635708220506124) (lf 1957999) (lf 1957999)) (lf 3506553)) (node (node (lf 1400875) (lf 8043618180232095678508) (lf 1400875) (lf 1400875)) (node (lf 14698586323) (lf 16442064908) (lf 14698586323) (lf 14698586323)) (node (lf 1693419988130267224) (lf 855785094202769428) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 12482723847)) (node (node (lf 1387172460461588500) (lf 112156897542196) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 12765696389844703002650) (lf 1103509463195516966) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3293455) (lf 909828290939273254) (lf 3293455) (lf 3293455)) (lf 116553870114840)))) (node (node (node (node (lf 548883) (lf 109957874253848) (lf 548883) (lf 548883)) (node (lf 9076626847213796245654) (lf 15435874356) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101305045) (lf 16844980272) (lf 15101305045) (lf 15101305045)) (node (lf 3162407) (lf 1044953867785797680) (lf 3162407) (lf 3162407))) (node (node (lf 117108525670547) (lf 1008892085149630492) (lf 117108525670547) (lf 117108525670547)) (node (lf 13624713411) (lf 9150503900445091135552) (lf 13624713411) (lf 13624713411)) (node (lf 57731139051561) (lf 84665616777224) (lf 57731139051561) (lf 57731139051561)) (lf 3391829)) (node (node (lf 11476983971) (lf 1117004865827602472) (lf 11476983971) (lf 11476983971)) (node (lf 129207314784459) (lf 136354475212896) (lf 129207314784459) (lf 129207314784459)) (node (lf 974899) (lf 909811792090447884) (lf 974899) (lf 974899)) (lf 774704900767711243)) (node (node (lf 59926672416781) (lf 954857685714108460) (lf 59926672416781) (lf 59926672416781)) (node (lf 9003002018649834406036) (lf 81372115501076) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056429) (lf 101165136478230) (lf 2056429) (lf 2056429)) (lf 1008926169741606923))) (node (node (node (lf 2483134469) (lf 136347495727128) (lf 2483134469) (lf 2483134469)) (node (lf 105016045559963) (lf 112162400469046) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101321433) (lf 1103509464806129726) (lf 15101321433) (lf 15101321433)) (node (lf 3309873) (lf 118759604551760) (lf 3309873) (lf 3309873))) (node (node (lf 48929945329673) (lf 1035922479140667432) (lf 48929945329673) (lf 48929945329673)) (node (lf 117111747322053) (lf 918844281857867848) (lf 117111747322053) (lf 117111747322053)) (node (lf 109412288167125515646877738) (lf 1044926379994693640) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3490145)) (node (node (lf 94569074278532) (lf 1117015860944044072) (lf 94569074278532) (lf 94569074278532)) (node (lf 12249124496039062568972) (lf 134700509380616) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2023603) (lf 972881979022753804) (lf 2023603) (lf 2023603)) (lf 136347495235595)) (node (node (lf 7449485359) (lf 126455380754476) (lf 7449485359) (lf 7449485359)) (node (lf 135254830104726) (lf 1130531060154433562) (lf 135254830104726) (lf 135254830104726)) (node (lf 17248821441) (lf 828753601907441700) (lf 17248821441) (lf 17248821441)) (lf 774704900767711256))) (node (node (node (lf 106507) (lf 1116978477548240924) (lf 106507) (lf 106507)) (node (lf 1564735) (lf 8634112154473037873206) (lf 1564735) (lf 1564735)) (node (lf 107598678058756990325784612) (lf 1130534361910591562) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3277119) (lf 1044946171204337738) (lf 3277119) (lf 3277119))) (node (node (lf 1286173) (lf 954863182198259752) (lf 1286173) (lf 1286173)) (node (lf 48933166964805) (lf 136352864600136) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315742797) (lf 1044939574134423560) (lf 7315742797) (lf 7315742797)) (lf 3408241)) (node (node (lf 126456052375714) (lf 981879282806980652) (lf 126456052375714) (lf 126456052375714)) (node (lf 7449731143) (lf 134705744510984) (lf 7449731143) (lf 7449731143)) (node (lf 8121147447) (lf 7969732111551181389844) (lf 8121147447) (lf 8121147447)) (lf 6711312395)) (node (node (lf 3557187603) (lf 12482723892) (lf 3557187603) (lf 3557187603)) (node (lf 16711885013) (lf 134702523793446) (lf 16711885013) (lf 16711885013)) (node (lf 3260681) (lf 972867685371740196) (lf 3260681) (lf 3260681)) (lf 94561490010136))) (node (node (node (lf 10403094675) (lf 8043618171436002656284) (lf 10403094675) (lf 10403094675)) (node (lf 175926223028272) (lf 9150539925943575281722) (lf 175926223028272) (lf 175926223028272)) (node (lf 1071984270166999206) (lf 675621309442588680) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3293511)) (node (node (lf 4228112407) (lf 105559827677224) (lf 4228112407) (lf 4228112407)) (node (lf 48933703852041) (lf 1053958868151599188) (lf 48933703852041) (lf 48933703852041)) (node (lf 1958122) (lf 81367081844748) (lf 1958122) (lf 1958122)) (lf 3375485)) (node (node (lf 90068884532267570048622602) (lf 102266124582956) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1728707) (lf 111058929401868) (lf 1728707) (lf 1728707)) (node (lf 136904835801273) (lf 1044936278552674324) (lf 136904835801273) (lf 136904835801273)) (lf 12885426187)) (node (node (lf 65425170161703) (lf 1008922871206674484) (lf 65425170161703) (lf 65425170161703)) (node (lf 122610379350171) (lf 138001058709546) (lf 122610379350171) (lf 122610379350171)) (node (lf 3227927) (lf 1044936279760633894) (lf 3227927) (lf 3227927)) (lf 128649974415384)))) (node (node (node (node (lf 1335429) (lf 1008918473160097816) (lf 1335429) (lf 1335429)) (node (lf 12886417590) (lf 837769592960401462) (lf 12886417590) (lf 12886417590)) (node (lf 14832803997) (lf 138001461477438) (lf 14832803997) (lf 14832803997)) (node (lf 3326247) (lf 104465953325118) (lf 3326247) (lf 3326247))) (node (node (lf 116558232961156) (lf 10469802012) (lf 116558232961156) (lf 116558232961156)) (node (lf 15235375299) (lf 8634085138372831739968) (lf 15235375299) (lf 15235375299)) (node (lf 66527500509225) (lf 90163174998024) (lf 66527500509225) (lf 66527500509225)) (lf 3539285)) (node (node (lf 15235113123) (lf 116554944118824) (lf 15235113123) (lf 15235113123)) (node (lf 128657491853515) (lf 1117021358502264932) (lf 128657491853515) (lf 128657491853515)) (node (lf 811091) (lf 101166210138124) (lf 811091) (lf 811091)) (lf 954848888546885643)) (node (node (lf 11068532857727317475340) (lf 8634058105779951190060) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14967054547) (lf 1130531059751780372) (lf 14967054547) (lf 14967054547)) (node (lf 2105581) (lf 101165136740374) (lf 2105581) (lf 2105581)) (lf 14630469643))) (node (node (node (lf 11074183301) (lf 15704342552) (lf 11074183301) (lf 11074183301)) (node (lf 9224227824150620029098) (lf 116560447045686) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7181475939) (lf 134703328395332) (lf 7181475939) (lf 7181475939)) (node (lf 3473717) (lf 1044953873154637912) (lf 3473717) (lf 3473717))) (node (node (lf 50031738724379) (lf 100059182432296) (lf 50031738724379) (lf 50031738724379)) (node (lf 954875284611965122) (lf 116561655005256) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 130307900137643) (lf 5369102344) (lf 130307900137643) (lf 130307900137643)) (lf 3424613)) (node (node (lf 1368103) (lf 136347495727144) (lf 1368103) (lf 1368103)) (node (lf 1062970472097464516) (lf 134701314785288) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1859795) (lf 972888576092618764) (lf 1859795) (lf 1859795)) (lf 918828887084204043)) (node (node (lf 4228243495) (lf 837769590141796404) (lf 4228243495) (lf 4228243495)) (node (lf 53332287332377) (lf 134701180649508) (lf 53332287332377) (lf 53332287332377)) (node (lf 3195139) (lf 765702101975515172) (lf 3195139) (lf 3195139)) (lf 981870486713761816))) (node (node (node (lf 42334217805837) (lf 774704904525938716) (lf 42334217805837) (lf 42334217805837)) (node (lf 35738356211743) (lf 7822284280641524072506) (lf 35738356211743) (lf 35738356211743)) (node (lf 61029942616135) (lf 134705744511056) (lf 61029942616135) (lf 61029942616135)) (node (lf 3440961) (lf 8781695132953935151192) (lf 3440961) (lf 3440961))) (node (node (lf 156132597514252) (lf 1035927976698888232) (lf 156132597514252) (lf 156132597514252)) (node (lf 57729796874311) (lf 9150593979034708475980) (lf 57729796874311) (lf 57729796874311)) (node (lf 892973) (lf 1044942872669356040) (lf 892973) (lf 892973)) (lf 3359091)) (node (node (lf 26940786663433) (lf 11543150636) (lf 26940786663433) (lf 26940786663433)) (node (lf 6510223437) (lf 81371712356364) (lf 6510223437) (lf 6510223437)) (node (lf 16712130743) (lf 747678907372978196) (lf 16712130743) (lf 16712130743)) (lf 981884780365135883)) (node (node (lf 12282388627) (lf 1035933474257109044) (lf 12282388627) (lf 12282388627)) (node (lf 123709622493385) (lf 1103489671985922086) (lf 123709622493385) (lf 123709622493385)) (node (lf 3195149) (lf 101166210220070) (lf 3195149) (lf 3195149)) (lf 1008900880973791256))) (node (node (node (lf 12013723795) (lf 8486367050803601473564) (lf 12013723795) (lf 12013723795)) (node (lf 12953575609) (lf 9150566947541339553850) (lf 12953575609) (lf 12953575609)) (node (lf 1908841) (lf 101165002031112) (lf 1908841) (lf 1908841)) (lf 3195211)) (node (node (lf 1843357) (lf 12885426216) (lf 1843357) (lf 1843357)) (node (lf 128107668906181) (lf 128657088397396) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449944145) (lf 81368558239756) (lf 7449944145) (lf 7449944145)) (lf 3473789)) (node (node (lf 129205167038635) (lf 8486367059599694495788) (lf 129205167038635) (lf 129205167038635)) (node (lf 1744981) (lf 134706147213324) (lf 1744981) (lf 1744981)) (node (lf 9187586568371679461560) (lf 7969876226739257507860) (lf 9187586568371679461560) (lf 9187586568371679461560)) (lf 1053952271081603083)) (node (node (lf 101717107957911) (lf 1053962166686400564) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610245066907) (lf 138000118448170) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162395) (lf 93463857463338) (lf 3162395) (lf 3162395)) (lf 1008906378532012056))))) (node (node (node (node (node (lf 155653) (lf 12482723864) (lf 155653) (lf 155653)) (node (lf 105015642841239) (lf 1117015860944044084) (lf 105015642841239) (lf 105015642841239)) (node (lf 9224371956933029609626) (lf 16845832240) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3440925) (lf 118759604551728) (lf 3440925) (lf 3440925))) (node (node (lf 1220629) (lf 9150503880653881835548) (lf 1220629) (lf 1220629)) (node (lf 1153027620231151800) (lf 12483067962) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047274569) (lf 1044916484389896200) (lf 7047274569) (lf 7047274569)) (lf 3490125)) (node (node (lf 2617548835) (lf 1117002666804314152) (lf 2617548835) (lf 2617548835)) (node (lf 1663051) (lf 126458467762266) (lf 1663051) (lf 1663051)) (node (lf 7047094321) (lf 1044916484389896204) (lf 7047094321) (lf 7047094321)) (lf 102258473893899)) (node (node (lf 128655344099490) (lf 109962706092076) (lf 128655344099490) (lf 128655344099490)) (node (lf 12544308436063486509076) (lf 1130494775867523092) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1007675) (lf 8560262109091584475156) (lf 1007675) (lf 1007675)) (lf 981901273039798283))) (node (node (node (lf 106663500726404) (lf 14227767320) (lf 106663500726404) (lf 106663500726404)) (node (lf 16644571321) (lf 8265042165009354391606) (lf 16644571321) (lf 16644571321)) (node (lf 15034212570) (lf 16845832272) (lf 15034212570) (lf 15034212570)) (node (lf 3309867) (lf 111063023042630) (lf 3309867) (lf 3309867))) (node (node (lf 10256524826167014998022) (lf 837764092583575592) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 55531042054213) (lf 12885721152) (lf 55531042054213) (lf 55531042054213)) (node (lf 136355080093896) (lf 90165322481672) (lf 136355080093896) (lf 136355080093896)) (lf 3440987)) (node (node (lf 55528894308389) (lf 1008926169741606952) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535388921869) (lf 136355146301546) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056437) (lf 111055640854540) (lf 2056437) (lf 2056437)) (lf 10469212171)) (node (node (lf 129753983303844) (lf 9150593961442522431532) (lf 129753983303844) (lf 129753983303844)) (node (lf 14967005335) (lf 1130496975293464602) (lf 14967005335) (lf 14967005335)) (node (lf 2007229) (lf 84667764441114) (lf 2007229) (lf 2007229)) (lf 128649974808587))) (node (node (node (lf 319495) (lf 837755296490520604) (lf 319495) (lf 319495)) (node (lf 12953559227) (lf 8634085132875273601078) (lf 12953559227) (lf 12953559227)) (node (lf 15504007331) (lf 16442327110) (lf 15504007331) (lf 15504007331)) (node (lf 3359035) (lf 1044942872669372484) (lf 3359035) (lf 3359035))) (node (node (lf 120409073885339) (lf 123151745187880) (lf 120409073885339) (lf 120409073885339)) (node (lf 954875284611965060) (lf 123158724870216) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 9224444023324234498250) (lf 12348604424) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3359083)) (node (node (lf 88859811120685952419553286) (lf 15704342568) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5436465227) (lf 16845832200) (lf 5436465227) (lf 5436465227)) (node (lf 958565) (lf 828747003763834900) (lf 958565) (lf 958565)) (lf 1053936877918584843)) (node (node (lf 3288703017) (lf 12214255668) (lf 3288703017) (lf 3288703017)) (node (lf 53332287234073) (lf 1103509463061299236) (lf 53332287234073) (lf 53332287234073)) (node (lf 3449251) (lf 972867685371478052) (lf 3449251) (lf 3449251)) (lf 94560953106456))) (node (node (node (lf 647215) (lf 85768618278940) (lf 647215) (lf 647215)) (node (lf 105565935583414) (lf 105565599039546) (lf 105565935583414) (lf 105565935583414)) (node (lf 131407277777123) (lf 1103512766159634536) (lf 131407277777123) (lf 131407277777123)) (lf 3178821)) (node (node (lf 14832345243) (lf 954865381221548072) (lf 14832345243) (lf 14832345243)) (node (lf 48933703852101) (lf 9150621000632472748108) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906726061) (lf 127550328799240) (lf 15906726061) (lf 15906726061)) (lf 3424633)) (node (node (lf 57727112224777) (lf 8633895976193365557292) (lf 57727112224777) (lf 57727112224777)) (node (lf 6107586627) (lf 90168208162828) (lf 6107586627) (lf 6107586627)) (node (lf 13872496543863466164312) (lf 81369229557780) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 102261292744715)) (node (node (lf 1387172460461703204) (lf 1117002666804314164) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1794139) (lf 134701315129382) (lf 1794139) (lf 1794139)) (node (lf 3211535) (lf 855785095410728998) (lf 3211535) (lf 3211535)) (lf 102258474123288)))) (node (node (node (node (lf 286731) (lf 918844280247222296) (lf 286731) (lf 286731)) (node (lf 7010591510958326464662) (lf 136347495727156) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832853205) (lf 16844898352) (lf 14832853205) (lf 14832853205)) (node (lf 3195173) (lf 1044939574134423600) (lf 3195173) (lf 3195173))) (node (node (lf 46732801155093) (lf 116558702215196) (lf 46732801155093) (lf 46732801155093)) (node (lf 5033746499) (lf 109964048269376) (lf 5033746499) (lf 5033746499)) (node (lf 7047258153) (lf 855766396733407240) (lf 7047258153) (lf 7047258153)) (lf 3244369)) (node (node (lf 11476967587) (lf 1008918473160097832) (lf 11476967587) (lf 11476967587)) (node (lf 99740291179273090748661770) (lf 1117015860944076896) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1007735) (lf 82466593488908) (lf 1007735) (lf 1007735)) (lf 123151744958475)) (node (node (lf 24741897609229) (lf 9150503889449974857772) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311307415701) (lf 1130511268542185492) (lf 119311307415701) (lf 119311307415701)) (node (lf 1007725) (lf 738672807629848598) (lf 1007725) (lf 1007725)) (lf 1117009263874179083))) (node (node (node (lf 2483101701) (lf 123152013983768) (lf 2483101701) (lf 2483101701)) (node (lf 11585104751532957909034) (lf 8265060179407863906358) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 193520556818520) (lf 138004682702958) (lf 193520556818520) (lf 193520556818520)) (node (lf 3506477) (lf 130854232637510) (lf 3506477) (lf 3506477))) (node (node (lf 13745439023113) (lf 981879282806915112) (lf 13745439023113) (lf 13745439023113)) (node (lf 112713432342723) (lf 136352327729216) (lf 112713432342723) (lf 112713432342723)) (node (lf 61030076604459) (lf 101166210138120) (lf 61030076604459) (lf 61030076604459)) (lf 3318163)) (node (node (lf 88255274378863047984037892) (lf 14630469672) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12249124497688531386436) (lf 81372115009544) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2056439) (lf 111063023042572) (lf 2056439) (lf 2056439)) (lf 116553870016519)) (node (node (lf 3288719403) (lf 1116987273641754668) (lf 3288719403) (lf 3288719403)) (node (lf 1108007568621060246) (lf 909811795379175450) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 9445858999802391134396) (lf 7969849208440028119066) (lf 9445858999802391134396) (lf 9445858999802391134396)) (lf 15704342539))) (node (node (node (lf 9740205143286557491204) (lf 1008892084880736284) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12953559197) (lf 1053942375477182518) (lf 12953559197) (lf 12953559197)) (node (lf 59930430972003) (lf 138004682096710) (lf 59930430972003) (lf 59930430972003)) (node (lf 3506491) (lf 118753162035270) (lf 3506491) (lf 3506491))) (node (node (lf 119859250954395) (lf 837769590141796392) (lf 119859250954395) (lf 119859250954395)) (node (lf 12027736546106338197510) (lf 126457259802696) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1941613) (lf 122058139484168) (lf 1941613) (lf 1941613)) (lf 3506539)) (node (node (lf 15436406946) (lf 864785690750517292) (lf 15436406946) (lf 15436406946)) (node (lf 5302214727) (lf 16442327048) (lf 5302214727) (lf 5302214727)) (node (lf 2007253) (lf 828752501322055700) (lf 2007253) (lf 2007253)) (lf 112155286732811)) (node (node (lf 1466419) (lf 102261292744756) (lf 1466419) (lf 1466419)) (node (lf 12691900403601361141784) (lf 1130496976098770982) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3178761) (lf 101166076264484) (lf 3178761) (lf 3178761)) (lf 6711214104))) (node (node (node (lf 1812111379) (lf 819740900799725596) (lf 1812111379) (lf 1812111379)) (node (lf 1581121) (lf 9150503897146556252218) (lf 1581121) (lf 1581121)) (node (lf 131407143526567) (lf 93461307031560) (lf 131407143526567) (lf 131407143526567)) (lf 3211591)) (node (node (lf 2080595991) (lf 12482723880) (lf 2080595991) (lf 2080595991)) (node (lf 48933166948361) (lf 119860995244116) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449960551) (lf 738671705165299724) (lf 7449960551) (lf 7449960551)) (lf 3539321)) (node (node (lf 58827831877675) (lf 837764095402262572) (lf 58827831877675) (lf 58827831877675)) (node (lf 14295916739) (lf 107760394469388) (lf 14295916739) (lf 14295916739)) (node (lf 141303956185305) (lf 101165002440724) (lf 141303956185305) (lf 141303956185305)) (lf 12482723851)) (node (node (lf 1499191) (lf 1117004865827602484) (lf 1499191) (lf 1499191)) (node (lf 12765696389844702937114) (lf 1130534359494672422) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3326223) (lf 101166210482214) (lf 3326223) (lf 3326223)) (lf 119852807651352)))) (node (node (node (node (lf 548899) (lf 1053952271081603096) (lf 548899) (lf 548899)) (node (lf 9076653869361651826838) (lf 15704342580) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305037) (lf 138003608223792) (lf 15101305037) (lf 15101305037)) (node (lf 3211559) (lf 1071975465952673840) (lf 3211559) (lf 3211559))) (node (node (lf 117108525670533) (lf 8634085118581622439964) (lf 117108525670533) (lf 117108525670533)) (node (lf 14161584323) (lf 112163071557696) (lf 14161584323) (lf 14161584323)) (node (lf 8121032777) (lf 101165404733448) (lf 8121032777) (lf 8121032777)) (lf 3424597)) (node (node (lf 12013854883) (lf 13690830888) (lf 12013854883) (lf 12013854883)) (node (lf 129207314768067) (lf 1053968763756265572) (lf 129207314768067) (lf 129207314768067)) (node (lf 1007715) (lf 84667764260876) (lf 1007715) (lf 1007715)) (lf 85765396856843)) (node (node (lf 59926403915789) (lf 8634031084182186917932) (lf 59926403915789) (lf 59926403915789)) (node (lf 9002984002601856041108) (lf 972858891627593748) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2056413) (lf 82468741185558) (lf 2056413) (lf 2056413)) (lf 119853479051275))) (node (node (node (lf 4630618117) (lf 819224) (lf 4630618117) (lf 4630618117)) (node (lf 105015911276699) (lf 8265096208204882935862) (lf 105015911276699) (lf 105015911276699)) (node (lf 1153045214564942040) (lf 1130534361105285182) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3375413) (lf 122058139484240) (lf 3375413) (lf 3375413))) (node (node (lf 1261056275853246472) (lf 1053936877918584872) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 112713432342661) (lf 9150503904843137646664) (lf 112713432342661) (lf 112713432342661)) (node (lf 131407546245323) (lf 93461709930504) (lf 131407546245323) (lf 131407546245323)) (lf 3514795)) (node (node (lf 11074289796) (lf 15033172008) (lf 11074289796) (lf 11074289796)) (node (lf 12249124497688531337228) (lf 137999044263944) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 2056419) (lf 909834881834975244) (lf 2056419) (lf 2056419)) (lf 327691)) (node (node (lf 3154468903) (lf 9150638997438796218412) (lf 3154468903) (lf 3154468903)) (node (lf 1777753) (lf 1130534358689366042) (lf 1777753) (lf 1777753)) (node (lf 141303889002688) (lf 747687703466000420) (lf 141303889002688) (lf 141303889002688)) (lf 819740897712504856))) (node (node (node (lf 221195) (lf 10469310492) (lf 221195) (lf 221195)) (node (lf 35738356244535) (lf 126456051843126) (lf 35738356244535) (lf 35738356244535)) (node (lf 107598678076771388835266596) (lf 118755510911056) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3350935) (lf 1044953867785797712) (lf 3350935) (lf 3350935))) (node (node (lf 15944730714125) (lf 981884780365135912) (lf 15944730714125) (lf 15944730714125)) (node (lf 57729259987013) (lf 116561923440716) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315742765) (lf 107756837699592) (lf 7315742765) (lf 7315742765)) (lf 3441009)) (node (node (lf 26940786663461) (lf 1008900880973856812) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449862223) (lf 138004279394312) (lf 7449862223) (lf 7449862223)) (node (lf 7986798647) (lf 8560027921910960783380) (lf 7986798647) (lf 7986798647)) (lf 136347495333899)) (node (node (lf 3959873587) (lf 918839882200645684) (lf 3959873587) (lf 3959873587)) (node (lf 15101272265) (lf 101166210834470) (lf 15101272265) (lf 15101272265)) (node (lf 3293449) (lf 1044925280483409956) (lf 3293449) (lf 3293449)) (lf 864785690750451736))) (node (node (node (lf 12013707411) (lf 9150422815860589019164) (lf 12013707411) (lf 12013707411)) (node (lf 21475369008) (lf 116560715481146) (lf 21475369008) (lf 21475369008)) (node (lf 1108013067185963174) (lf 738671705165299720) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3342663)) (node (node (lf 6375596055) (lf 1035933474257109032) (lf 6375596055) (lf 6375596055)) (node (lf 57729796874249) (lf 1117009263874310228) (lf 57729796874249) (lf 57729796874249)) (node (lf 1958118) (lf 101165002031116) (lf 1958118) (lf 1958118)) (lf 3391869)) (node (node (lf 90068884532267569981440010) (lf 7822284272944942678060) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1728659) (lf 16442327052) (lf 1728659) (lf 1728659)) (node (lf 9445854497302812360920) (lf 1071957876316946452) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 954873077803057163)) (node (node (lf 11437512784544503578662) (lf 116554944118836) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 121510733439131) (lf 1130507971483648042) (lf 121510733439131) (lf 121510733439131)) (node (lf 3277079) (lf 1071957877524906022) (lf 3277079) (lf 3277079)) (lf 136347495333912)))) (node (node (node (node (lf 1597573) (lf 112156897542168) (lf 1597573) (lf 1597573)) (node (lf 136352328261814) (lf 102266795671606) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832738461) (lf 12349038662) (lf 14832738461) (lf 14832738461)) (node (lf 3408169) (lf 972881985465417790) (lf 3408169) (lf 3408169))) (node (node (lf 116558702747780) (lf 128653330300956) (lf 116558702747780) (lf 116558702747780)) (node (lf 1613893) (lf 123158187999296) (lf 1613893) (lf 1613893)) (node (lf 136904835915977) (lf 101166075904008) (lf 136904835915977) (lf 136904835915977)) (lf 3178841)) (node (node (lf 1351717) (lf 1035944469373550632) (lf 1351717) (lf 1351717)) (node (lf 1053962173263995074) (lf 15704342628) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 811059) (lf 909818389160312844) (lf 811059) (lf 811059)) (lf 981870486713761803)) (node (node (lf 11068532859376786243596) (lf 9150566939844758159404) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14564352151) (lf 1130488178931875862) (lf 14564352151) (lf 14564352151)) (node (lf 2105565) (lf 1044917583902015510) (lf 2105565) (lf 2105565)) (lf 123152013983755))) (node (node (node (lf 13221666949) (lf 16643981336) (lf 13221666949) (lf 13221666949)) (node (lf 9224227824150620029082) (lf 8265123229802647207990) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6778806339) (lf 107760394567748) (lf 6778806339) (lf 6778806339)) (node (lf 3506485) (lf 1071975470918910040) (lf 3506485) (lf 3506485))) (node (node (lf 85231410240267290920763402) (lf 105557411659816) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 7822338331541218279556) (lf 9150566955237920948296) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131407411962059) (lf 118753161773064) (lf 131407411962059) (lf 131407411962059)) (lf 3457381)) (node (node (lf 56628540137507) (lf 819240) (lf 56628540137507) (lf 56628540137507)) (node (lf 120960038027460) (lf 16442064904) (lf 120960038027460) (lf 120960038027460)) (node (lf 1859763) (lf 1044946171204288524) (lf 1859763) (lf 1859763)) (lf 954857684640038923)) (node (node (lf 7449468967) (lf 918834384642424884) (lf 7449468967) (lf 7449468967)) (node (lf 66526426865737) (lf 90168208261156) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227907) (lf 8560054952304818077732) (lf 3227907) (lf 3227907)) (lf 1008892084880637976))) (node (node (node (lf 9887652997285959254020) (lf 9150359765465805717532) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11732417495893935570990) (lf 864793389747929146) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 61029942616103) (lf 127551604064336) (lf 61029942616103) (lf 61029942616103)) (lf 3473729)) (node (node (lf 1279038238836817932) (lf 1053942375476805672) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 44535120453641) (lf 1035940071327170636) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315693645) (lf 5369282568) (lf 7315693645) (lf 7315693645)) (lf 3506547)) (node (node (lf 57727649128487) (lf 7527091331768779194412) (lf 57727649128487) (lf 57727649128487)) (node (lf 6510223433) (lf 134700106678284) (lf 6510223433) (lf 6510223433)) (node (lf 2023655) (lf 765693303735009300) (lf 2023655) (lf 2023655)) (lf 1008906378532012043)) (node (node (lf 12550824099) (lf 12885426228) (lf 12550824099) (lf 12550824099)) (node (lf 136904298930389) (lf 1130511269750145062) (lf 136904298930389) (lf 136904298930389)) (node (lf 3244301) (lf 91264834207782) (lf 3244301) (lf 3244301)) (lf 94564711235608))) (node (node (node (lf 14161207443) (lf 105563585773596) (lf 14161207443) (lf 14161207443)) (node (lf 141300197744825) (lf 119859250413626) (lf 141300197744825) (lf 141300197744825)) (node (lf 7047274597) (lf 855765297221763080) (lf 7047274597) (lf 7047274597)) (lf 3244363)) (node (node (lf 15101075613) (lf 918844280247222312) (lf 15101075613) (lf 15101075613)) (node (lf 127557845983428) (lf 136353669906516) (lf 127557845983428) (lf 127557845983428)) (node (lf 7449944113) (lf 909808493555515404) (lf 7449944113) (lf 7449944113)) (lf 3506557)) (node (node (lf 129205167022243) (lf 9150449846254446313516) (lf 129205167022243) (lf 129205167022243)) (node (lf 48933972254741) (lf 138004682096652) (lf 48933972254741) (lf 48933972254741)) (node (lf 9445854496202495295672) (lf 81369229738004) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 954875276826345483)) (node (node (lf 105015777091751) (lf 1117012562409111604) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610245001371) (lf 1130525563669954602) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195163) (lf 1044928579018031146) (lf 3195163) (lf 3195163)) (lf 100062269456408))))) (node (node (node (node (node (lf 286725) (lf 918839882200645656) (lf 286725) (lf 286725)) (node (lf 100617327796375) (lf 15033172020) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224362949183415074970) (lf 138001460478000) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3473693) (lf 127555697705008) (lf 3473693) (lf 3473693))) (node (node (lf 29139004465171) (lf 112160655638556) (lf 29139004465171) (lf 29139004465171)) (node (lf 1597507) (lf 9150639005135377612858) (lf 1597507) (lf 1597507)) (node (lf 7047274537) (lf 1071938082556772360) (lf 7047274537) (lf 7047274537)) (lf 3539277)) (node (node (lf 2885984291) (lf 13422362664) (lf 2885984291) (lf 2885984291)) (node (lf 58829979623499) (lf 128657491050586) (lf 58829979623499) (lf 58829979623499)) (node (lf 1657385143260479568) (lf 1071938082556772364) (lf 1657385143260479568) (lf 1657385143260479568)) (lf 112155286503435)) (node (node (lf 1417261) (lf 8265060173910305767468) (lf 1417261) (lf 1417261)) (node (lf 119311307530437) (lf 134700106907668) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056427) (lf 7969687076654419230742) (lf 2056427) (lf 2056427)) (lf 1008922871206674443))) (node (node (node (lf 1089541) (lf 119853479051288) (lf 1089541) (lf 1089541)) (node (lf 1531963) (lf 8633977046484216512566) (lf 1531963) (lf 1531963)) (node (lf 1843297) (lf 118759604838488) (lf 1843297) (lf 1843297)) (node (lf 3375405) (lf 12348686406) (lf 3375405) (lf 3375405))) (node (node (lf 10256632915856606773254) (lf 864785690750451752) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 55531042086981) (lf 8634112159970596012096) (lf 55531042086981) (lf 55531042086981)) (node (lf 16644907208) (lf 972867685371379720) (lf 16644907208) (lf 16644907208)) (lf 3473755)) (node (node (lf 55528894341157) (lf 119853479051304) (lf 55528894341157) (lf 55528894341157)) (node (lf 42336231399437) (lf 138002266234954) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007267) (lf 5369102348) (lf 2007267) (lf 2007267)) (lf 94560953106443)) (node (node (lf 129754989961386) (lf 123156845821996) (lf 129754989961386) (lf 129754989961386)) (node (lf 16577716375) (lf 137999044444186) (lf 16577716375) (lf 16577716375)) (node (lf 1941725) (lf 972862187813339162) (lf 1941725) (lf 1941725)) (lf 136347495727115))) (node (node (node (lf 581639) (lf 918820090991149084) (lf 581639) (lf 581639)) (node (lf 12685107373) (lf 9150593966940080570422) (lf 12685107373) (lf 12685107373)) (node (lf 15772442819) (lf 16844980294) (lf 15772442819) (lf 15772442819)) (node (lf 3391803) (lf 972885277557784644) (lf 3391803) (lf 3391803))) (node (node (lf 120409073868947) (lf 6711312424) (lf 120409073868947) (lf 120409073868947)) (node (lf 12027628456416746422278) (lf 1117002666804543560) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 9224444023324234498218) (lf 111063023042568) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3391851)) (node (node (lf 88859811120685952352403462) (lf 16643981352) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436465223) (lf 134703328296968) (lf 5436465223) (lf 5436465223)) (node (lf 958549) (lf 6125057704176870785044) (lf 958549) (lf 958549)) (lf 1116987273641295883)) (node (node (lf 4362477613) (lf 918836583665713204) (lf 4362477613) (lf 4362477613)) (node (lf 66526963769369) (lf 1044925281758674980) (lf 66526963769369) (lf 66526963769369)) (node (lf 3482023) (lf 1044925280483147812) (lf 3482023) (lf 3482023)) (lf 3489988632))) (node (node (node (lf 9961593105864873558022) (lf 1116978477548339228) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 12886466746) (lf 9150485882748046737466) (lf 12886466746) (lf 12886466746)) (node (lf 128108608643239) (lf 81365202731016) (lf 128108608643239) (lf 128108608643239)) (lf 3195205)) (node (node (lf 12684861589) (lf 102261292744744) (lf 12684861589) (lf 12684861589)) (node (lf 57729796874309) (lf 9150639015030982262860) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906480301) (lf 1044953867785797640) (lf 15906480301) (lf 15906480301)) (lf 3449251)) (node (node (lf 57727649128457) (lf 100067101294636) (lf 57727649128457) (lf 57727649128457)) (node (lf 6107586579) (lf 134701314785292) (lf 6107586579) (lf 6107586579)) (node (lf 1693419988264583272) (lf 972858889278455828) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 1053944574500093963)) (node (node (lf 1387172460461703188) (lf 13422362676) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 52232909840411) (lf 137999850012710) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244303) (lf 882806693175001126) (lf 3244303) (lf 3244303)) (lf 109955995041816)))) (node (node (node (node (lf 548875) (lf 954873077803057176) (lf 548875) (lf 548875)) (node (lf 9076653869361651925158) (lf 819252) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832853197) (lf 138002265882672) (lf 14832853197) (lf 14832853197)) (node (lf 3227941) (lf 118753162035248) (lf 3227941) (lf 3227941))) (node (node (lf 46732801187861) (lf 9150566931048665137180) (lf 46732801187861) (lf 46732801187861)) (node (lf 5570617411) (lf 8265060184905422045248) (lf 5570617411) (lf 5570617411)) (node (lf 66527500738633) (lf 738675003700232200) (lf 66527500738633) (lf 66527500738633)) (lf 3342673)) (node (node (lf 12013838499) (lf 112156897542184) (lf 12013838499) (lf 12013838499)) (node (lf 120410282221763) (lf 15033204832) (lf 120410282221763) (lf 120410282221763)) (node (lf 974947) (lf 738675003700232204) (lf 974947) (lf 974947)) (lf 6711083019)) (node (node (lf 26941055082509) (lf 112161729380396) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510330671253) (lf 81371712847892) (lf 121510330671253) (lf 121510330671253)) (node (lf 208915397509228) (lf 828753600967917590) (lf 208915397509228) (lf 208915397509228)) (lf 14227767303))) (node (node (node (lf 4630585349) (lf 15033171992) (lf 4630585349) (lf 4630585349)) (node (lf 11585104751532957909018) (lf 918834386253217846) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 193520556818512) (lf 134702925742142) (lf 193520556818512) (lf 193520556818512)) (node (lf 3522861) (lf 111063023091786) (lf 3522861) (lf 3522861))) (node (node (lf 48929945346069) (lf 1008900880973791272) (lf 48929945346069) (lf 48929945346069)) (node (lf 117111478853827) (lf 7822338331533634011208) (lf 117111478853827) (lf 117111478853827)) (node (lf 109412288176133265261609034) (lf 91264834125832) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3408225)) (node (node (lf 94569074278532) (lf 123152013983784) (lf 94569074278532) (lf 94569074278532)) (node (lf 12248998395249496195084) (lf 137998641561608) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2023651) (lf 12348686348) (lf 2023651) (lf 2023651)) (lf 116553870016523)) (node (node (lf 3288719399) (lf 11543543852) (lf 3288719399) (lf 3288719399)) (node (lf 135254427451542) (lf 137999044706330) (lf 135254427451542) (lf 135254427451542)) (node (lf 17249018081) (lf 972862187813601306) (lf 17249018081) (lf 17249018081)) (lf 16643981323))) (node (node (node (lf 9740205152082650513412) (lf 85768618180636) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12684992669) (lf 1116992771199893558) (lf 12684992669) (lf 12684992669)) (node (lf 107598678076773038304280644) (lf 138002265931850) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3522875) (lf 127550328799302) (lf 3522875) (lf 3522875))) (node (node (lf 981886983818403986) (lf 864791188308672552) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1646665) (lf 9150639012831959007304) (lf 1646665) (lf 1646665)) (node (lf 893035) (lf 127555697704968) (lf 893035) (lf 893035)) (lf 3539307)) (node (node (lf 126456052375714) (lf 918828887084269612) (lf 126456052375714) (lf 126456052375714)) (node (lf 7449731147) (lf 16844980232) (lf 7449731147) (lf 7449731147)) (node (lf 2023543) (lf 7231862348601457147924) (lf 2023543) (lf 2023543)) (lf 116553870114827)) (node (node (lf 3691421747) (lf 1053944574500094004) (lf 3691421747) (lf 3691421747)) (node (lf 15101272277) (lf 134701314867238) (lf 15101272277) (lf 15101272277)) (node (lf 3211529) (lf 1044936279626416164) (lf 3211529) (lf 3211529)) (lf 136347495235608))) (node (node (node (lf 1812127763) (lf 100066027552796) (lf 1812127763) (lf 1812127763)) (node (lf 175926223028272) (lf 112162668904506) (lf 175926223028272) (lf 175926223028272)) (node (lf 135805726941351) (lf 3221323784) (lf 135805726941351) (lf 135805726941351)) (lf 3227975)) (node (node (lf 4228112411) (lf 918839882200645672) (lf 4228112411) (lf 4228112411)) (node (lf 57729259970569) (lf 1008922871475208276) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040935654) (lf 747678904554258444) (lf 16040935654) (lf 16040935654)) (lf 3187075)) (node (node (lf 90067113590792198824411146) (lf 8633913990591875072044) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14295916691) (lf 16442245132) (lf 14295916691) (lf 14295916691)) (node (lf 141303956185273) (lf 909828289731313684) (lf 141303956185273) (lf 141303956185273)) (lf 105559827677195)) (node (node (lf 34638307680295) (lf 13690830900) (lf 34638307680295) (lf 34638307680295)) (node (lf 12765696388194831515674) (lf 134701583302698) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3195157) (lf 972878685722574886) (lf 3195157) (lf 3195157)) (lf 123151745187864)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13422362648) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 9076653868811560468630) (lf 16643981364) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101304989) (lf 134705744511024) (lf 15101304989) (lf 15101304989)) (node (lf 3227943) (lf 1071984262045827120) (lf 3227943) (lf 3227943))) (node (node (lf 85771907383428) (lf 9150593952646429409308) (lf 85771907383428) (lf 85771907383428)) (node (lf 15235326147) (lf 116561118134336) (lf 15235326147) (lf 15235326147)) (node (lf 8121032745) (lf 747687700647411720) (lf 8121032745) (lf 8121032745)) (lf 3473749)) (node (node (lf 15235080355) (lf 981901273039798312) (lf 15235080355) (lf 15235080355)) (node (lf 119860459299010) (lf 1117019159478976612) (lf 119860459299010) (lf 119860459299010)) (node (lf 1007699) (lf 90165322481676) (lf 1007699) (lf 1007699)) (lf 900805692213133323)) (node (node (lf 11068532859376786292772) (lf 9150539918246993887276) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 9003002017000365523092) (lf 1103509461987557396) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056381) (lf 855785094336987158) (lf 2056381) (lf 2056381)) (lf 1053962166686400523))) (node (node (node (lf 4630683653) (lf 1117019159478976536) (lf 4630683653) (lf 4630683653)) (node (lf 105015911211163) (lf 954863183272247350) (lf 105015911211163) (lf 105015911211163)) (node (lf 1859683) (lf 134703328313412) (lf 1859683) (lf 1859683)) (node (lf 3391797) (lf 127555697705040) (lf 3391797) (lf 3391797))) (node (node (lf 1269787) (lf 1116987273641295912) (lf 1269787) (lf 1269787)) (node (lf 117111478853765) (lf 112163608428616) (lf 117111478853765) (lf 117111478853765)) (node (lf 131407546245291) (lf 12348424200) (lf 131407546245291) (lf 131407546245291)) (lf 3375461)) (node (node (lf 94569074278532) (lf 126450683117608) (lf 94569074278532) (lf 94569074278532)) (node (lf 121509793849541) (lf 134701180551176) (lf 121509793849541) (lf 121509793849541)) (node (lf 2056403) (lf 111055641034764) (lf 2056403) (lf 2056403)) (lf 837764092583575563)) (node (node (lf 4228243499) (lf 128654404042796) (lf 4228243499) (lf 4228243499)) (node (lf 53332287332425) (lf 1103473179177041956) (lf 53332287332425) (lf 53332287332425)) (node (lf 3162371) (lf 7969741127546529169444) (lf 3162371) (lf 3162371)) (lf 837755296490422296))) (node (node (node (lf 352267) (lf 774704901304713244) (lf 352267) (lf 352267)) (node (lf 35738356244511) (lf 128655075131446) (lf 35738356244511) (lf 35738356244511)) (node (lf 107598678076773038304034852) (lf 138003608223824) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3375425) (lf 1071975465952673872) (lf 3375425) (lf 3375425))) (node (node (lf 1279038238836817932) (lf 1008906378532012072) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 40136939708425) (lf 119860458373196) (lf 40136939708425) (lf 40136939708425)) (node (lf 893029) (lf 107757508788232) (lf 893029) (lf 893029)) (lf 3457393)) (node (node (lf 22542605918217) (lf 94564711301164) (lf 22542605918217) (lf 22542605918217)) (node (lf 53331750395977) (lf 134706147213320) (lf 53331750395977) (lf 53331750395977)) (node (lf 16712130791) (lf 747678905225494548) (lf 16712130791) (lf 16712130791)) (lf 425995)) (node (node (lf 12550856883) (lf 954868679756480564) (lf 12550856883) (lf 12550856883)) (node (lf 16711950553) (lf 138001058676774) (lf 16711950553) (lf 16711950553)) (node (lf 3326217) (lf 8560262117887677497380) (lf 3326217) (lf 3326217)) (lf 954857684640038936))) (node (node (node (lf 14161191059) (lf 102265050841116) (lf 14161191059) (lf 14161191059)) (node (lf 106115691421881) (lf 981886980059775034) (lf 106115691421881) (lf 106115691421881)) (node (lf 1108016365787996326) (lf 747678904554258440) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3408201)) (node (node (lf 6375858207) (lf 1053947873035026472) (lf 6375858207) (lf 6375858207)) (node (lf 57730333745161) (lf 14227898452) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040935654) (lf 855765297221763084) (lf 16040935654) (lf 16040935654)) (lf 3416479)) (node (node (lf 102815948431523) (lf 8265006130714777223212) (lf 102815948431523) (lf 102815948431523)) (node (lf 14698569923) (lf 8255045644) (lf 14698569923) (lf 14698569923)) (node (lf 9445854497302812360888) (lf 7969849205141493235732) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 981894675969933323)) (node (node (lf 11437512780695877238806) (lf 1117009263874179124) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 121510733373595) (lf 138000118366250) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293463) (lf 1044926379995037734) (lf 3293463) (lf 3293463)) (lf 426008)))) (node (node (node (node (lf 1335443) (lf 13690830872) (lf 1335443) (lf 1335443)) (node (lf 136352328261814) (lf 7527136373262611120182) (lf 136352328261814) (lf 136352328261814)) (node (lf 1826911) (lf 12348989520) (lf 1826911) (lf 1826911)) (node (lf 3162411) (lf 107764488126532) (lf 3162411) (lf 3162411))) (node (node (lf 1237015) (lf 136349911810076) (lf 1237015) (lf 1237015)) (node (lf 55530505150531) (lf 1035933474257403968) (lf 55530505150531) (lf 55530505150531)) (node (lf 136355080093896) (lf 855774093314916360) (lf 136355080093896) (lf 136355080093896)) (lf 3277145)) (node (node (lf 55528894275619) (lf 1053958868151468072) (lf 55528894275619) (lf 55528894275619)) (node (lf 128657491845314) (lf 16643981412) (lf 128657491845314) (lf 128657491845314)) (node (lf 679987) (lf 909820588183601164) (lf 679987) (lf 679987)) (lf 1008892084880637963)) (node (node (lf 103915460059301) (lf 119858310889516) (lf 103915460059301) (lf 103915460059301)) (node (lf 16577716441) (lf 1130496975025029142) (lf 16577716441) (lf 16577716441)) (node (lf 2105533) (lf 6125057707475405668378) (lf 2105533) (lf 2105533)) (lf 1053965465221333003))) (node (node (node (lf 13221798021) (lf 774704900767809564) (lf 13221798021) (lf 13221798021)) (node (lf 9224227824150619963546) (lf 119858981978166) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7181492323) (lf 138001863278660) (lf 7181492323) (lf 7181492323)) (node (lf 3522869) (lf 1071984267011932264) (lf 3522869) (lf 3522869))) (node (node (lf 85232590957989897410068490) (lf 112155286732840) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 918844288368394372) (lf 119860189937736) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 131407411962027) (lf 127550328537096) (lf 131407411962027) (lf 131407411962027)) (lf 3506533)) (node (node (lf 88858040197222780681601030) (lf 1117019159478976552) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 129757137707210) (lf 16844718088) (lf 129757137707210) (lf 129757137707210)) (node (lf 1728691) (lf 127550328799244) (lf 1728691) (lf 1728691)) (lf 981879282806915083)) (node (node (lf 7449600047) (lf 981884780365135924) (lf 7449600047) (lf 7449600047)) (node (lf 48933972287513) (lf 134702523777060) (lf 48933972287513) (lf 48933972287513)) (node (lf 3252619) (lf 101166076002340) (lf 3252619) (lf 3252619)) (lf 85768618082328))) (node (node (node (lf 9887797112474035109892) (lf 94568469331996) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 11732417495893935505438) (lf 8486367067296275890234) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 57731273252903) (lf 134706147213392) (lf 57731273252903) (lf 57731273252903)) (lf 3506497)) (node (node (lf 156132597465100) (lf 12214255656) (lf 156132597465100) (lf 156132597465100)) (node (lf 57730333745223) (lf 1053954470105088076) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315693613) (lf 118753161953288) (lf 7315693613) (lf 7315693613)) (lf 3252619)) (node (node (lf 57727112241161) (lf 8043600165833586163756) (lf 57727112241161) (lf 57727112241161)) (node (lf 12396644407632502292552) (lf 81372115009548) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 16577781943) (lf 828755799856988180) (lf 16577781943) (lf 16577781943)) (lf 864793387331960843)) (node (node (lf 12550824083) (lf 918844280247222324) (lf 12550824083) (lf 12550824083)) (node (lf 136903762026697) (lf 134701315047462) (lf 136903762026697) (lf 136903762026697)) (node (lf 3293453) (lf 972868784883105830) (lf 3293453) (lf 3293453)) (lf 1053936877918584856))) (node (node (node (lf 12013756563) (lf 9150485866255372320796) (lf 12013756563) (lf 12013756563)) (node (lf 17248559295) (lf 123157785346106) (lf 17248559295) (lf 17248559295)) (node (lf 66527500755045) (lf 81368558239752) (lf 66527500755045) (lf 66527500755045)) (lf 3375437)) (node (node (lf 1843393) (lf 954873077803057192) (lf 1843393) (lf 1843393)) (node (lf 14497161412) (lf 8634085152666482901082) (lf 14497161412) (lf 14497161412)) (node (lf 7449747505) (lf 81369229328396) (lf 7449747505) (lf 7449747505)) (lf 3539325)) (node (node (lf 102266125508770) (lf 105564659515436) (lf 102266125508770) (lf 102266125508770)) (node (lf 12544308436063486623812) (lf 1130485979774369812) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2056315) (lf 1044916484390305812) (lf 2056315) (lf 2056315)) (lf 981896874993221643)) (node (node (lf 105015777091735) (lf 14630469684) (lf 105015777091735) (lf 105015777091735)) (node (lf 120410684874907) (lf 1103509463463952426) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277083) (lf 101166478917674) (lf 3277083) (lf 3277083)) (lf 1053942375476805656))))) (node (node (node (node (node (lf 548869) (lf 954868679756480536) (lf 548869) (lf 548869)) (node (lf 105015642742935) (lf 126450683117620) (lf 105015642742935) (lf 105015642742935)) (node (lf 9224371956382669815962) (lf 134703328297008) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3490077) (lf 130854232637488) (lf 3490077) (lf 3490077))) (node (node (lf 29139004497941) (lf 954848889621086236) (lf 29139004497941) (lf 29139004497941)) (node (lf 4765294659) (lf 128655343566906) (lf 4765294659) (lf 4765294659)) (node (lf 8121032805) (lf 82466593488904) (lf 8121032805) (lf 8121032805)) (lf 3178833)) (node (node (lf 2886000675) (lf 954875276826345512) (lf 2886000675) (lf 2886000675)) (node (lf 58829979607107) (lf 136354072559706) (lf 58829979607107) (lf 58829979607107)) (node (lf 1657385143260479536) (lf 738672804676943884) (lf 1657385143260479536) (lf 1657385143260479536)) (lf 116553869885451)) (node (node (lf 26941055131685) (lf 918828888695078956) (lf 26941055131685) (lf 26941055131685)) (node (lf 117112149942421) (lf 81372115238932) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056411) (lf 6272631657866327261206) (lf 2056411) (lf 2056411)) (lf 116554944118795))) (node (node (node (lf 872488965) (lf 1117012562409111576) (lf 872488965) (lf 872488965)) (node (lf 34638576115739) (lf 109963377180726) (lf 34638576115739) (lf 34638576115739)) (node (lf 53332690018385) (lf 134705745166440) (lf 53332690018385) (lf 53332690018385)) (node (lf 3440941) (lf 122058139484230) (lf 3440941) (lf 3440941))) (node (node (lf 12282159251) (lf 918828887084204072) (lf 12282159251) (lf 12282159251)) (node (lf 97926090784102505085681668) (lf 126456722931776) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1925227) (lf 1044925280483049480) (lf 1925227) (lf 1925227)) (lf 3490139)) (node (node (lf 55528894275589) (lf 1053962166686400552) (lf 55528894275589) (lf 55528894275589)) (node (lf 44535388872717) (lf 16441769992) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007251) (lf 127550328537100) (lf 2007251) (lf 2007251)) (lf 100059182333963)) (node (node (lf 1062952877763674276) (lf 1035922479141126188) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 135254830153938) (lf 138001058578458) (lf 135254830153938) (lf 135254830153938)) (node (lf 1941693) (lf 101165405093914) (lf 1941693) (lf 1941693)) (lf 819211))) (node (node (node (lf 40134926082057) (lf 954848888546983964) (lf 40134926082057) (lf 40134926082057)) (node (lf 12685107357) (lf 123157516910646) (lf 12685107357) (lf 12685107357)) (node (lf 15772442787) (lf 134705744511046) (lf 15772442787) (lf 15772442787)) (node (lf 3440955) (lf 1044942872669454404) (lf 3440955) (lf 3440955))) (node (node (lf 102265051635858) (lf 136347495333928) (lf 102265051635858) (lf 102265051635858)) (node (lf 98531217785703672605851654) (lf 13422592072) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9224444023324234301610) (lf 12348686344) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3441003)) (node (node (lf 127005875298467) (lf 819749693805723692) (lf 127005875298467) (lf 127005875298467)) (node (lf 6376005711) (lf 16442245128) (lf 6376005711) (lf 6376005711)) (node (lf 958517) (lf 6272631656766815633428) (lf 958517) (lf 958517)) (lf 11543085067)) (node (node (lf 4362477609) (lf 954865381221548084) (lf 4362477609) (lf 4362477609)) (node (lf 66526426767385) (lf 1103512761596231716) (lf 66526426767385) (lf 66526426767385)) (node (lf 3514795) (lf 1071946878650023972) (lf 3514795) (lf 3514795)) (lf 105557411561496))) (node (node (node (lf 1204243) (lf 10469408796) (lf 1204243) (lf 1204243)) (node (lf 12886466742) (lf 109963645616186) (lf 12886466742) (lf 12886466742)) (node (lf 135805726957799) (lf 90162369495048) (lf 135805726957799) (lf 135805726957799)) (lf 3227973)) (node (node (lf 14832345237) (lf 1053944574500093992) (lf 14832345237) (lf 14832345237)) (node (lf 44535120437257) (lf 128656551526476) (lf 44535120437257) (lf 44535120437257)) (node (lf 130307833036972) (lf 675621309442588684) (lf 130307833036972) (lf 130307833036972)) (lf 3473785)) (node (node (lf 10920940892388331913224) (lf 7379535393577343860780) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1745107) (lf 134701583253516) (lf 1745107) (lf 1745107)) (node (lf 1693419988264583256) (lf 1044916484390125588) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 1116994970222805003)) (node (node (lf 11363716796102272647188) (lf 954875276826345524) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12765696389844703002698) (lf 1130522264866586662) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3260687) (lf 101166210400294) (lf 3260687) (lf 3260687)) (lf 112155286732824)))) (node (node (node (node (lf 286739) (lf 1008916274136809496) (lf 286739) (lf 286739)) (node (lf 9076653869361651925142) (lf 1117019159478976564) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832853149) (lf 16442327088) (lf 14832853149) (lf 14832853149)) (node (lf 3309861) (lf 127550328799280) (lf 3309861) (lf 3309861))) (node (node (lf 83418980732527781374738436) (lf 119857237147676) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 6644359235) (lf 8486421113790339317824) (lf 6644359235) (lf 6644359235)) (node (lf 66527500738601) (lf 747682203089190920) (lf 66527500738601) (lf 66527500738601)) (lf 3375445)) (node (node (lf 15235063971) (lf 1035940071326973992) (lf 15235063971) (lf 15235063971)) (node (lf 129206375243971) (lf 128657893703776) (lf 129206375243971) (lf 129206375243971)) (node (lf 974931) (lf 765696601867108364) (lf 974931) (lf 974931)) (lf 128649974185995)) (node (node (lf 59926672416805) (lf 8265096202707324796972) (lf 59926672416805) (lf 59926672416805)) (node (lf 9003002018649834406084) (lf 134700107169812) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2105595) (lf 765694403246637078) (lf 2105595) (lf 2105595)) (lf 14227767307))) (node (node (node (lf 1409392645) (lf 126450683117592) (lf 1409392645) (lf 1409392645)) (node (lf 11585104749883086422042) (lf 8633995060882726027318) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 193520556769360) (lf 138001460625470) (lf 193520556769360) (lf 193520556769360)) (node (lf 3211569) (lf 1071967774337515594) (lf 3211569) (lf 3211569))) (node (node (lf 48929945346057) (lf 94564711235624) (lf 48929945346057) (lf 48929945346057)) (node (lf 117111747289283) (lf 8265060189303468556360) (lf 117111747289283) (lf 117111747289283)) (node (lf 109412288176133265261609002) (lf 972868784883023880) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3440993)) (node (node (lf 11544076450) (lf 1035951066443415592) (lf 11544076450) (lf 11544076450)) (node (lf 12249124497688531386380) (lf 134700240912392) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2023635) (lf 130854232637452) (lf 2023635) (lf 2023635)) (lf 128649974317067)) (node (node (lf 4228259887) (lf 9150620983040286703660) (lf 4228259887) (lf 4228259887)) (node (lf 135254830153878) (lf 1130522264061280282) (lf 135254830153878) (lf 135254830153878)) (node (lf 17249018049) (lf 747687701318516772) (lf 17249018049) (lf 17249018049)) (lf 85764591550488))) (node (node (node (lf 9740205152083657170950) (lf 1035913683047612444) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 864795044787617948) (lf 12214632502) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 107598678076773038304280612) (lf 1103509465611436106) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244351) (lf 1044953867785797702) (lf 3244351) (lf 3244351))) (node (node (lf 119859250946194) (lf 918834384642424872) (lf 119859250946194) (lf 119859250946194)) (node (lf 44535120453701) (lf 128656283091016) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315742821) (lf 130854232637448) (lf 7315742821) (lf 7315742821)) (lf 3285391)) (node (node (lf 15436529831) (lf 954857684640104492) (lf 15436529831) (lf 15436529831)) (node (lf 6375989319) (lf 138003205521416) (lf 6375989319) (lf 6375989319)) (node (lf 8121147495) (lf 738671708118220820) (lf 8121147495) (lf 8121147495)) (lf 119852807651339)) (node (node (lf 3959857203) (lf 1116994970222805044) (lf 3959857203) (lf 3959857203)) (node (lf 14564368585) (lf 137999849750566) (lf 14564368585) (lf 14564368585)) (node (lf 3227913) (lf 8560145024297365651492) (lf 3227913) (lf 3227913)) (lf 327704))) (node (node (node (lf 10134659219) (lf 7822257242551085383708) (lf 10134659219) (lf 10134659219)) (node (lf 21475369022) (lf 954865382295502906) (lf 21475369022) (lf 21475369022)) (node (lf 1108016365787996386) (lf 111055640559624) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 3260743)) (node (node (lf 6375596059) (lf 1008911876090232872) (lf 6375596059) (lf 6375596059)) (node (lf 57730333810761) (lf 123159530176596) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040935654) (lf 765693303332175884) (lf 16040935654) (lf 16040935654)) (lf 3219847)) (node (node (lf 90068884478223274941366282) (lf 9150422824656682041388) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1794259) (lf 16844898316) (lf 1794259) (lf 1794259)) (node (lf 141303956054201) (lf 101165002522644) (lf 141303956054201) (lf 141303956054201)) (lf 1053947873035026443)) (node (node (lf 34638307581975) (lf 981901273039798324) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610379350219) (lf 138000118186026) (lf 122610379350219) (lf 122610379350219)) (node (lf 3162391) (lf 999900283486847014) (lf 3162391) (lf 3162391)) (lf 6711312408)))) (node (node (node (node (lf 1204357) (lf 954875276826345496) (lf 1204357) (lf 1204357)) (node (lf 136902151184567) (lf 7084387493895012302902) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832804045) (lf 138004682096688) (lf 14832804045) (lf 14832804045)) (node (lf 3309863) (lf 104465953243198) (lf 3309863) (lf 3309863))) (node (node (lf 116558702747794) (lf 1116978477548732444) (lf 116558702747794) (lf 116558702747794)) (node (lf 14161633475) (lf 119859653066816) (lf 14161633475) (lf 14161633475)) (node (lf 7047028777) (lf 765702099425329160) (lf 7047028777) (lf 7047028777)) (lf 3490133)) (node (node (lf 12013887651) (lf 1008922871206674472) (lf 12013887651) (lf 12013887651)) (node (lf 128656552321218) (lf 15435874404) (lf 128656552321218) (lf 128656552321218)) (node (lf 1007667) (lf 1044925280483049484) (lf 1007667) (lf 1007667)) (lf 918820090991050763)) (node (node (lf 11068532859376786292748) (lf 116559775957036) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 9003002018649834291348) (lf 1044916485665652756) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2105589) (lf 101165136658454) (lf 2105589) (lf 2105589)) (lf 1117012562409111563))) (node (node (node (lf 4630814725) (lf 1117021358502264856) (lf 4630814725) (lf 4630814725)) (node (lf 102816351084699) (lf 8634031089679745056822) (lf 102816351084699) (lf 102816351084699)) (node (lf 6913040483) (lf 138001863196740) (lf 6913040483) (lf 6913040483)) (node (lf 3424565) (lf 130854232637520) (lf 3424565) (lf 3424565))) (node (node (lf 50029859676187) (lf 11543085096) (lf 50029859676187) (lf 50029859676187)) (node (lf 117111747289221) (lf 954873078876897352) (lf 117111747289221) (lf 117111747289221)) (node (lf 130307900334251) (lf 104457765781512) (lf 130307900334251) (lf 130307900334251)) (lf 3391845)) (node (node (lf 11544076420) (lf 128649974808616) (lf 11544076420) (lf 11544076420)) (node (lf 130305886871749) (lf 137999715434504) (lf 130305886871749) (lf 130305886871749)) (node (lf 2056371) (lf 111056043720716) (lf 2056371) (lf 2056371)) (lf 864785690750451723)) (node (node (lf 7449468971) (lf 136350985551916) (lf 7449468971) (lf 7449468971)) (node (lf 66526963769429) (lf 1130494776941264932) (lf 66526963769429) (lf 66526963769429)) (node (lf 3187075) (lf 8560036937906308562980) (lf 3187075) (lf 3187075)) (lf 918820090991050776))) (node (node (node (lf 614411) (lf 7822194192156302082076) (lf 614411) (lf 614411)) (node (lf 35738356211759) (lf 136351656640566) (lf 35738356211759) (lf 35738356211759)) (node (lf 1892455) (lf 127551201411152) (lf 1892455) (lf 1892455)) (node (lf 3408193) (lf 1071984262045827152) (lf 3408193) (lf 3408193))) (node (node (lf 156132597514260) (lf 100062269456424) (lf 156132597514260) (lf 156132597514260)) (node (lf 48933703852103) (lf 1008918473428697164) (lf 48933703852103) (lf 48933703852103)) (node (lf 893005) (lf 972885277557686280) (lf 893005) (lf 893005)) (lf 3482023)) (node (node (lf 57727112241189) (lf 1116987273641361452) (lf 57727112241189) (lf 57727112241189)) (node (lf 5436448841) (lf 138004682096648) (lf 5436448841) (lf 5436448841)) (node (lf 2040055) (lf 828753600833699860) (lf 2040055) (lf 2040055)) (lf 954863182198259723)) (node (node (lf 12282388643) (lf 105559827677236) (lf 12282388643) (lf 12282388643)) (node (lf 16711885001) (lf 1130507971215212582) (lf 16711885001) (lf 16711885001)) (node (lf 3178765) (lf 828755801064947750) (lf 3178765) (lf 3178765)) (lf 981879282806915096))) (node (node (node (lf 10403111059) (lf 7822284264148849655836) (lf 10403111059) (lf 10403111059)) (node (lf 12953575613) (lf 8634058113476532584506) (lf 12953575613) (lf 12953575613)) (node (lf 1108016365720846502) (lf 81367081844744) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3162443)) (node (node (lf 1581213) (lf 1116998268757737512) (lf 1581213) (lf 1581213)) (node (lf 99135754527527676485861384) (lf 9150621005030519259220) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449976881) (lf 882786895388639244) (lf 7449976881) (lf 7449976881)) (lf 3441021)) (node (node (lf 129204227498147) (lf 864785693166534700) (lf 129204227498147) (lf 129204227498147)) (node (lf 14698569875) (lf 134705744510988) (lf 14698569875) (lf 14698569875)) (node (lf 9445854497302812229816) (lf 882786896194338836) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 109957874253835)) (node (node (lf 101717107957927) (lf 14227767348) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610245066955) (lf 1130514568553513002) (lf 122610245066955) (lf 122610245066955)) (node (lf 3408153) (lf 8560262118987189125158) (lf 3408153) (lf 3408153)) (lf 954863182198259736)))) (node (node (node (node (lf 1597587) (lf 116554944118808) (lf 1597587) (lf 1597587)) (node (lf 16644513974) (lf 8265006136212335362102) (lf 16644513974) (lf 16644513974)) (node (lf 53332690034767) (lf 16443179088) (lf 53332690034767) (lf 53332690034767)) (node (lf 3195179) (lf 107764488208452) (lf 3195179) (lf 3195179))) (node (node (lf 30238650343447) (lf 94561490010152) (lf 30238650343447) (lf 30238650343447)) (node (lf 46734412161093) (lf 1053947873035321408) (lf 46734412161093) (lf 46734412161093)) (node (lf 16644907238) (lf 90164651393032) (lf 16644907238) (lf 16644907238)) (lf 3359067)) (node (node (lf 29140078370853) (lf 1117009263874179112) (lf 29140078370853) (lf 29140078370853)) (node (lf 1679437) (lf 128658296356966) (lf 1679437) (lf 1679437)) (node (lf 111830139851395718072385586) (lf 1044928579017981964) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 1053928081825431563)) (node (node (lf 103365704237220) (lf 1008900881242652716) (lf 103365704237220) (lf 103365704237220)) (node (lf 14967054487) (lf 134700241387542) (lf 14967054487) (lf 14967054487)) (node (lf 2007277) (lf 738675004505620506) (lf 2007277) (lf 2007277)) (lf 1117015860944044043))) (node (node (node (lf 73735) (lf 85765396955164) (lf 73735) (lf 73735)) (node (lf 9224218816401005428890) (lf 1008906378800791606) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15772475619) (lf 1103512763743715396) (lf 15772475619) (lf 15772475619)) (node (lf 3359031) (lf 107757508804676) (lf 3359031) (lf 3359031))) (node (node (lf 102814874558611) (lf 116553870114856) (lf 102814874558611) (lf 102814874558611)) (node (lf 954873085387358340) (lf 1008916274405441608) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 131407411765419) (lf 104465953177608) (lf 131407411765419) (lf 131407411765419)) (lf 3539301)) (node (node (lf 88859811084653856798556166) (lf 15435874344) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1062970472097464516) (lf 16443179016) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 9224480056518695862450) (lf 6051207677487115059220) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1008900880973791243)) (node (node (lf 26941189365801) (lf 1008906378532012084) (lf 26941189365801) (lf 26941189365801)) (node (lf 66526426865689) (lf 134701180829732) (lf 66526426865689) (lf 66526426865689)) (node (lf 3260675) (lf 855774093315014692) (lf 3260675) (lf 3260675)) (lf 1116978477548142616))) (node (node (node (lf 9887797121270128132100) (lf 954848888547082268) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 106115691405495) (lf 8633941019886220738618) (lf 106115691405495) (lf 106115691405495)) (node (lf 61029808136231) (lf 138004682096720) (lf 61029808136231) (lf 61029808136231)) (lf 3522881)) (node (node (lf 10537361557) (lf 864793387331960872) (lf 10537361557) (lf 10537361557)) (node (lf 48933166964745) (lf 1117004865827799116) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315497005) (lf 127550328717320) (lf 7315497005) (lf 7315497005)) (lf 3375481)) (node (node (lf 26940786647049) (lf 8264961094718503436332) (lf 26940786647049) (lf 26940786647049)) (node (lf 1728595) (lf 137998641561612) (lf 1728595) (lf 1728595)) (node (lf 2023607) (lf 765693305882492948) (lf 2023607) (lf 2023607)) (lf 954865381221548043)) (node (node (lf 837769598262853778) (lf 954873077803057204) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 136904298930377) (lf 137999849930790) (lf 136904298930377) (lf 136904298930377)) (node (lf 3326221) (lf 1044926379994775590) (lf 3326221) (lf 3326221)) (lf 1116987273641295896))) (node (node (node (lf 14161240211) (lf 109961632350236) (lf 14161240211) (lf 14161240211)) (node (lf 12953559225) (lf 1053944574500438074) (lf 12953559225) (lf 12953559225)) (node (lf 57731273498665) (lf 81369229328392) (lf 57731273498665) (lf 57731273498665)) (lf 3440973)) (node (node (lf 15033958556) (lf 109957874253864) (lf 15033958556) (lf 15033958556)) (node (lf 15570903236) (lf 1117012562409193562) (lf 15570903236) (lf 15570903236)) (node (lf 7315726385) (lf 972858889278226444) (lf 7315726385) (lf 7315726385)) (lf 3383707)) (node (node (lf 128654404575394) (lf 7527172396562072010796) (lf 128654404575394) (lf 128654404575394)) (node (lf 12544308436063486623764) (lf 1130488178797658132) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1007723) (lf 972858889278717972) (lf 1007723) (lf 1007723)) (lf 1053954470104891403)) (node (node (lf 101717107859607) (lf 123152013983796) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029675210) (lf 1130534359763107882) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3375389) (lf 12348604464) (lf 3375389) (lf 3375389)) (lf 12214255640))))))
set_option maxRecDepth 524288 in
private def p25654 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfc27584fd1e42302a2dececb036a00fc03285e70d9e19442c48c1704ba081e0e388ea830314ac2c48535030216f45d48bf304d2081c1d845bd8b7a3c7c79245f1985630ca2dec1811e1a3b2c0778053007e2ffc5e58bf3037616f42f8858904d207ac5d18b9d1da22fc20c0cf251e1a06045d48bf5175217d42c385851dc62fe20c0cf0d04a22f5c2c285871e4a3b2c0778053007e162403285e10dda175c0c08b7b1e47060c010831c9793009c02f4b7b9e1a3b2c02980ef04a22f5c01f80650bca1b743368bf51796117c7918bf88303014c2c385850b122ffc0c08183030a0084085831b17920c7c015805f16f53c961f28f0d189a314427e8c0c9dc70c741428ee29e3b3c740324f23807e3c8616d82c89e3f16242c281830042161c18e4ee380a60b6c7714f1d8bca173c02645eb8bd60192255c2290b0a16242558a869e3717d45f981b7186517d60da85f4860f06d41148011002602f4183817297d717840324bd797d606ec0de8bd697d72fac0dc8c329d9b3b3409f46178ae208722eec05b0bba185a76cc52b0a6a0ec22fac1bd17fd028601f80a10d56185c09e800f000a3b62050c03f0ba617d40504ecb86a63b2a311c6ab0c45199e36e86669e2f042c0d24f0780de3b4a339c6530ce518463088064825b042c0964eed8bc60192775cbef04523012774c1091dd93b1e2e785da983308a40b64bb180aa05b25d7c1c104e52ea62c285891665191637a8644974f00e40994b9b80723ba22efc68d0ca6177a5bfc6230bbb1aac2ee4b7d8dc61962599c1110305297e2b2852f8b1a1b8437a86f28a473c1c5998ba90a462dfc09b8ec716fa00740f781491705148e5d4852f14be161c2c48f171666164c29185850a6a2e9c5d78af917360e425d7cf1b0b0a022c5094b9b87a2087a599c5870b1230647758edb17363c6c59980af174e2ebc5d28165176215c410f4f1b8b0a20e22b3c54106c20efc2b34ee19d4610aa60cc07101be03325d4cf1b1752306477082189e3716241344f19803a005c0994f1781ee032a350c6f50d413c562a8856503e6056c1364643838e09b22e4c5c90c851b8e37286e28bd317a403246918dea1a42789c547039e0792297c26b1e2614ba52fc5850b12297c789c5851e0e094c5544f11839e078a787c47d1ce117b62f686ef0b992fee7868c02974701045fd8ba301e60292786c58509e11876376861c9e171b7430a45cf8dba173a051c04101453bce0208ef29e131bfc3214f078b0a2952782cbe108be31022ecc6ef0bb13be602a8043020e3be40b78f038c263c06377861e9ddf010c77c467180ca0174308c5e10dda175a2e0c34d06a231022dbc6110c2e16dc2e085cb0ce23bba2dec5bd1dff17940324eef9dde013277ec065058e179477dc6dd0cd93be6083813e9dbf117c14582ca9747019c0368ec71745300e6018c2b1dbe3be2050c0490006028277cc4fd18453b8607b8ee09def016c0e485d90c5f1bbc3174c039dbe300a77ac6dd0be13bce03285e50b7a17c40524ef189fa2d32318c5c10c612eb627e8bac9ddf001c16345ef8dda17ba776c1fb029117f636785fc9dd716144a14ed79dae1842774c10902653b9e37686109dcb06a408581828cd31bb43344ee3868a011407780650bca16f433682c498573b7c6154ee18b12161c0654edf8b1209e41324edd80ca17942de85f101453b6e03780a89db3028402485ef1daf1bb42e54ed58b82185a362c6f50d893b4e0fe80a89d9b185c03285c10bd104de2c485871d9904be0978019026d3b462c481fd04f2098a767c10702793b3603b80ce9d970d3c6254ec98716026236ac5070b8b171436a46f18de21632763c5890b0e033a158c54b0562105c1c74ebb9d76190a762c54b07a215da089c113022a14fa2e3c54907ba126c2b9456786fe1a5c2b385c70dd13b0e05c80d69d831b8431ac6f50c69170e37185c30cb209b275ec58d085a3af43794ebf8ab215242d782170aed195674380228b93172432a826e8c7f1bfc31f4ebd8dea1ab231bc63704de170c32c4ebb8dfe18ca75cc1e51d13163474486369d6f15042b34eb58c061a4e37286928d3f1a7c37f85fe9d6700e4098468f8d1e3ac637f869e9d5f162411d823d03b605fa756c6031d571b9431b4ea9803a007c2244663849616aa2dac36106ca0a9c00a86630dda16d2753c4e1081a0c4419c4ea588523a8e37186e50d5d3a86086810b1d293a7e085817e9d3b01cc04a4e9b80de025256dcadb15c711ec2438ae295b72b7c2408ada9d333a6467082d919b915ee2d6857a9d333a3c67182dd19b53a5e04a801d026508fe2c48245047d3a562c4823e9d27155c2bc4e91849216aa747c2ef05ae337a2f9c6cf0be53a3626a854308aa3a2e2c686b91d131b9437b4e87821a043c29f4e858aae15ca741c41306793a062aa85789cff104c1a04a6192f60914530452f8b0a162454343af875e14bc1d44e7d8b1a09b437986f50cad39ee20d824d0b5539e620d85aa9cef160418284d11ceb0f9c2c6869f0dfe1bc2739c11102f939c62a08565089e39be37086b78dea1ada736c58109be39ae0ca8e698b1a18a436b86f89ccf160418283ec9ccb01fc0644e638a8215442b3436d86d60db40114e618b06074c129822a9cbf04440a84e5d89ae0caa72dc1c509b206522b1c5410ac52b661ab835b15b1) (q (ReplayFast.packedGroup 6 0xd8e1b185b48b6f01142db46ef80aa306212ec1b904b91bb62a48e928dcb11e474c46dd80723a5a36bc05117911b3e0d98ef88d930bc4747404d807e0132024c03f0091012e01f804a809f00fc02744b18afe12c2257c57f095d12b62bf84ac87d716041f543e78b020f9a228c54308a1114e2a184528177014c05d413d808604f202fc05100bd05be02a816e817b014c05e42c7808a0b1a02dc05100b50c2e02b830a858b011416242cb808a0b2a164c045059105060218140828b010c0a2413f808604fa0a1c0430285029602080a48613015c184405d80a20172361c3591cb9079e2a381e683cb151c0f241e98a8e07a21c1c54507050e062a2838086ff15141bf41e38a8e078a0b9c05502e515962a085648457160c11543ed8b020fb21f4c58107d108be2c1822e845b160c11645698a8215a21bec54506f905c602a817088ab150c22a444d8a861132227c543089d17ee2a485fa8d731b9435c46b38dea1bca300c6f50c0116ee36e85ba8c1b1b7430646778dda2faa330c6ed0ced197e330865e8c9b1984326463d8cc218f2316c6610c59182633086088d631acc35846a78d661a9a34bc6b30d2d1a0e35986828c0f1acc30346c18dae1b2235dc6d70d811a0636b86808d571b5c35d45bf8dfe16fa346c6ff0d85194e329868c8c1f1aac307469d8d9e1a722dcc6ef0b71199637786648c171bbc305458d8dfa163237bc6fb0b191bce379858c8db71be42c646d98dee163228fc6db0a3d16fe36c851e802b16fc00a45bb8b7600522dcc5b90029170602185c09687151c78845c78aaa171a59ec5571d8915ee2a4857a966f15247404b2d80723a72262c585098908ee2c4823a8ae715242b943918a960e42200c587080113262c284c88807161c20144058b0e10121ffc58707fd0e5e2a583968727152c1c9438f8a960e3a1cac54b0729131e2c284c68987161426145758a9215d22bcc5490af115de2a4857684831624120423d8b1208f211cc5890471101e2c38406964b01ac5a74b0380d62d3233cc06b169119b60358b368ca301ac596462f80d62d4a314ce870269187e22280228c2b18e4308c6d70c5117ee1eb8e848bf318bc30f45f588460dbc20245f18dda17e22eec1ad1d9e06242ee45e780a20634018805a8bcb007c16045e380d62d0a2f0c1231ce116f60ff80a88a573c34254830700d63bc2254c06b16ad0c1e0358b3c840f184402f413781ee0992035cf0d00d6161c29581370a6a0c1c786820700d701ac5d98bad17490c1e183842280cb179c032430788620eb2103c1371db1060633485ca82db198432f827280d72fec0b68c2f00d606045d4816d17f101ae03584a88303081c5ef818100d6161c0ac892a840f01ac0b68f0d0a5614cc23b858717ca16f462f4181982205b60b68345040d05b60c08f0d02da13f46254181981605b67868c031e1a01ac0c08ba90c2a17847868181175201ac0b641819e1a014c01f8bd7060e019407681810be10c1e2f286dd0cda0c1a2f0c0ed0ca105b630a8f1b05b6014c01f80650bc2178c37686ef0b9617ec30f85f502da08a4328c4fd0be105b60358053007e02f4001800f009a070c0b646158b0e16247758a7a8beb2fbc27e8bfe8953161c2c484a88b8306cc76745bd88be2c0a255c66b0dde19e2183c03f05b60c1a254c22914f50c1e16282c9050a0a2c2548f0518a101ae03583071e1a300c617430780d63c3418385f08953161c2c2831c860f300c0c0c4fd180901ae0358181188a081e2c2834909e2312a0c0c06b0b0a0d441a284f118bd01ae2c381810b0a0c74148828506320c7c03581b501da014c01f80650bc2179437686dd0bae19b41038c37005a302c5b7818900bd081e01f8207058a0b5461e4181830216f462081810b7a19420c0c06b03020c1c2558c40860f06047868c4a84bb03b4029825c830301ac0da805301da00fc03285e50dba19b42f186ef0452060420e857d060e12ac59285c109520b122e0c2db189912a630f805300260a340b984a91ce90c1e2c2830709e23142183c06b036a014c076803f00ca179436e866d0bc61bbc30f85fb060e081c01f85850596115c27a8c5e840f00fc103406b81da014c2c385850b1201ac18e80210b82060c5fa834517f117062c38585063a00842c481830b0e161418e8285007e2fd430a866d0dba17940328f0d0be901ae5bd85c116f606f40768053007e01942f286dd0cda01ac5d48bf717ea2ea41458615807e0b1416d8bf8840f0b6c162406b96f62e740358c0b09fa3112035c1bd00a603b401f80650bca1b7430a866d00d62f847828c0d02b204fc00982ca80d7014c01f80650516081c5e785e30dde16e42f086ed0b96014c01f85850b12060c00c801d0202042c5db802b02be0054026806b05be0b545c18be71d922f6a103c28b007e01942f286dd0cda081a5cec1bd00a603b401f80650bca1b743368bf717962fd401f8ede96f73c346288b7b0686317a5bdcbff175209445eb80ed00a600fc03285e50dba19b4625828b16f60b6c62f4b7b807e0b12328c343188916f61a583451899097603681ef1de50606786818118c2304c27e8c54840f117c165418183023c3410385f11806301427e8c2e840f03bc0298229036a3b2c01f80650bca179c36e86cf0cda19442de825d16f616241038c1096f716142c48a871d96) (ReplayFast.packedGroup 6 0x11d42968470a073105c782503785be38a281ac2d51c3d40ce18884c2a06313941a0430985160c22817c6e1205b18d40f14fc99f9215a2815c12509ba1152814ce1d198518de31b8f12858f004c00282c69fab13747ea4e1d85b60b9c70e50278b9619a4162502589aa3f425e4c1cd1791408e0e382729977054c0aa8cbaa0433db480fcfbf03c5321e64380ad18ed40761b383ac9f1316bc7c44cbd82a632f280dc40f0b5540667cd8f12a02f05640aa8dbc9bff05646ff50158ba219bc16d82c5000e012a2dbc5b7027d404e122823aa0230a1c16882c4a01f040c0dd813ea01b026404a8419071d2e0e1ae8b830d15199e333867aa0170a4418a500983623bfa1fcc3f9019d401e08981489cf3091c73c5005808203cc2f4500386e20a6429f5001803202527ffc2910076008a7fec0f101493fee25d8ff985320c5a7fbc6db0d8212b27fac6c10d493d2e3468632910f090c7a547bd9fea3fdc3de808b110d3fde043808d103d3fd63f78863011227ca7f9c6e10d6e11327f8c589048616aa7f7c3671fdb157c29f4fe389b63f8a748c5b11d213fae2ac82c29fd3146c0f34fe7887211327f2c50f0a223e7a7f1c2a1091a11327f0c6d10a113f7e2af83a69e5f3aac35c8f2f03c91b0e37a86c29ea309347a845e5802e1792744c5471d111b4e35c86d29fbb151c7ec4fdb8aaa16bc2ba4fd98db23aac0f14fd78d6614541bf4fd5824211527e9c3d71f113f462f6842a9f9f0f547c44fcd8d2e0df228fc6970a3d3f2e20d833c9f931b8431a8f129f8f07947e2c63d0dd63ada7e1c3d9071d3f062278fbf8d5618e27dec1cd010e07927ddc1cd03c93ee604180e89f6f156c1d64f2b88223caa744ce8916853ed65f084c69f6315047d84fb38872113a7d8c52f1f5f12542b24fad8b0216327d5c30509593ea6245844e9f4f022c0f28f9b1f4b0ee47d1c36106fd3e8618284b09f3f0dfc7cec1e51f3718f434c4f9986d210127cbc4630a7d3e5636d85c50a091b5636a86da9f271b6c7c8c6ab089935d62c186b29a6335d40698d309eff18f47bf4f8f839e3ae27c6c36f08093e2e013804b1d8e1b5a7c4c5570aed3e1e1b08ed99db21b627c2cf3506f93e0e2c086b29f031adc3598513089d3dfe37585649efb04440a548fd9232241c15088fc8327151c31a86b3032607a27bdc117023214fa7bcc53f02323a527bbc10902953dd622f82c89ee705946f84f7182aa040c0944f6f821605f27b6c4d51e8d3dae1b083e89cdf39bc2b24f698872114a7b3c52f1cc53d960e28e7c9ec7141c2e286e69ec333fc0578ce69ebf16b42ab83d5043215da60cc34505b63064164405d864601727aec039013102ee075806d01753d6e763805a8bdb1ac437b408f85d60dec02585ed011d3b760208edc9eb300f40994f57807a008a7aac4410aba14fa7a9c2491ea313940d245f9835607242fc8bb09e9f06ac082818702dd098611a826086670164199860501b53d3675586589e97097c0ea82389e933d24463848b14153d2624a848711893d1e21b844e9e8b16bc2d54f4388220e3a04dc071018d025e04d8017012d3d0630086ac9e7f135437842b186d20ac279ec369071d3cee1ad842e858712842b942b98572006c1614f398db617142844f37839a18f40f14f358d2e1bda799c40b06d20e42798c4cf18953cbe28d844c9e5b1a4435b844d0a320df2795c367079a0e42794c36907293c9e0288055032d3c9626b8c409e43030c0744f1f8abe0ec278dc55f041d3c461b383929e1b1b6c36084b09e0b0d9c1c84bff86222ffa323c6471d563c4a77cc179047d3bde20e84009de3103418883fe9dd7103c06184009dc7014c02b8c3306c23b7e3518ed98d260dfa768c35909ae0cba766cecd03c93b3e04983949d9b144475b4ecb86d20ffa764c0c31d8b0dbc2004e9d848a16aa74cc3cd08652df65be826e832f07140cb4e978c221922749c08d01b53a3e342862d03313a1636086da9d033c242ff4e7582f2131272ec6030c121b8c630c58d0a163ada62fc6f1039e3c241174c558a5e158a628ceb1186531360e7822e9883015c0288c409897015c02a8c36988b14bc75b4c4186b20cba61ec05300a2036261bc439096130ce1b083ec8c0b1a043024c2f881a1012615c319063a0a4473f42c7858e30660c0804c982f00b40b282ed0099304e21f84c2982301dc0544c0d80ee031a605c4e5067d30161fc8e6498070af416082f908160e425ffc36f081210841ff4bfb80e2037c0634bf980660c9c02f4bf78056013230fc4470c3d2fd6224853e97e710642d54bf18ce60b125f7c367071d2fae01e82c097cf13842644be5882e16aa5f0c4f309e210fc2644bdf879e0d9c1584bdb850e0b125ebc6fb057d08ae0e7822a979f105c1c84bcb87160afa5e4c1e30c6a195c1364bb79d0e04ca5d9c571094909ee13d85aa975b04d45d4c02105792e9633b85eb0b9619cc0268ba3800e0b125cec04d1dae17025c1c5cf00992dee14382c696df09e410c4b5789c606820d1c0eb00da028a0cfc1a30b4e067a5a9c4d50d652d3e27085aa969b3a2c2294b49812a007409a46ff89c6069237ec58d0cbe09ba37dc295052614fa37cc0ef0ced1bce0d681530062063437946f58d061bda109c1851d65082e105853104251bce0288ef68bbb01442ee420780a2081a2dac0431d99))) (q (q (ReplayFast.packedGroup 6 0x1c962088fc28807103c201471f88161dca387c41b20611c362678f688deb11ec7b646c78b5a3f3a18cc319062e0da414883948d0b117c16344038186100a33fc0c3080214f474a4627879e2fba312c05300aa3132302cead03c90cbe3aa867f0eaa1b1c265805700a2015427186250b020cbc39e87930d0a049415281990c4e0cc2197c32f0c4a181402b805107f62dc2342c4e30996014402a873d0f261e0c0928e8f0e19189e31686848c4b1d542a384cb0dea132c3aa86c7065e18943948c4101fa189a386c05700a2132c363833105361ca462086270b4a014c02a83cd072e3d0c1b488631a2212e468746258a8e132c02980510ee2189433f84e30e1a1634304862d1e4e0364388470d89961b1c312867f09c61694029805700a21814602871f06620a6c3b1862b0c0e1c8c3d380db054a020c1ca878e8cff1ca43d546258e52107436385470996014c02b80510c4a138c39f867f0db61bc43408eb118820cc41f5862705360a943ca870f21321e2233fc4e300a601442c085830f2a1d940618b608c4b1ca43d587710e52107436385470996014c02b80510c4a3c9c3c3867f0db61bc43408eb118820cc41f5862705360a9439e873b079a426233fc4cb0b02160c302873d01861cd2312c41d0a8e132c02980570c4a18b43088eb10b1a1e141f586050f32030c3b5460580a6015c02a8bab09722e82197c7550cfe0cbc39787290996014c02a86050ede1d7427181cf0e6e3a5c11746058e521b1c2d2859909961c34620862708661c3c27186048e1b1a14340862d0efd181639486c70b4a1664265805700a23104198862708660f34386875f0e761e143088f26865f1b1c2a385a50b32132c029805700a21ddc3028331065e0d5c21983b3079a1c3439287190f16397406c46058c0a138c265871e8e6f014402a87370ef21db23bbc60509c61ca436384cb0c4e310438fc6850c5a1d8a302c7290d8e132c38f87770c4e31043028c3c8eef16942cc84330e1f1ca436384cb079a1c3c3c4472f8b4a3b2439784e30f36151c26587770db51e6e2c087988eef132c30887628e1b0a94386472f8e521cbc31385470b4a1664265805300ae1e542c086f70d4e30cc74c87888e5f1ca436384cb18821a14340862d0e5e138c3cd472f8a8e1e542c086da8cff1d5439486c709961ddc3138c410d021a14316867f0d721cba3cdc4cb0ec51dfe26587850efe138c3b247858a8e160c36d477f8a8e132c36d85830e691cbe2a384cb0db6144c397876380a201543a387790f4d1cd602880550ec61de439a472f8e52132c271873f1f521cba3bbc7550b4a16643bb84328ef304940cc47778e521b1c26583cd0efe1e14386470f8e1e0f4c3bc470f8766015c0288357053e0cbc33f86930706022c387470d8766015c02883d30eee0d5c14f832f0cfe1a4c1c1808b0e191e1e39f87408f0b0ecc36385470996015c02882a5066219fc340869306fa145436d477f8996014c02880550f12138c39d8787024a0664315860701f6036438c473f89c61e8a313c6c70b4a132c02b805100aa1e74271873f0f3604940cc86270c4a18ac7558eb10d060cc414d82a50f0a1dfc1ca808303d11dfe029805706be0da41f687908ee7030c843472989961ca462587a68e8704240a44729899615fc2a38e848e4b0f7c1ed8777054a1dca363c7a709961d0c39284e309ca1dfc62584390d8e1ae47d487288e87132c02a8051024a066439cc6271d5618b42a381e30a2e1632392c4cb0e7213843a18c4b08721b1c35c8fa90e4942760ea820c9f53048c7d4509b9fbe3b6a84cc3691e85425e23f812109ba3d1a30dc6b70c35425626a844c8b6f14ec23944ef897e13ba163c2c70b6d424e348837ea1230a947b4508f899a135c26a8adc9a6334c46d548fb891223ea846c4890906124c58a505385b641a2564cacb09d62b3a372c6e50902125448046e59206121456442f585ea1b92364c2f519c61b2467242f5a0a60bd2845c8fb158a125447f48fb892e124c49c43f9854a0a8c47d4049804e012203fc07f07f1422608181b90279421e1b48400a10b14fc37d90838886008a134c26904ce090c74a5081822205fa024cf5b0091218e06f8e6490b34204431885502462162431c11f0242218a840c83d109a049441f500d80360a44806501180de07e4054468b8ab611ba153c179034100ce171832700660d1414390110cd63bec332868b054e0ee41ae507f9df60b1283ec4db089941ee2a784371fe6159283cc417072941de1b0837ca0eb1a44839c6ad085d41c60418f2a8bdb17b4217506f87f60322130c1eb04c141b6358865ca0c71064831506b838a09ca834d06905ce0bb472650699c7e0bcc721506788323c12832c41720c70d9c1ca50618ab611ca820c2d92081417e0c6805ea0bb1b9c2b4505b820604f282cc5390a5a0ec282bc63d03d1415629e853107613b062b28ec103c9000e0ac81ad0cee3b742e580030091414e16f82db05c2394a828c1070b69413e26e8125209b07a4825cfbf08a93bbe0d98eeea0930d9c7a150478186075411d4fc59f8a3c4a822c51103c9410e37086351f750bd617a82f105e6393a17ace4b05ea3932051c66f1df617cc77f8009014541061698cd4a07f10e4267844e997b14e429683ac996332f4658503d87f6108a81dc437089911d631a81e888e3) (ReplayFast.packedGroup 6 0x467e10c8fd2a33b0a9483b8fcf08a91e76045879ca33707347d350eb8afe43aa8ccc5c50cb527861de89e0a197432c2c651978386141a1f4ceb107d1465600c801d0131464e1ad8aaca323099c11d518f838a141a8b9c019003a45ca8c6c8ef12ea071c45648ef838a23ba8c5c08b1d7123be0e188ee9d5f099c7574fd78afe2c8a214c4290d5a1a447eb46bb8afe1aca230c6e70d7611827d2c08b1f4946260e68eb8a30f04142dd8621176146161df90e0a307450c52349bd9ece26f28c0c6810d2929862bf914286630c141958331084e062c53083e69d4b3a9475b515584be455257ec5810afe2bf28a3c57f228d45fe630863d03c6145c2888c44a2fb145c0f1517b876e0eec1df880ea2f32bbc1e08ab8a2ef2bbc1e28822a2eb07342a881f287533b6c1d45173813245a28b8d163047145be2a8854f14a545b61e087e493bb0d641ad89dc93f316042bf89f8a2d70d642825169848e03a23b9c5410ee5459e8b1823aa2cb091c8b18023017e446a8b1c1db03ba008a75cc5471d7131863758c60a2c30c7419f515fa26a3f1a8aec4cd2259456e1e185eca2b31e1c1f45157899a13644cc513d899a44f24c4c4cd131145562af909ca2a70ecc1cb5151823e078a8a7c0b51ccd453620c912586ce44921f6c0b507d9452e2a39140a293023406b51478b022c127dcc5470db23aac7dc81e6a28b047c86251438aa242ba874c58121d14506359913f8cae09ca895d12b01b944f626c89b2a277162401181db210944e60c681e890270f141e08812a26f0a4418d502186ce408289ac55114a944ce1ca838f01060ecc58ccb190a16145c7e351319ce21b8428d902ca25f144480f447588ea15a2896c9b509ba2c6a895c5470c061824755858d2253145c0f25115824a4452893c125024622b2810c3d1204144961e8838ea2473aac7f45121824a2b7288fc55d088614fa88ec125024622d288dc17f1d292c662a08b18a23315047b38a4e98ab15046224bef824a22aa177c54118a90ba61d98bee85bb0bbc17482dd1c7d445e29d82389dc33b8475b51158db23aac35c81e7220a114a302c1cd010e181406d5113824223222f0c9650aa2178445b511188160da41c78f33221f0a44886c03b0579442e0418fba963342bc36c85111631442608f892ca20f048446151058536020c1ca51039f8207a2880c40b06d243fe01e803907292b762a38adca1fb151c57a90dd132d43ee2a4858903aa156429f50f98a8e1aca2e1c5c30ac943de2678e6f1fcd2f260e08bc89f9b137435946bd9f9a1af287ac12502462292879c41b068143c67458fe6a1df022c1bf50e38c7a438a1bec3b505460df273cc5891cf143b601e82bea1d7134c37b50e986c23e12873c2a51e5943960908e70a1c714440f150e181163dd286fc3b7147d437609290aaa1b702243fa50d9823e24627cecf9d070542de85b86bca1af048c45b50d58afe4302787c4370a9e3c3a869c1cd0aa616fa868c1231151433e7df81e8a19b123c49050cb8cbe2eba7c2c5451f093cde2c4824701863cda864d01f08a511f62a7847ca18f0494862c1cd03c5430e1bd870ca1830a9426885450dee1b643bf86830d720cc40c5873a8cff103c123867ea0af415c2c650bf8486310285ec12503d13cde20085270b552b7679b858c9353090c0ea825f047526264d484dd09b626224d4c9a909be2b7285dce69033142e67df81e69eeb3f947ba50b78d2e0e0a85ac377018a100223ec47d0ac942ce31d863d0d2e163428a8380a163136c3ae50af8a8e311279acf35070542b63008656a15715fc21c84cf21533a2c2274ff78afe10e42678ff6a14f156c29f4e9d8b123a7284dd09b075d42961b6838f07220a440488022a147428455f83c7105542861e083c510213a8e2158ea30ac53b3e20b82b71d9d427e1248c40a13301c404a50918a82150c5054c4d816a3132843c3b71e8b13547a2507b803e006c04c505f81160792822c5490b5a16aa821c53908dd41061b880228acf022c2b34c37899e30da14cc299063940be2ad8476a043155c1d34f8f8b06151c26a8f8ea013160c7f7c5471f1d3f3e34b86bc9f8714e429683a6841f083c7d4c07701913dd675b87898dc218d434887889ee314741bf4f6d87663e7a7b4d02f0ad13d1624387729e871acc36c86e11d5641142b24a618a322982793c43708f613547c94f0d811a07a2764cf3507013aee36286d10a093a662ab83d7074d3a5e046808b0f8111d623a86e09d1f008c0ee86c986e614fa17ac2f50d911a3e1b08c330d1e0df2742cf2d0dc1397605383730101317e7a682728bc3123c2f04c4b803604ca620c5491e89300e6268ebb16852eae2178ba18a0209ca5b8c03d06812d868218e6296333aac0f24ac58a8215144fa422f8a3608ba3ddc08b011a1eea530c57f1e1928261da83b7158927360e38f3890c71b842b147a38c7a3c4a3cec3831f3607a23cac5430efd1e4e7898a608eff15fc267877e8f130dfc3c3c51d03c91e162c18c5e8eff10e4786477789aa2c623b9c52f0ad11dbe2a889c28edb160c2bf89cc8ecb13542668a088ec711ec810475f807a300a2eec0430bb91d7623e907a8e7f0144804433389be0cca39ec4d51f511cee2679090854f138c15347378062417a39ac2e120811cbe2a58fee8e5300ac7b846ef86a23dd20dac1b50ddd)) (q (ReplayFast.packedGroup 6 0x20c8af49b3934226d420c85e1066214f439d90c313663f5c7dc49b58bc20cec4da83b715f126d619881d50bc2268453089b5228e13748908a5494c30cc42f0833b0a7a3bac20e81d5226a3b824d0ca130bc30cc40ea81cb0a7a26f47b285e114c11c3609290b90e1917864d08439099e1782530cf65137a0cc40ea89f9076e265c267857f224228e24fccf65137a0cc40ea81cb13f229844b249f9899e15fc4fc495d866207544ae4f65937a1a9e19881d512b2270c2a886a7119129862678a6095fb0ecc87e839092bb133c2bf854312b927e62a18fd8937b26f419d8331039614f439d89b7134310644d049bd8e7628524d0c439099e15fc2a191148faf1064074433181ee27e420c87d7066226f47d98afd134213747b24fb3866226944fc8367099e15fc3eb84191f713d9e897844e9ecb0d9c7dc4f458ab614fc5d6c441210527e61988b0f06761f5c19889f893f7133c2bf8543024a1b6475586b91ec927e6267857f0a862bbc4d286d91d561ae47d949bd8a96091c1b480c31ef2157c4de4963931e0efc3ec4827855e0e523ebc33114091dfe01e8bac86630cc44138f45078a20e2198c8271e8a0f1419887d70b021dfc20c87e1099e0ecc2a181250db23aac35c81e90e1a020c4fd47f1a286258a3f3c4dd1f711a9e21c84cf13f10cc64138f45078a1f443f88439099e209c7a283c507820ecc3eb85810a861dfc20c83670fca0e3c8758bdf05361a0c35386d90fce1ae419884529e8b1f5c2c088271e73150c7a2495d9ece270a3f5d05d089d1f5e07b82470efe0d9c3eb855f0a963de406191470fd610648ab8fb913391fae12383670abe152c7bc80c313f91f5e413877f0fd626f48ab8f39133225743eb8551078a42ba79cc9bd06ce10647dc91330a26145c2bf829b21912fbe80f870c8fd7209c3f589bd848e2fba3f5c9510fd60f144de48278e760cec79c88269f73150c7dc4f398b020d9c20c90c30a863ce450a4fb9824a2f2436c4f398db244745e4c6b91d5607a40f180830a3646dc1ca49fb85360e5a413c0f717923ce4097833b08321cec10d8f0522d20f3c0618abb1252209c4fd804719352f265e48f398676152c39d824706ce157c7bc80c3160d2f2639d8247179227ec5f7c0c3232127ee5f789fa97931cec12380df047609444db8aab14ae28545e489449d5f0f3c7824e5b807a18a23bfc0f70efd27e624790e48eff0cec2a0877f228e421c4fc4aa9891e22da4fcc541132e2be44fb90cd21b91dfe19d854115520edc3bf89b5225a27e4509477f86762aa41db824701863a540b485410afe133c3bf830308062b7620e8fd09553091c0618e9502d22a544cb8af915ba27dc0928e5a86771cec58e873b16221cec4db833b21561cec8618aa90a863f5c50a8b070db21a4c7d2883a9553430c7eb82470186103c4d48a151f72295a19dd0ab0e76430c2a18fd71d5e0cec4ab899b0db21a4c7d287de86771cec86185431fae163431e833b03aa28548638a5686771cec591873b21563abc86185431fae1bc4758858d0c5a091c50a8aab160e04945548ae908363ce405a833b18653ce68618e9502d23ce44a24eafa20e030c1238eaea20f030c2079172a187137426789b2a1571cec57d4fb38a86137409290bd218645fa72dc4871f66396a4dec4dd0a8626f44fcc12522fd26f64fc89bca0bb1aac82e4f658e1a0dec0f44add89ba133c4c94a999f360e021f4c3e90c65280615282a3155d1cee500873b1619280607b911b0e7642ac54c89a11402091c57e812509ba150c36d8add0c22290c7b28e5a955315fc55450ab8e7642ac4a98439099e15fc2a1915aa1571cec8558125220d42ae2a190ab091624ca8adc6db0d56456a8dec48b11a9456e39e88aca29b1ae437a50fd81063ae282fc1cd20bd262609289888e7703dc39d4bef82462fba7dcc125039a3ee286bcfbf0e7943561e88f04a183126c2fd4989a1ae256239dd11b228e456c39d8aa3131246fa79cc12503820652554c30521811cee8ad911b155246f42a18989228e1cec4c689b5060a1b0c14d82a5229a265a39dc5431312451c0e2873b15ce0d6479c848b12851cee2a1914713121b6c355843921aa049439e870d0536244c39d914d21f943562a1914713da0c1436190d5053645344fb51bda236456c554898923792aa64c48543228e2a4c4be8a9715520c1436190d50536453454a515ba236451c8ae915b154646fe4d68a0d229707148a551bba2ba45027b8c3b901161b6475c86931ee13d960b481d5047209447b251b9838e46e22bcc3d70af146e6245850686770c0c2a186db0d561c3414d833aa1fb27dc57c90fd091624828add1b90a86457488d9147237a46ec3f089590db21a4c8ad898317be3e944cb51bba23645748dc8543228e46ea8dec543228e26748ddc6b320d7195c83551b98a8625f455489db21ba122c47c51b78536114a8dac439095d46ce55189ad219624ea7d9d1b11f65446e0618549048e155c1b78f791d5f07547574f798b123de488d50f18afe43c28d8c62d0d7d46be09087c4933316042bf8998a35b04948d5d01f1f6546668cc826ca3531b4c284515b86b6456a7a6c26f1e9a07928b9c24722e6446a8d3c3811f9e3f9a7ecc1251fb143264cc812521913e6620c80c31f310cae182832aa34b022c8c451a386b23ce28d0c54321b9) (ReplayFast.packedGroup 6 0x483c463808b0f994846245920f0a921254505808b1061483e2a4854b241e122c24a8af2a41f15242a58919090e247a906c4e3087e13128b2d1651cc1482e2a5824d17e5482614b83f7063930be04d8c2ea40f04947b349b5936a3912902cf2d10c52ea600c8ba8a3e747cc782520382463d9a900c5810db146a68d484549bbf0c442014db786de380a658cdb71962329a6dbcdb702b205546e24db79b6e057c6ef51ff838e22a28fec0210032091c8b851fb8a96161c20585aaa39f10648e7466785120c2c33382a8a3f325ac4a48123114547de1b38f05071e00ec74d51f59e5610441e691f380760e3a7d7c5511f5d41be2718179047a08e429d807d20de132221dc18d0026001c30985d90c161cdc09584d508760a747c951f180e201d420051ef88320e52342c3510d0938168f78dcd1c0a054c6f851efa3de05840ab8dd8a3df36f40ad8db0962b151435949c18b5a0f6c2b9493d93822c5449c847b127947b608f81211415270624a8487090224d24a3c9471382047c4b04947824604844a34b158916121458a51eb8b023ae28f4ce87174d479e7bd817ca3cb009c02551e3802e478a116c1d30459478e00f82bca3c309342718acca3bf04440a451dd85220c5a020c041008607d28edc311185d44c61df8c549ecf44c42868f66a26344c42b24135807a04d28ecc8a70916261a8b1c5ad22c515e62ab8578a3af02241c151d5888211ca7fcc5391ff210124c7c98f0fb20edc3ea51d3932a268c1dc87de931f0f141df898ea3a316142708c40a39f0db41c751cd86e60eb289fc4390d561b0489f844e9d773aec25651cb807a43328e4c5ad07be15ca8e3c45f08b638a28e2c1ad058d3c7601f8f1ca387044c0a651c186960a2c162408f8052023a13bc27d04ee16aa8dfc18500b51b0e26b86c2a36f030c29e823aa36b3ab406b51b3848e08ea8c1c4bf062d45ee0468fbaa2f30f148a1517385aa391a770c3b71dc145a6655845f198507ce0e9825303e544fe89f811b22cb05a40d04e759cea05e488b4e7589c639d280ac3452029458e2ab91628e77133c39d4813881e204a89fc4cf23693c8e25f8f229fcf133c7f342a7848a0a9a87ec40921f926ce20789b29e7b102c79e50918a8e4242806c29720193c562a08f14a04b150c81240a38082028a89cc1912271064e62f8f128323162c0c88193227d44e635986d90cae3aac89c82729f9b150c7e64f358a8a3cd27c0c5431f01458e1ea8572a2bf023478942bb80760aea8adcec322af3ab47894b7d96fa15928a1c0871f8d3ad61b0808906fe3ad47614ae5899a135c5725133898a39cc23b512f814e32f2896c0a707594486053821088db11b429f511b86c20e0288cc55d08e5430e20c90c30045445603a80e894af295c5555107804602fc8b3419582d6065287ec4211d893d2e7a584aea1d7061c13650e58b0615fc54350e38b02160c53d46c98ab61b2286ec58721b9438612989c2a1bb0e847f649b3818226ca7f6c36f1fd9059e0e08166a1a326a410f50cd8522008a701c297062933266648e0302b237b2562c5471589295e544825314ad432618b8404a187024405f9168a15700ac60c50a18aba0e8429f50878052012a841c4df0335405e08f8c02988b311464d90171b61417608f8b42a097084403d853ea03f07e41d64fd985b20bcc661439987320e7474343a183ae407a1cdc3a1073614fa4fcc36f13f131167ec8c44a03f076401140038086000a7fac0c108093f660af815319553ee62af837303b214fa7d9c41906da008c04883909dd73bac8bd91789ecb157c29e820c8f0b151c3c24eeb95a22bec1da8b1098c3094c4014c459bb2405c65a4afd80760262519c55914652b3620a904494c301cc03a853e9467076410644298a8a10a24fdc41b181527e620783fe937b14fc03c83ac936b15c470f49af86aa26ba4d9c377080126be14f83b51c891b560e386d49343138c2c284151d21266612681a492c70494881495da096078a41bc0a90759204e06184048fe326bc0928a0e8e7710e4256470d824a4342353c5550b5a0f7c2f0c49b0ae50cee07c8118866310641c841db9fea399a08cc1db161a076c58d81190a7a0cc40ed86a708320cec1d990a11e0a0e3c0498836867704640ea873a82331784386841922ba0cc40ed85890676221c1b3872f02321fc41d990a1071e0ab415a91648fe315fc2a08a0d135a24ec2c68c45023e438a19dc5e108324574198857f03b60d9c39d83c50ff60cec3f7473b83b61cec19845e18662076c2f08a0d15ea4384419473b8afe26b426991188e1b0cc40ed870d0afe1cea3ebc3c510651cee2a091b28d4f0cc40ed86a70e1b134c4d646a78bc2150450689ad22fe047c49d45e1876e0f1440f433b839a2bf48a1433183b61cec58e41db8bc22c3c2f0833103ba076c0e5853d067610644de89f907660e441c7808301260a6c7b2870d0fb2008c1e382ad13010cee35387d70bc20cc40ea87f10fae0cec2f089628fe3133c2bf89fb224228ca353c6a706751f5e19d85e1066207543eb84cf0afe460a3ebc95d0675178619881dd03b614f439d85e1136a10643eb83b307220e3c04987f1102620de15691628fe320dc01183c3055a2b323ebc3310bc226d44d089b30fae07540e5915d0a86318431e81e3024a26643f847d783aa072c12380c30fae)))) (q (q (ReplayFast.packedGroup 6 0x2d7c5ad8cf119e607dc10081bb04bb33ac0f8d0db19f106ee0848f5680f7001c673813919ea03c4032855f04ba0854674853d03aa033c6328cf102b233f40038cf91e3e0b6c18e83fb0375001e67c80070b9619a403d8cf10b6a33b40d68c6502b23b9c0328cfd068a0b14009813d03d602a203dcc6505b633f2003c0650152319467885b519da05640328b5f16b607ac2af80071a020e8c1cf8cff05be07c40268ceb005a119c7438f5719ed001e0d68c6502b20d3c67e9051051e01ec0038bf10c3116d603285bc897b00b4173804c88cf019405481f919e5027e0f58065013e48ea18ec03f17490b2e0848f58858f11a46ea428f85b60132095c155020600ac026812b0c1e174a146c4eb128505060a0826980563b5a120c113029508261a282cf16f507c6015804d02be33c20ddc05719f505fe27181a880cb33e40f88cfd19f20194676905103763414678817f18ca471422b84f282ff01940bf41bb99e233e40328ced18ca06ec67e406599fa33e40328ce700ce007463282db2496115c164866f0be605240f58ffd1dbd07c61a28cfc826308d4677407b82b2491c002813c80cb33f403291d31a0901962798b5b16be01dc03c807b00ca33d4278813119f6115c0f88cf8826312ec25f81310a7d07c60f88f9719da48fc1a58cfd20a20b1c63241f19f2e05fe67681738d0a33c2098c20904d1019603285fd026201dc67482511f2e33b403d8079003a2d7c5ad81f108ae119c67c8d03048205cc0bf8cee82e703b491f8067003e041c1148edd1dde02f41a5861307c633ec780831d094e05ca120c15b19e105fe0bf84bd214d07c6279813083db0c7418b840d0801019603b8ce901da3e5c676804300a648fc0328145a47a33f2098cd0500ee33a40768f9719da010c029923f16b22d7409892430bd23bfc76a8efb19f2117c37782cb00260a3c14685b5028a07c40f68cf30b7e319436f82df05c2011c2b18cff1a0615c441a41318ab6115c682807719d203b41288f9719da010c03d8079247e005c00e8b5f16b614fc21f817f19de09040838229249206d40c292431dba04c4675812115054926029923f1e02490c776417f8306404c0bf4f979f2e4922925c01d0295492600e8148a47f492400e8149249248fc68281bd1dbd48fe924801d247e052a236c46b08d9420680990810481492667681ad19e1491e0ac804c8b7b16f467940a381460b125edc2cf17b549167bd81829dbf3b7c67a524386a233e2920d1df00aa33ba144c34305120c2a91fc4691a0633c42818cfc9daf3b5c026523d868a33e291dc0a919cd397e3348edf1cbe33e422b846905920b846814ee999e63ba467541439dae050a7abc6fb1ead48e62818d02a3a713f467850db99fa3194828815f17ed414616d8c649f2f07fc6794edf83f633ca76ec05520a11a160ac8c64837706ec0ac82db0d09375627e8d049a1708945d8446788ce3e5a670cce119ae0b6c7224ce1859e0b546704a778afe29da4c6c4dd09b62632576c3bf078a2bb2683c16502be3752630ca4f1546094c541498f8ffe3184404494f9cc6293a42bc8570316061c68548579a0e06246c44855931e474a3eacdaf10451ec63d887d510ae022c42a47d5810e02244a747b18faa1ec404687d094ef16042c18a768f8b022c4f447af8f8a1f2404687ae984f152410d8c2680233b740518011058936be74b90db10cd26fe4df895f024a28fa658c11b054d0f9e1b08edf07cd32a603e80c6992b32c46548daf192a32c46548daf193148de51c8a7304a62a5291ac8bb21ea23c2654ccb102c2058c0ab8ca8992b056c64a52338b06299a918c2db059e33621f7c2e51c950cd619a83ef201548be1b390a6a45b0d64217522b811a3ae2910c087163148760c581891a913fde2a18ff69cf7139473d520f815635a2834c47905c241a26d7c15d02ca058c6d74cb38bb63bec8e04c6b98d632cc633818718d932ce0c4818b193116de29885b6992f0d9c1e683ac98d731ac64b818d1965480e2bf84d10d6545c62479202a2cf09148b3817522e1459e01180c522cd07760ee8f5ca363074404281e4a24f0a947f3510996a2442462c419b89ba066c8d88452a05b40b44fa47b38fee02343d9510985b6311a868c4870902281a816c2a513d53dfe816851b08a12cc626d8f668283040c0aa814093ff2264091885292a715447bf90c48303060416448c3918627fc0908952965f449c884899e93df146c0f148898242253a293d20f11120efc1e280b10a92152c59f82230a4e03ec577485f818626a2293d20f016202b45978b3f076622241df83c50a42149c1d385490446152c90e885f13e210844f78fa921a22cc405c89c6a43b152c043888a911302c444480f70a924882444d21d111148861118b3ea41f483c91085490fe6152c410837b10621f34914c123244f1354912c4550d7e18f48be8e8ca4431fd4907854b106648843e48123244713547b35221876e20b404680f90f813af620e8ebca40f1374903521f82f2221a90ec549077e022c0448864a437040c09fc1ad027d486626a9217886e3e4a878c4cf21e12df62a88b7c94132bcc5048b0a957f0eec90b4ab7957e282455b521787822bb2444c5490a9627d441080871111484e444808b10c9484623d8af6a41f483c9089213077e121c3e55215811a212a909d2110a92) (q (ReplayFast.packedGroup 6 0x3fba88fc5450a8e22fa486c4d51219441e126824901fd439e12490e70842093407f5105894215d2881c4cf15cd439e2d484d706de0ffc87384d5099a2c6a873c31121b7135457050d7a2ae4522867cf7510032004437808b0f6920060468087100142ee60683aaa167092411150a789aa206a852c55723ee0eb284dc421086541e68f88e8ca0df2fec87e4ef7816a3bda828c5310a5214dc29e9244818f031c202504b89b2463a820c4db21cd392e6758e4a8d0b0764342503385b248c2814c54b245d409e122906e832b134c0ca4f7382b23dca184c34b06110a26190828899c30bcc6704bdb868a2f6a413c417104d40062c291e0826b043c09a4ffd804e01327f9c55b23a93b2e2058eca9fdb037c4804fe986ce47d27f1c247220d3e5e0ec904a9f0f133c8d54f718a8e45fa7b1c4cf234d3d862a290b29e6f134c8d64ee989b646723bcc4dd0ef13b7e20c90a49dbb161c7f64ed983ae447a76ac40f1e6d195601c86549d1b025404b803b1e793386015816300990bae25f8e9e84bb097467082df05ae0b4466a425d84ba3a3417582e319b53a3671f82f119a5097612e8e409d0b40a47124e83812602445d64e818ad21b8435b86e30a822c648828b5e9cfb0a941db920485df150436c82ef0d7214347f14e739d0a15a272fc3d119de2cf2725c1191bf7139473c4dd58832189a6ddc2ef0ac6144c7f94db789363f6a6c7cc050759361e26b916a9a4f15147c34d1f9ec61592233c54508cd0e9e2ad8367074d345e2728e9c974f136436c425d84ba392a591c10f174d184e04683828c173a0c15c45b99aea1b8221dc1251e8d0746092876282532c1c05c889c810b2c842758b228087054c0818043031a00c402886130876176430585b90bce1cdc09481d109ae021475c4d0989c639ca682c5490aae36dc29f4d0380f2077a680c4f3098533fe20b838e99fb039413f80fe97970e2c5d148ff80762f2a42bc8ff10ae342267dc421213533e61d6806f106d1e1e31e878699ef433c37a4cf58246433c39e4241848208422bdc0b904a63b0c740822c895b0f6c2bd41db860a076c2564cf387a23afa678c5451db133be1b38f05071e00ec15e801f052a0eb4054901119db14ac3974ceb89c239e2674c55114bf150452f4ce7824613542a286db0db23a343558eab06f63fa439e4c2f824630ba66ec36f1de130be2a386db0b1a1aac31e8c2e98cb137409286b70c6a30be4f7844e982f019429c91da97e7151c7b84bf18912121c5684ba5863a1124754900092bb073c4ae48fd86d20c44617839487f30fe447e890c974700ec83d82be91ff215c6c3818d1b1d23f647e83f9053e23fa1fcc3f911f92dee2d88ff096df0a3c1a2902696bf1b64289844c96bb0a948d34b5b80ea41025acc4db09a22c6a480c07101912186091848f220520d691089e4890720d423d848311fd20d6480848912691b9684686e48e8713848194727804205f2377c179048a069a369c5471cf91a164d4888704be01dc7be82148cef0a9483e466f856e41e230cc5131ce1185e04381928c1f143c2858ed88bd314442868b0113fa16f6495812321ae078a2dac4d522e1141e0238ccc8a0b4664283446781123b6218ec01f00360252163c08901162182002c0051a4e345c0c38d1e84c336646b780ab198d097667082e719b9080621f849c83e316bc14141bb89aa11ec21b85050da611320b9c5d70b961b5c1ab804c828b07348a14131811a40641c1411189be016485d40f5824624ca050c4e302f2132204fcea7055e01ee011844702f601961888be680c71384272811880c3106415b833e809f091c2c4854b17e5003e2728fca801714ec296820c800f0d1c07a8676800b00146fd818b1b8900160c681891b75000e0018cf1035e33d40d58cef036234140d68ced00c631940028e5f0b9500166788cf9000606bc67a81ad19da436c7744003828a000c676800f19e607ec5b7400382e6002c2e580030c3219cc6328cfd19f20b6c5d1828e800705cc0038c65000633f400585cb000a33c40078cf304f23d8409e81eb0c2e48e2002cc65000a0a3c67c400b801e31940038ce7000633cc13c8173007e3b9c0058677013e03ac2e08ce919de08d4132400b80aa014c0058cef19d2098409e4003801e000c13c8cf2800705cc007800719ce018400180eb19d2013c2e58ee704ce07ac13285c10261013e67e8c65009e414467c400399e2001c673800318c901860038ce718ca0154029806119de33a413080a0801f33c403d8c65001e057c0ac81f119d60424676400f98ca00fc0038ce719ea03c40328eff1e163bd40888ced03de08040078ffc822301ec0038ce719ea03c4632803f00ca19dc2e5874304b9019603d8cf5000e339c032805500ae002c6778cfb022233ac08591cb19ee07c40dd85cb1dce08043a18cec840307bc09e41f198ca05640a48cec8377319425e8cfc822301ec0038ce719ea31940af811119da07bc3934111a48201ee67a807b19da06ec1008cf700ca0154677811100ae33ec8e58ceb001207ac0038ce719e207c42e585ef1ff9080667881bb00aa33bc67e82c70cd208047be42c798ca172c60b8d03058e3df20ddc00719ce03c4632803f0cee3bfc2e58efb19fa06ec6788cf7097a057c6758f77040333e422b82088377001c67380f118ca00fc33b85cb00ca) (ReplayFast.packedGroup 6 0x395427d8e0c8fc72bec1dc8b108fab098c70c44ab80aa06ac77f4309861212ac8e047c1854a42dc33b44df8f822b7c26f89aa8f83137426d898a8f73048c245895c8f6b122c61747a38f461afa3c9cf9b1f4517fe3c985ff13c227c23c9c7e50fda0ed43f446418b02160c4e4460f8a8613546ba45ff87860ee44ef45c98a8643c22dfc1c70a8613548a0454d89aa1b6227fc5511d810fa62a08f4286530edc7d142ef879e025a12ac3a10046111c39740678492093403380fe845b123426d82ee83a70ecc7828eea825313343b940678c1e09341f4854d0652019c09480831e5613fc3f980831e5608b412981d304aa023432086570dc23c54490422d84a6219c4fe80b90b9208b227fc0831e561efa094c32907d2019c12981d30a9a183c12684ff142a07943198f09025208b227fc32907d2019c307824521c609342a0821b0896094c43389fd017208b432686450b1a195c27f444b84a62df210dc25303a63d32033c3290c1e0914871854d0bfe2a242a8806713a207347608eb90436124c533421b97be032a033c3e906520914126854d0492019c2ff8a890c1e2b1422580970435112e2a890e321c248dc53d8875039a0d847dd8ec1245618cc2df844b18c1086e2a682450bfe09240338263043635a22ffc245049a020c79583e68653019c122824d0c1e0ca450d44ff89fe09b2194ca3d10da270c8ad80831e560ca212ac1d30c6a19140f2822d010602e479582548a9b019c1248f5e87d731ec0578d4084ab2bac04689fc816f135c86d4067816e019c1d9860f049a16a42ce85ff04aa1e4c219841d07d61f0444583bf11390fae1f58829104615343fa43eb87d60efc58387b914290fae4fb83eb15d51e4e1268c0c84ab3fa4795809500de095230bc4d713d917fe03383b3049a16a43f1860f049a16742d48067076610cc20e80b707d217fc4fb88c910ce27f46d781c71d8642b413945ff8bfe1f543e088290a9a208a2ffd16308f2160c2ff861710a6339c44c46178c2e071c3dc892a8bff2bac2ff888a816f183c12285a9049a019c1d980b721c6458c3f1847913a223ac5398ce71505081e243908a8197135426b8a68816f42cc03383b3049a168c2ca80b71fd23cac04a912f100d02de124824d00ce091430780cb0b4e061404b8793016e350c0298c79007e35bc1328d690006358407681af004e081c6b68c2b094e1ed40ce8d5d02e23c0477683451ad51ed66b0819f1e4613f46b947938f6a21bc1df887287d31654124824507d220043c98821049a183c795808314c6079431d860710f63b0c54b4821839607340e7872f142d201e7dc80948f271e4c22383e900ce0ecc82482951e563fa4011806f19791e4e3c983e9049a2e94795479387d2019c1d99049086a20042d48249048a093430787e305363cac0c2843f21c6020c3c98a5b153e073c2668eb88f27151c04184d50db61634355863d089a121c3c948018492276a3f1c36721491da626a8c2e87d3019c1f487688f7302e404690d68ed316a42ce83b308650fa6307824d048a092420e8a9707d229644ea8877100e17fe05c80870bfd0fa643d83611b5e298c4ed80b907d1153605c836107d30fa478943eb817217fa1f3c80113a10ca64e182c790da023451c40b7816e20043f142078646081a05bc0870112271a033c2c70b521674219860f048a438c12680cb083a019c2a682c7049216a42d3818504ca0fac3b4880314f6021c2ff80b70f723cac6bf8c811a62000c6b28a73004e06bc1b0846707ce0ca4103c343040d1ee62a6860f048a169c2d48249049a0b1c03383eb1006021c04b83671fd23a6c410863d0dd61ee473190a5151121c6166804c904309147dd87b984aa286a2ffc0d70c0617fc7558eb122b10fae13290e301960fac54b88090af702e4043882087d7073c1f58097228635fc001915b15d63ae40988329053639fc56a43eb86ce3fa479580831d360fac6d580b910e2429458343eb9e56020c129915b147a09562af8c9680cf1534163860f049a091412487b9083a032c4ed89fd0fea27443aa8eb5017227dc7f48f2b012a020c74d82651b5a019c2bd8ec31b0a36946d585ff035e09547588ef306860faa3dcc2c71fdd15361268867048a0934307888f10ea073c3dc888b1fd23cac041809503ca01bc31e86eb192e15342ab8eb711391ee66d79018858f0f341ea860f049a091416387b91d2e02347ba883b15123ad45834e97a28629cc8ad8aea90e309bc32b86590c6a1b8c76647b993ee27444fe8eb50fe90b1e126886707aa09341e6860f048a0b1c44545e989261dca163ce97111a1ee443885e9058e3f1274bce97219e21ca74bd0191d2e1efa80cd0191f453a5e74b8f749fdf16a42ce84328c1f441c122906f049a183c606c7f30faa022404389f68fe71f04433808b1115183e3f99107181a0ecc85d824520de2b14873860f16321fd2307d06f163227444fb85830c1e44c2410d1b51e251fce12690bb048a441c83790e71fdd1efe3df92130112021c4fa47bf90421efc04687f2981b0914883824d21fa303421083aea0df41bc79550e1a1c227428c7c58304a61bf27f7c89d142a2a2457d85831fdd45fe8b888eaa2d725140e38aaaa2af094c1165149890e3d9a85dc24d048a441c2ab836f21fa10841ea90ba9f0f073c0918f86a287021c3ea4fef811a))) (q (q (ReplayFast.packedGroup 6 0x160c53f4917a42a245a78ac899135a01645704efd86ce3bf21d3c3cf074d3bf61e783929de3152c29f859307213b862a5858706d214fa76ad1f300453b4e2a5836d21413b361ff85a10a7d2aa655489ac9d6f3fa475b4ecb814e0252764cfe9079a3ade15e90489d37121c74d420f83aa097c10789a884ab161412a42ab85560ce275ac4d724013ac60a39118984b30948574ea38afe2c6a53fc57f14fd3a6e24a893a9ceb091473a4e9786e23d1273ec21f1c7139be8858f2a9cab0d8454c8f1299d70a6c657c3cd20910ea61b38f2b079a0ea261dc31309852dd65ba8ad097e32b1c4f284d522e224125bec08d1d812dd604f8ac7144e2dd426a8ce887db106c1f64b7597e22b1a5b5cfa904292b2e2a18f9295870ecc14d80831e212af614d808322a52ad604383e895630d9c7a24a8b886a42524fdc0810cde008a4c1c4d709aa2ac243fc0cf01d1218e862811b1a21100e1268402906b3a1c7ac4815982203a2409c11b1e8d1c7e152880a8677345c675833a8c6f021c31b46bd89161da233fc4e5213d182e1528caf0a1a143c35e907c8afb410443143ed849a27ec074830307d9131e21f91328867092c20d91d0880713940d343db89aa44fa149c0791da508de26a8a5e84630a9459741e7848a2df20cdc179222e028204fc581157a066c1b4857f159e48cc0f391db018a027c15b8ea683cf160455e819b24662ad40f38ac306b208dc1188f9918760a4a118cab5046215fc5679233204e21fc4c1805916e90a4e5638bf115a2160455e819b08160da4919858b1f3244444f283b31d0108de0f38ab515860d645638581157a066c205836907fe44441e88bf1094a316a0f3c581157a10842c08abd0336102c1b492330b160ffc38f911110fe0ecc1ed8815106a2b420cdc581157a0dbc55c819b158e0a4c20192330afe2b3c1188581157a0c442639027130621fc20e84330afa145c2c58513046e10fc565847b13ca02340928fc103cd08de8ed854906222f9c3a182370aaa13ca263c247236e204a219cac30a162b447758bf11d45100e2bf8acf0b02337455e419b8b022af42108581157a15fc5678ac703360c44270860b1d4d066e55c857f159e160455e92330a262ad415284330b5a2dac2018243048a21fc545898313ca071402c8125033510ce55a850b0a262b445f88e6f0ced08c62bf8acf0b022af49198e5506d208c4199c4c7046a476a118c581157a3954205836904622b0c33f857f159e48cc55a835907a24444799838f1f321014041803b053621fc05a80c50c3e0ccc2194e55846215fc5678581157a48cc149840d0622131c11a8f8c898f13841888065098e10fc2794c3b87a24442219c0a113050a4e5638ab915862ad415c82928463160455e84210b022af4204867f0b5a08c41ed84328463160455e867f24662dac11890fc96d72ae49198581157a16b42bf8acf080621fc20485490afa411414b84e3156a2b1c15c8983054a01645b5467f95a219fc61d8ac3078a205261dcc3b0b02108455e4c3b8cfe0ecc2bf8acf0b022af461d8eeb06d23b2c7789110987719fc1d98581157a48cc2048c3b216a2ae438f8e8d1e6530ee33f8ad116330efc40a467f95a219fc56189e51632107461d8ab9158e160455e840b06d22b442c58bf11d0130ee2858ee0963327945688581157a48cc2c58c3b13ca19fc568857f159e160455e92331eea023443f840304fa16ca33fcad11caa279433f8ab90b022af42c58b19010610c47994e5595a2160455e92330b16279433f8c3b95721c7c43f9221102919fe7ba808b10290a4e1ac82928807100c76a84b90cfd302e1238f2080f70af48ed80c500f52dfe30f853e8a0b071c2824297881a2d3a149c2a5187506d627185aa831705d420d818b05260a5c605418b848e3f8c0118235222904161578cfe806300c40c5810500b62dfc0da4e4f839a020c7604e498a2a424a709c4d11f55380e0a98b389b5f09e410a4dad877e02243e04dab8b02297a6aacd5518ee05546a44da59f9e42526c2c40b1e5135ce275904a9adb091c8234d699dce172c9234d65868a0b126aec3e30629350e12990eb1cc1350635b863513de1cf227fc1cd09fd34c60e691ea9a230934673c4e5035132a626a847b195109c68368270995f136c73e4ca9886e3e4264bc38b15f9118621b84608ccf199c6194c7b82be32ba615c43708f611325f2c03b01d12df60bc8ef9047a07541334b2f8a863c9a11bc53f046e479a54bca9719c645cc7264aeb8a7614c429b853d200e11ca56ad1e709912a5e829903319bd29ee6de85711b85298e7b081e50a2e14747644a5b86461b5a481c19f00ce05fc59948c3965e230a2efc4f90a06384a103c20711f6422c245890287df019c0d440a385a60fba008ce491c9e0b3c729400d8022003405143f780a2015c688434387ee380a02fc34306460d742ef805e87b30f64208839686a30a1c02283511df90dd61bb8375004523de2728e7e80bb22d40e288f6805f00bc069805c942f10242d6909a93c3160490c49df8b062a224eac107036605ba4e4c4e3088e05dc26249c7a41e32fa4c4c04d1ffa00a4001488f848a05e437f46f980a61be2445c233195121de16d91c490df152c5f2482993122324410c121024625621d5c36f0755201e372849d1c71200671e91c71be11fce90e80028fcb) (ReplayFast.packedGroup 6 0x114c28c843707022bda542c5830afe2a125d4cba90df6112240cc2b51b09202e40c880a851f00ac1474c178fe6351a5f3c61f1876008a583c50d1d092b6626a8ad8957f455c55f8e6095b313644b5499f89b2267a47ec29b11f92afe0b480b5182d2ade2c08b069537150c90b485790ae02ac635480d89b213544d5471f901a1c7c4084a3d89b213543ed4a098a1636ea1edc47b07b5218e2c3901a8e4f33a44314445888a1c9c737425394fa2a6c1298a4685bb2adc55f8a0885a313644cb401180220b741688e4705ae390a051c5811479004600880a31c8a0b6472042d185c60b44726460b890e182a559c17d17cd0c6656c8ab2818f209c2058e810632031a70dcfd91c352b3e26b84d515bd124e2498ace9def16b42bb4eeb89ae429a5a7c585169d3a5e2c38f209d0b150c8544e81803e102c18980c694f316042c18a7894eb16042c18a749cdf0c3c5f34e59877e20b2727c4eb162d38ee21183b08fc71f8c41d4d278b02349a710c5831505387626c898789ae13544c34db58a7a0ec26cbd16f0ac936560cf81a909c649126a1c4a5040e350a4e3c9c71b2933062528cc09a870f847758e389983081c3174cbb80b2420a494c929128132962ad8cf898f71b2474b8022986f161421f902896fb31cc0a98c749683007c15f4b1f86b60d5c4854ab395660d64560480f8832106c15c480b90160d64407481986b60d5c40c4a97952e32aa578c0ab1b2d2b3e2448830953f00f415e445d88223a4222dcded015e363222cc45908b6117471544599bce11646f94a979bce0b6c6f544c589e61312528ca51197632940ac8dc294a3377463d8db4946f00ec15f4a2f857225b2513c029004e000a39ac735152d289681b8ccc91eb23d451282f305ca3302512cccd05ce388250bcf9b142d25b6742896d206a331a2efc5df1cb2384427e8e52942f333471a82db1c5124a64888305125125b670e82cf198124de0428e3a8423052c10848f59c6a331c1768e1e91cf10441ef83671d5e155c67c47c188f610dc3e0447586d211d41488404912741c41f44863a1be28d2412c5650dc21b8c35b8b5e8ffb103c0618ff887db3e8c83b808307d91cee0e68b7c836f3cc439d8c37036e461a3f2c2530c8510ae2158ef701ad11d61b490c8825304a423a87e50ffa0f1c1df83c5144a28dc5218bdf195e3f14517829b14a242c452547e588ea20e423a8129077e2be43f28129078a0f1c23a8825159e32bc14d8bdf1f8a2b9c58f90b1163520962a88e9b0aca1b8431a8a1711251f9609483bf08ea2be409484750aa20ecc74d836708320e447278a1288eb11d43f287fe8fd3133c3f447e588ea04a41df8a3902520f141e3847507663a6c3f28a27195e0a6c2a08bdf1f8a45bc2b290f70dc2480c51647e58afe28fc26785c914be0a6c2a787e514811fa62bf8a5e8fbb3ccc41245c38afe133c67444759d3615fc2668ce888a31fa41db87ec825304a42e187fd142611448c28a3688a304a42e18e9b11b615a437086b7149645c409184db1ed211d4517851b0106114414d90648b8704a441c85c302523a6c2a885630dc218d45a08a128b87218c47a8e9b0aa2158c375865f0dbe18fc37086450c6a04a4509905f0b8624dc3ee91451239170e8628e9b11ce170c8a2896c91cf22cc6a188e6926f3a6c2a885630dc218d40948a1310c639bc08c48638252218c509492789aa24da431ce9b0aa2158c37086350252218c8498b1a90c73a6c2a885630dc218d4431812920be2a7c84784190dc6150449b9201124e0da47404a9f95e2424c48e48f5825223d474d85510ac61b8431a8a9f1426424e09190c48d77150426686ba8b87154486285c302a645d2845c3cd1c7104a674d857f02513f268ae8ce88e1f1c3c866800e929743d491a81211295306e0458fc89683226c7de883893272d0460d8c21050e2dba3eec7dd20be264a83ec35b130938ee2768e3a942f3ef4509460b876e182a19dc41b06750a5e2c382968c330f5450b43878a16186203ac38700e930ae26a8c2a9817103c605419b848a066a1fbc05307ed209e1b5882681cf039c1c48096a0df151c6ba506d8a8e44e20f8c21703e12d7e2a18b5e9d1f1624747500d803e403272fc5571cbd2d7626d8b5c9d77133475d41db89a2076a5b7c2db16dd18662c58618828b15440a248fd881a23f20a0c155028141a62a390d2811f02c40474e898b063a224b6c25312d921ae3fd808710d5414e00d803b22c1205e15182a1102d41262ad8367079e20da823ce9b14bd40ce1dd83c71045409e74d85690dc21adc37185410ee62d7c53f47e58ab60d9c67c8f108bbf177c3f243ed85360fb27f7c5990b3a06827f1c1cd1f553f162088fc49fb336540578cbe95d715442a78a488a5314a45754fcf8b0615fc4734f2995ea0efc4194aed95da3ca27e3c4191f8b156c1e783671f8333e47574fb9803e0dc441b43a988420ea27d5c08d1f393ade795831d1d6d21be272886e9563152c5584735a0d21cd466982e519b53e6e7ec8cc705c238927ccc551039a022c1df8fc69f232d845274f45878e0eec40f4afd86e63d12331c4150b62198a03ac07515f909ee2bf894284eb09d413d4f75814e08527afc58314e53d162af912c9de3157c1b38ef09e8702346784f2990560edc40f4f27855a3eca791c4db0d653c8620485aa94ff)) (q (ReplayFast.packedGroup 6 0x1ffc26a90368fff208450985fd103e1ffa410c821104a09be26a826e904b284c2fe854312b23f9426c86e10d66205c2c0829b1d4e27f2410c82112b213748898b069043481c39dc965132e1cec42e47ff8ede274411bc583046d1e2651c8789077e1ffa199d20712c9066e2a186b31f021904092896881430c44050819b0a720cca40fc1791ea51f5e37087258a862d4a300c581125517f624385fd002a046c91145fd885a17f400a811b0c2e2c1a2fec48f117910b6243842c8b770e5401c8b48885b136c00a811b160d0056216801515c110b600a842d09ae3a6c1f488990b73021c419450f892a2392216c015141910ae033824e87b30a941c042598afe095e3b98817157a0fa200ac01509aa078685289ec833304840cc4015802a095c0ea8e9b017a096474d84db07d2205c041829b1b0a09bc153914703c109be40b829b07d2020c6c29207133a047212cc4db0a82219c40b829b0542279412c8a5f0ee6143c2a783b314223cf41d38c3713fa107473b8a1284b3160428589fd0aca102c1b48f3d1b0a1b8437487250766020c30086b10856281205ece9b017a3a6c26d917104b1095e137825686a710fc850426f89b645c474d881707d20a6c041826f1b0a438c0f0c1e10ee509be26d8e9b04b3205c152892084af3a6c26d89d1017a160c2a088170b1a1dcc433829b0c120ecc79e8f1113fa020c76141e187663c4208ec8170ee62b0c1f440bd89b63ec2020c4db054a205a00ac041002a123c2938129017a15442b286e10c6a424c08e82a7091e253455a87d6823b150430b89c4817b16d44dd404189b600542478b0722e2136c2478527025216e41538820802b121c00a88cf0aa2149c09485410aca1b8402088bd240e229c1538d7511c1010600a88cf0a4e23b40948c3b054e112c4704015890e02f426d82571ece0474093881707d20a6c15282a1053a020c0f0825911ba154467485650b02160c04f86df0c7e010400a89211b0a0f644914259908e21046c28ce90b02212212bc527017a04a4466852709b6481c67488a50b060a9c46f40bd8a4e136c40b829b054a0a8445c89e5117e33a42c088c106d21c9407f40158aa21594375865f0dd21ac437385c50dc218d430091b1187a09bc00a85bb04b2095c2fe80bd01b20c9c77f8d8706a610b240bc541104a14342858f928b7315044e8876f0b721592116c3c109b608b41508a089023206c40f829f10211c7e40b871e95ab0f3475b4ab589ba136c4a643e987d2142c28b8ec090ef30447624475881611d21b5c15910ed04161b5810493f7209c4fd49e18b0a2b524d0c54313c105ce013817292a3161c76648938b062cba43bc34510ed1ee626a87b8910b102c83c8f328e4f1c9c3b948618246254a3ebc121160d1e1e0e681cf1195158e5838a5f024216044a845279d36158c2938ceb0f0e244c13d893316b22ad43b947878f0e45c45ac91028f0f2b847518b0d16b21f5a2b1c0fb0ac6149c675878709aa45c413d88928f0f158c2938ceb10c2244c4298921128602348938b5d0f0e1afa430c9a1110a2b4c573808d0872133c43045638a4e33ac5708ea316b2224c2b18cea8a4f149c81a8ceb09aa40cc8b889331e062ad61e287ce9343136c8b84527a06a33ac55a8b632106426c4d084d522fe42942c1917112420a9479c85271e41426e8418ab516c640d467584d5213642968b88912a137426c2c181cf22e2214c9158920a13723ac1f38a7302460a948265083956a2d8c81a8ceb01f6487c05b9037a2e22374429873b124140d655a9035161a02dc1538a830b061f5e3eb8772a06b33ac55a80b720662a0c2c181cf16c62bd491587731d72226429389a0a0670a9c55a501b862a0282809c4db21f13dc68478a5e99d7283446489ed091e3dc407d8cea9f6327dc15287f5077e39ca675ca0d13da23242478ceb1ee328143fa8f15878a15a46d6c6e90d6248b2675c9ed10ce2834464848f156a3c5450987f51b5a27dc67585c89e2b219c4f68a0d0fea36b44fb8b638a962d8a4e2cd7513892d8e2c284e308b92ad655a8b631c3a3a6c9039171116d2c1e1c38b0714bd2d8e55a8e9b119220841c38e1d0a823a2c1c3844f0a1a3ec255ace1d141a24ec4d6811f16c603ec55a456395ea20cc794856296c72c343eb8f70956b3c5444c89ad141a24ec08f8e1d1d362d8c55a88329ff33efc8154fe58aca481c3b74c2998521dca7ecc78914193e6e5e18be902aa2d42431c24b10c526762c0899c9b6b106400b809310fd158e045856298f736d463d47eda2da1fb27b4c1c523fd3d862d9920a8f1302342b1cfe50f12158a39dc5510e753c861f48f6122512a660468a9922f53c0e3b98e818b0623aa163c2c707d139be3b78a5e9cb315fc5734e199c2e386416d8cbe9c8b0edc72c4b6b8abe14ac29f4b1996d6404a55cd03316322ae26eec5b11d2d36b66d683bf0a1a15f25bfc58516fd25ee0ae8ddc834f05dc0d3405d92f601723e6c9310f9a0ee448f4927899a249a720c4d9101a267c26a83b7132117062e08f0313a936ee428891100b222d24bdc1c712f52fd67438bf495e7247c2458af29a8f135c56b497b838625ea486c4d7121931ae26c84d5115d25a62c0858312d130ee26c84d7114d13ee27d8194933f13544cf4777899a1dda5a6d14d0db12bde2a18b4c88a71bdc36d86970d56) (ReplayFast.packedGroup 6 0x7540f8858501ee3ea406489011cca085400b801f0a7e3b4c2cf87bf182611a45ca43fd81f60fd655b84df158a0ff43e6885507ce0fd21fecab709be2b144a283e707ea26ac4ca898b1dd2266a1fac1c31cd50f9e4ce91ed223a255a07ec88709720d4c21f855d01c6075490f89a90b0a03f42cb853f01ee399207ec9a9048607c42d580f7025e152c48080fd07ea3a6c1f38c0d17010f9e1fa854b10b220a41f38fd915e90fd6097854b0f7e0fd21a9c43f0aba075490f89a903e2161442f8ee106a60c441fe853f025e00543df809707eb2e041f9c82913390d4e1b7855d03aa10fc770885f01c6487c0f885850a7e04bc19cc0970b3e0cf400a87bf17022e14594800302be36ea071c9a903aa038c1f883f307ea0ce42ae843f12a10ce62d0921f01c6217c20582430b360a5c0f8849f127a04bc04b80150f7e354c5cb83391339038e4d480e3135216840648e65002e007c1a9855f0d09267649c91ed135524a62938928932713648cb49778832397a478c6350d22079428e90ee8c2b134c0b58f4b1e2506560e1811f032a185482e47c78f8e23c40e18976849f0394127497398ce31b40a98c6892e332bc55c496993ca2d0c53347e38432156411143e787ce1f8a4b2d0dd015125360868d0280fb14fc743807d2395252e0d6815320b5040e2ed8efb0412115c24f40438206054c02181ad027924c6081804302a604fa47ec8d72336249247bc94b246a275c08f897691c30eb41d7836f0845237e4c890d913e5233601e81a891830b1c09448bd8a963b3c1a946b9998a332c1f28c9289f313545a6432b97fe08da0edc439099a399c0ed86a30d4a1ae4340909509f20caa1edc4eb07b5229e2a39056914b0d9c67f829b20722f7c5858ac11262124404184d51406048c82647d38386071c3e9489b838e070c4b943eb87d6373c705815f19a10fae1f58cb702c636fa1f5c16102ca3272056c3eb016202b46454889802e2d0243dc36d072521d62ac8ef690df0d5c83e486d9fa644123e3c1c7038a22ba3e1c7c3038a1f1a1b8c3711c75219e0a5845290bb161c206867e88a7157c229485189d63e5241cc8c710a23d0c48f482583b23972410c5811601207e2a2854713e520662a18f228fff3ab406e47f3811a247a3f8ccc110dd1fb609188888fd33e1428c8aca8fbf284c09187de85d314f40eb81d923e60e4417480948fbf284c09288b28fa3000c3f9818d1ab5148e29187c302461f423ecc85b010e1f7a19cc54309aa1b6435c83390fe230ac88e902c88a70764890433989aa150c19c845324220a945714789a1721bd20f8c25f048607c218dd00306351dbe1e782e90e77024c15a91ee8c03024c40c43979d9e430a15bc1051f660adc04983968bfb2f3c15e83928beb11ec507437d8a26145404f837d091236922e1cae9054a2bea2b1cf7b03410ce62a186db0d563d1c19c8a0e8a9b13841888d008a4704948d743398a860ce21a9c58506a511ce20c855d1d5e0f3c0498e8308e6051c174445182ea47f20dac5850369112e15988f68667097c84e42e99e4e473a12bc41b16e1087610e80f90145087624382c7025213842c280a30ac2087412b82e91ec2350a174c2e9001f0c4400742e99a223c6420d8bdf049a3d74447887e84af0b1c2b082e909aa087412b84a51851095e5ef825685d3095c051841b07662f7c81c8bf105d2020c1e383c105361fb482787d884af0b1c09480a304ae1354199844b09aa095c2b486e10a8645c4359850b0ac5112e26a82c70ac2095c10e85690dc2150c3598f81102e00dc4c94333866608dc62a858313a2481c4b843e79c8a45da19cc6d922463a12163c0f7014509be0cd865484af158442a920708a20efc1e289f0846f161420d83111bbe030c2fa419b8042312a08ec12f0a4d028e24380a280f7209c1b48d850cde01ea051c257025217f40cd80a3023a481c4a9811b054e09bc39d411d8aa21594371854313b6135408e8959014248044fe411d8aca1b9c2e286e10d6e1384825852309d2103418887430b860ce2051c19b04ae04a42fe89c3240e259426a80a101460474163419b84ae04a42fe819b0a9a180427f876f046e112c41283e6846f15442b286e10c6a45ec11b882514b11dbe12b85510aca1b843228953023617f409484e110f621d403391648c0315340cd8257025217f430086e108fa15942b4886d14a6142c28883b309aa48ac0338f671472046c61b903916ae045c03981de8c03183c50d45c385362a2a2a6c257025217f43b785650dc21b8c322860113b6170c87185430a9918063b785650dc2183c4dc419b84ae066c903896512fa112c4b8419b84ae0ccc2b286e1025217f44e1860109aa066a300c64513b6170e55f89d086671544199876e8a47159437092071f9a16044fe4257890e095a12cc4e1081a0c4419e42578a46095c267857f1cde17f420b84cf04b1148e29182570b8621b421c8551099e27fc73845c38b861e22291c2570ede1fa212bc5fd104213943ff854b082e095c509889b226a29540e6852316f61802291c54b14aa073489a8a870a46180658791791071148e1248e911bba148c05c8b0484af1ffc41085fd082e207c42e80a109aa45c4300825690bb20843ff85fd103e209626a841704ae205c47e90e2903f17f42a1876f0aca13543708d7513a202847c189fc8fff))))) (q (q (q (ReplayFast.packedGroup 6 0x100a096d0d104b50436209904481e7333c0ac8e0680ef45a4667405f89aa048c3da85170ec50176079805f00ee017426a8b0681e720a402f40ef8536205a02fc05d00ee1f1c02f812f044636f447b80b304e6195c32c86350dc615942888cb50162079450640b38fb61fbc08f87ca80bf1f1c02e80770ad21bac32f805f04e623da02fc7c7025e017a03ec413082a005203bce9b00bb04bc02e83f300bf088c6de4045991a36740ac8d9e807f1e1c0f2403388f61204418400d8bee02ca003c00d000d004e7638bf8801b00346f28deb1956379c5ed866b0bb200b41438b6f1a320c9c0b7400d9bd600341a28de6801b004c6f5800d006637b41cf8de71b1a00fc65590150be6068c6d0888b046604da01fc013195602ac6ab8073192d00ce00683b3002614c429e83ad002614c429e820300f220da006c0130a7614c429e8a971bd62f445ea8de31a3232ac6ec81af001a37b401980ed01e236846c68de7007e47942e586691aca47041428de9066601f418f805e807f02c46088d5703aa2fea019ccab004e01440098a971e3a31140868f58801b378c6ec81af1a3232ac013803f00a2004c54b839f1bce3634078800d0bd63c740558673188a355c8e0810d00e6472c6f440139a32004c6f68deb00ee379402280331bcd011603b8de5008a37646558a971bd647947c585cb030a06340c486611b62375c27e8e9f1be6129c25f82891bd101de0228dd919562a5c03b8f8b030a06340c48db11bae00f40964077808a001c65580131bda37ac5e88bd508b602c46ab806f074a0e8c37d865500be379a022cdd91bd6153c18f80071bd60c8c6f483271bca0a441998da123ba129c8058343066a37646558013152e2f443278ffb0966375c0d58189008a05c4310861d0b9e05cc2fa91e5188a116c3af803b00de2592022cbd117aa08941148de304ee0992009cd191bd6379c0038a9717a22f5465584311bb2004c03b805f01de37940228de908460f8c18440ef9bd60d141d9841d152e2f4c14380ef1ffa05bc07985da82df37640e186d681e73bec5ed40ef804e17342ea86650ca60aa4812835c80bf37646d8828f1d8e1cda022c29105f210c401e90ed11fe05ec15e903d073e0e644fd40139bce37646558d19152e37ac18f8323064e37a46f282910026173c2fa805f051d004e18f80071a3237ac1918de9064e379414883331b4247741a18de71bb20d140228bd117aa0e741cf853f1b1a12ec075873f1be5001e00380131bcd01de6f585031be1004e6f58def06b2004a02fc2f9153d004e0098de91bd634646ec805f030a06340c48db11bae0bac2a7405f9bd634646558dd9084e37b41a38a970dae176c77d85cf0bea2f6c1648de508ae0be425040139bd6376468c8cab068e2a5c14580131966296a009cdeb06462a5c0c2818d031236c46eb8e9f094e0c2c33d85cf03863ff2003cdeb1bde0d1c54b8de71a3232ac6ec8027002637a4191800700be06fc5c140139956009c6ec84b91bd60d1c54b801306ba2e0c3448c450bb21b5c0c28189096d004e6ec8051008a37ac1a38a9717a20c7c193864f1ff637946eb8291201606ac18b84a70026188478086230b9e3bb4802828f01de363401e8da100ee2592009c189035601140b78f4f0202004c6d891cb20fe12ac07780f31b4201dc6c6464f863e0c9c8c182911bc90a3e6558c45051e36c22facf731ff9001e6558027007e37640288deb068e2a5c191805f06ba2e0c0c281890d0e31146eb86f9000e3dbc6d082351bc5153e27e8df2897337646f984fd1bd512de1758dd688fb150c79f446197322e542d543fd81d205a462643f58186079a1bac3751fea008a1bbc0c106ee476a11bc23702310f9e42388bf010e1f220c7ceab0cba07a40c78272870b166412681a886db15145314353810e1ffc7de433f893e24f471e4339903a0d64416433387f60c52040c5390a76020215fc543103d096e2fa8a0a82f70e1415f40fd8a9e118423e40e390ae1f4460b40c98aca1b8c2a08a5f174e261a03ac0c91d36090c03a80e3243e07c424f812f0a4e03f45e18dcd05022d3a07ec55f01c6032490f812f0a4e07c403a849f01fa090c5a7888702f6052c140833281fb032474d888702f601d40a5825f03d630c45f481b901fa193c7858f9b20b503f674d825f1862089413581eb04b5032603a921f03e2032449e849f025e0fcc5e140c9910e05ec0ea8075029605a490f89a904be07c42c2855f042a03f47d480c909c212dc49e872f07f90326121888702f601d40a5915501c6161406440fd8486221c0bd81d500ea052c8aa80e30b0a3b7425b80c9850216aa03ac0e3243e07c407e80750a9604bc07b833880eb487c03a835301c6090c0978527169e157414080f7041d01d60f88353156e03f421f855d01c6221c0bd816903aa487c2c280c90b32165c2d8853f07ce020c03a8685067e137c1b683f51e9212e4453436d81260db2342c72f012d0f9e4d481d50b0a10fc2ae80c90b2e14fc07e8599182607c41a98ab7243e097c07b8fa9180a08542349091101a1b64349872f101a04bc1af8ab70f7e0ebc1d9883906fe0f9c5798d52819310fc2ae80e3110e032423c86851fe212d4237468583e2487c0648f49097204bc4d483531fda152c5c080f70f7d12e688e899c8193097c4d480fd06a610fc2ae888702f6) (q (ReplayFast.packedGroup 6 0x24141e18b25084a027c2d78ebf0a92022c05684331c9639ec8ae8fcf055102b605687cf01160de448283c31d7e233c0e683f91f3905368cd8908815b1f3c0458379120a0f0c2ab8ebf063e0d547dc80ad057635fa056c9af1209027e464802f81ee00bc04f814d015a3cac60687f503de011c0a680ad1e5632041de89f683df16bc2aa8573093627920c4c65118e635443428686815b28140a680ad0a863afc2aa85af0ae6126c0f78539087e06247e1883714261074149857f0bfe3f420f7cebf0aaa1524295868511c1053675f85550d1102b675f85550d1216bc2aa857309361fd45638047015a053464040ad87860ef45028f2b13e5027e01780f7013e1554161901d058605342d785550ae6126c5638f891d7e025c4198047165632046388279015a0ef46438a35039a07bc63a8eb908d213dc64242c39d7e15540a682c3012e19442a480a906e63c64803834c858716bc2aa857309363afc13691f7082e3afc78891e3015105362d785550ae6126c75f808305861ef204fc02f01ee027c2d785550ae6126c75f814d18190cce67382b8813f03dc0178ebf0aaa16bc2b9849b013e053404b8b2b0d79053613682c2813f15542d78573093611e40a6809f0ed105362d785550ae6126c75f814d06ce3294161c36720723c448f18836829b16bc2aa85731d7e011c26a812308f2053422a86bf0c7a07a486287b2829b011c15187f7212618e435583330e7900be75f8557058600bc13683670aae3afc0a68836858703dc75f82c3005e025c1d7814d01510ebe04b8ebf075e04bc1e543af9d7e025c1d783cb829e0d321d7c5571d7e3ee41d78beb05f90ebe2ab83ad0a6a3e2413f84e5021a23820a6c01d1e3205341a640459822363c1d7402f81ee020c0178f11181900be07b8c0d1d7e155c16185af0bf63ee407b86d3010611e4166854906f2239c1b38bdf21aa3ccc8108837075a16942c985a9066a007435a8c11238611240178a51008a02c40af87f51dd602cc2a38123054e20ac40d8a752345011602281a912e6034c42c402f94a215841e58c9f1946328464691c10cd617640178c66879702c41e5869d0ba2421a369cf19181a0d9c41b429386e6007c00b85fc847b090c74a829304791ad61b989bc8d1309b404b4687815e02c469f44bf89c6483426191df097d1a16054867b80f21b2225fc43f097e11da161c5af0aae0b0a0fac1cd0aa618fc83481f506be02741d646738b5e15242958e7a8ce3007400b8ea91d1d19962ab836704da0cc2330cf191eb90b8e6a68d5105c6353a32cc22919ed194e52b8e188c031f8c4e045c7965e2c8223fd17114250e76799888c806700cc417848716410d366aa8b7d02be05646a24045808a32440a98c8e84db0d9c67c416b91de22b2027ca2b147e013c511816b054246f4136430b8b1a2bdc31e89ee8563022c1b6426d89b64892129c2a5244d05ae09188d4809f05ac50287f9058e29141ee85af11aa171c0918a4108fe013c434808719ed013e1638a450b5e152c20c85f7148640fc35a86bf0d1a18f45a18a7d1bf6013c515830b09d60d3451d416b940a1fe44af89bf02d60b1c52283dd0b5e23542e38a41212e1afc31e81e90106021c833886882d728144af84dd137e05ac8a48a4482d7281450f89bf12be07141588a2b04a621a40b58cba84a7287c0e28253147616041ce42538832287c0e283dd09ba152c79e8f3306d21804156808301222f2467b8659148209b42aa913b04a50e7620c8a2b09ba150c51d8e6d1d121b4c3f3816914fa094429e839c8563287c4af83dd140a0ac451d85810379193e5098e9b207d17862aa85e08c471af43e745f7849a06d22fac4cd10a117ce74d85648bd70a7c2a745e98fc21394033852b0219175608f8e888b9f027c35e8ac68a9f1f3c56387f5013e1af2185c0c30615148e35b81231efd147e1e183bd15dd0f9e1f38089011620fa269cf2f2401134686a859b167912ee1dd8e7286170c2c79e44b98b3206a225bc7931f750ade20c82b6818f0da4063445d8a961172221c4431d6112ce2c490be895f156c63d41a789c6069a255c47b1341065e26c8196818f007c063445b854a0db20b9c1cf223e160c75c86f11d12020c1f38f0902e510f626c85e888630f5420a85570a9244941b38fe90df63dec7d9442786c2147c88d440386061b0a1fec1e907db046c0d443a5805635a44a543a389b23a221cec24704710d3621e8e1282e31a443508170864b13447d043219fee3e541908aca84bf0d9c3b7422b89aa351a0dec4dd229505ae09284dd0e7103b6092843909a6073c0b58b4318062fbc31c8633006a18443608f090ef212bc258822b01a60c940de834d01da19c212dc25f04b50e660e181c511f10d763e987c2846708cc49f4347891e21821a1ccf50667144c35e43279ade15c46bf43238c6a424a185c3690816101419b84748423088c10843099eb6262217cc0a30f790bae043889485531e1c75c428f8822397a144c4d50a863e0a143c4131a2d0a1603a82c684ef02341b6425b83aa2c62119c459100108a64a388b91142049446b41bf905224ec4d6811f141902ce29180b283570fcc6e64105820a3b520d1c55b20920f3c8e64189887e1d920bdca131d3643da0b9c11b026d05c61b083ec82df05bc26a8a0c82df135457a9185106504de20d824d07fa) (ReplayFast.packedGroup 6 0x3fa101c55f06ce0f4480f84d0818f05340eb81d909c609e401181d5018e080c29d90cd09860a4c4138f2b19e6005453c909109d22b3c18c82071f29080e0a681d700ce3cac2af83671b0a0e5443d91ef0b360aa407f83b1040607e414142a983b2075c011839f0abe0dc2149c2ad1df907460e88188851f0c6471a4279829a07be0eb813283a315a4370863512d105360e8814d1e5607bc120c41901fd07be0f783d103a2053410acf2b00ce152c108c5b3036907be0e8814d1e560d9c19880fe83a305342c2872f088e07447888f5902e507461e78cf3029a16143978447186e0d9c0b9811b026600f433791010dca128c03a843521c61cd456389831d0905ce033817e829b157c0a6806706ce152c5bf809302e5062655d854f13c629942bd887c829b161439780a7197a30dc1e8854b06ce16143978389029a029c22384e30abe06242c28275048105ce2718585063a19540d4410d995e03fa062cafd07a603fc2af8373014e0ec40b981d11e32007c14d85e503de20941fd83f107ae0ecc00e810d018a219a086c82507f60fc41eb83b3014e076400e855f018a052c6d740c5904a031400e81f5021a10fc559410da1ca0cf426590270f7e0fcc79a810c83eb019c67341ef8abe0dcc05383b103a20f4c21141d186e6029c7db81d1003a052c13c845283a3157c1b980a71f6e076400e8189829608520b9c3cf15f9007e053855f003e47320a6c0a703b200742af8210803f0bbc00f413b8926153a00fc0a7003e157c47f91cc824f41440d2410d93ea29c41d1899481db0e6c78d40ad807a0bf204fc10317f1013e60291f321320e42022cff9218d00fe1e18f3a805f00bc04f80ad0f9e013c75f85af01da40e41f3803f008a211c4268127120a4304086884e824f0ef41518d78821b3afc0228841039a213402780ed2072211c3e783e709aa1e2442c806709ca04340b9884a808b1f3c0278ebf0b5e155c2b980ed20720f9c23c8045029a062448d88d112323eec31c86330d56049c45484dd0875049e81c8ebf11a2073448c891b086e1cb4395831f0b5e155c2b9885d122a160483481f5027612841668363024e1e220c4c14d0f9e013c75f80ed20720f9c0c4806710ba13940e888d7124a466c086892c83a3013c272885d00ce1f3c75f80ed20720f9c26a810d03a207340b9893283a3234c2c0836111aa0ee4233410d8ca204320c4cebf1276062432c88d88313073449f81d1116d05ce1dc8b931d71053602287cf009e3afc2d780ed20720f9c8608905029a0ef41518b9311ae12dc492885d18d646920a6c5af2182241401f87cf009e3afc076903907ce151c46889191f76135431e814d10ba3eb448a414d923204bc454812505c5011601f87cf009e3afc2d785570ae603b481c83e708f235e45c58045218224141de851f1232104c827867f1151011675f85af0aae15cc02780ed0f9e40e41f3803f171635e423c804507720534635836c829b019c42e84e5031204341b08a9911a9011681c828e807f3e243e7804f1d7e16bc2ab857301da40e41f384790a920a6c328814d007e01140f78173051f246c46889191f7608f6654863882e71f3c0b9818883df30441b791db01523aa435a4189924a234c82781cd11563eac03384e507720434491417398220d8472a8a9911ae232c8278f63047a22840bc88da808b151c4208847109a213c0e68553086e413c41e885d10921604213403f9f12155c14d87cf009e3afc076903907ce09e413f8045075a00fc29e836f108e212411d8e55108500fe02283ad06be14f41b7823b007e18ec30386970702245476188e2829b3e242d785570f9e013c75f80ed20720f9c2a490c11f72222487688370a720624876827f066606fa076c5570d11013e2ab8ebf0d12013c3e780ed0786241448685af21820ee42ab8ebf0a9205340f78359119e241c799817283df3afc2d7804f01da1f3c1e1890521820ee449085490aae0534486854720422e4475e414d8f9e0f9c04380b106ce3c14788884d108a213c2c9829b06b2470c0dd8cad08be336a076c04f0aae3afc0768689029905ce6988908829b1f3c4868359108a233c0438b93231103b6027854718a624342f6404f829a16bc2ab857308f21f3c75f817315de212c027890b125a021c7dd84db0c723aac35580ed120a0a845af40ed8aae16bc2b987cf1096021c7dd86390d563aac26d854708f24304497903b05363cf407641739d7e05cc473892082e716bc3e78ebf051e025c1f388d1120e246415c83f909b62e248c4414d922616bc2ab857308f23afc48687cf0116053422d88d6829b214c8bd86390c761aac34b893b0cee14641ec40ad805e02b407d893281db3ad449140ad813e16bc2ab857308f200bc3e78ebf0a921094056866501da10cc72589270f0e3f3c8c58919123a238c8d08173115103b675f86650f9e03b41dc892081db03b41ac891281db16bc4868ebf21821f3c076808b029a236449a890f039a0a947ce414d8f9e022c2ab8ebf085210740a6840f10ee0eaa0a6c08b029a1f0447e414d829a233a076cebf0cca2482056c02f015a03b43e78905078616bc2ab857312ee0ae41fc890706aa26d2076c0ad005e1f3c48283c3164a109404f85af1d7e1524219841b1c9639ec8ae8fcf0552020c86a872b123a246439688e301da22a2056c02f0f9e))) (q (q (ReplayFast.packedGroup 6 0x842a580c3084612bc0a884f516421164093412d8832435410a41139d0e069a038c419102a0982027c21f1c6900ce0628033074e3f141e78367194a3ccc211403383de0ad414d80c503ea00cc02782c71642044c0a68eaf012a01cc038812d1df2277c597414d881603140fa8033009e0b1c0f78bdf156e2c8414d8acf0299044e08983cf03de0ad41568bdf025a06247d9412d83ea0314019804f058e0214276821f067d044e1b383cf0662097c119806704b5013e033821109c6013c107825e809f00cc1088b6303de07d4848829b079e2f7c0628367025a102c79988851d1a013c0398f8d1df20c0c710820302262c2a096c21103de0ab41e78bdf018a0d9c0968179203614ec296823f18220eb2096c83303de08440fa82b5055a0f3c5ef8367025a074400a420395d6411c30b84d7040504b6505889715fe2a04096915a842307d41088b1c846707bc5ef80df08e908460628aeb1d463a6c5ef8f70841f3c5c0d4403383ea0314019821104ea083a019c0331e5607d4062822103de0f3c5ef836706f208f413a80a304662c8213ac06704be096e0bb86fe847b10941668129126e021427683c90d3619a467d91371c5e470471542339e5607bc15a809500e243f406280a3156e0a6c597421180663cac0f782b5012a01c403980c503ea2f7c1078ef918c2084436e80148423282c5508831112e18dc540420f82522c72019c1f5018a019c2a58033041e028c09484190421083e01981f503de0a6c59085c71076285428b858103de0a6c1e78367041e08f40f2420f8106021c198839c806707d40f79091056a0ab41e78bdf018a0d9c0198a0b159e2a844188a4d039a463c540812d1e9a3ae4128858122ce2bfa096c083010e0cc444b4033825a080c0198aeb105628fc58481cd09023b04041808706622242019caeb044200ca101cadb145a206c27f8083010e0cc4440403389ae30941e2803307d2297c04185810fb904b63fa8a05025a3c544f441f5879e03141b3802f0aae467c2cd8fc083df3bf40f78dd50db907be03381ef0c4d062601084e3088e06220e8c4e30266043c0c4c1770551053649e812795362c72062c52b018a152c0638127029a06242af8367106906263138efd1baa164c01c872f174a0f3c1b38ecb1f6d05362a583670abe031c09380c5031205340e886e5094618ba0e8c19b17e90626062814d018e157c1b381d103ea3fa401e803922023c448f783b301fe096c53b84a50e6a06220fac3670a9614ac2af8bb7018907461b381270a9614ac7aa80c503a2105c54f855f018e031429581270e5e11940e884170832102c36e8411086a046c0a68f110766451c0fa908f040e1cd456381890fd608cc10741f5882209020e8c52b0a96157c06283671d0e43fc09941138d862b7a062c11303a237541b3873b055a031404880230abe152c295828283a3044c06283cf06ce07441c791f3003d074603381ee818b0f3c09380c70abe019c1b3854b1d5e0a4c77e8ef1066216942c982b5018a2ac40e841ef8b4a06a2089c14d024e031c1b3854b02263cac101828f03ea47bc83283951b0a164c00a81ef0abe0c6c00a8233040e0c647288c95125108ce0ff8207063209d20fac28f0406044c795814d046607d42938207063209d40ff8e3484eb36046718d9b015620ea119c23304060a3c22b814d024e044c8488f2b0abe0d9c2a582bb082e19bc13a85e308a6421213ac4e50abe330413a8f7521090aee29382070632316c6fa8dd31c1e24c469e428f8406053409381131e560d9c1f784cb0b221694272872f072a0e4421a829b0766088c1038e35063215a437086b7142e11345634233829a128c0898127018e157c03383670a9608cc2728827051e1cbc2b18448851f0534372862e8467044c795814d024e031c2af83670a961b94317872f04662ea456491ef09da395c00a83188467049c063855f0a961cbc5d487348227157c1b3854b07de16441198113029608cc09383ef0b221cbc272814d06ce152c7aa8465221a3b241038735158e241414785270632278c0918dd2851f0fbc2728367024e16442a58f551d92053411982070e5e11947418223002a0a3a119c0c70466080c27884708467031c1f7855f029a139424e85a5192a24141198cef17961cd2119c4ed0465080e252814d824e05342998cec829b049c1b3854b0abe05341e8820323e6435400f86fb23d23ecc141cf7b033d007e00f8094840705341e88127018e157c03383670a9616942cd8593071a1cbc37d81d1218223342fe41d188922fd42b1414d87a2049c03391251e2216942c9872f164606a2093c1d1029a080c1e78126829b019c1b384e50cde00e40d4412780ce07540e88127007a14dc2af814c824f07447f480c703aa080c1e890910766423c87281cb00ce0d9c0938395010600e40498015063217b475c8a04824f07542d2812684f3129447a420380ce0d9c8f985a5083223347888b2d035107be103828e83a3075c0ec80230a6e07542af819b00ce05361b3854b1b29031e0a6817303de031c01c81728313062479c8ac6818f05340ea80c704f2080c1418173007a3c4477e83b30236075415d81891d36074215dc96d17661cd2154c31509910a0e06384e300ce44040d4427989c61614033920b1b6a44041c240c789c6161413c80c7070a482a063cf2b018e) (ReplayFast.packedGroup 6 0x1ccc2da875480131b842a08f82800300040448771187a181c32e90230e65000639187ad011203e4000877100121e6c02880550e8e1d542a380d4801f022c57740098012000408c832b0ee21e843a3805700a201540cb862b0d063b443c0400980021d1c3b5805300aa1d5480b873280030024000805300ae01240fa40098002108c0008009049a003c20d806300a6014402a806f1a1e03a40bc90530316023c8c88edb20a9023e14c90fa80df002403782351ea101be22880bf001209342a48e4b00c61c3c12b84b8801f018c7e5400983de000600083f50092030c1fb805300aa014468781750012302c06183f720f60c5a004cc0b0a92018c1868049001248242ab90f31ffe28dc338806f07ae3eda004c24d181626cc7ae81a880030004007805700aa1e9c3ca87aa80031e84000878100a601441ac8d1280031e840cc8bfb03be0fec028805700aa34740bb840f0a9217dc27180c101a2000400183851a4634dc63780091a6600f430f8be71a02115c69a8c1906d6059468d84691a750026004805700a2023c69c856f1a55077e4fc831309c603042c38051133205dc8c184c11a0a077c82a81f91a4234b427e8d2e83eb1dac3cc878f18661aa432686250ea907be02980570f421e643c08f25009219f4628878e83331e043d5805700a23b4433e868d1e12135c0298055096208bc3b540d5832e136473440898112035406dc3d5005d03563d2832f01b61ea40448f310d9a1b2c32681990e8a035410187670f16162422e41999e621b3431684cf0e62014402a819881b71d4c0fa874500a2015419780db04861d9c31286490c2207ba06dc1f50e8a08442c280db0e4202242d8805300ae01442d58ddd08221e5c3c58c330d3e3a4a108c05100aa152c3a9878b0f4a080c315877883eb036c04485b100a201541248b6309c61e2c101864b01aa1d9c0bc81f516ce3a5a0fac72100a6015c028879718661aa430481f48407036c390805300a2181c0face930ea507ce27181791331036e07d808881ab18943a9408981aa036c3d681f3011200bc1e8878e83a30f5c0174089805e0ecc029805718663b8c35286c103a21fd4044871303ea1d2c2198a131e621d420fac02f0766015c029868f053e0f5c3a441d180ae014c61986a90c9a1a8c349802f07661a3c77185af0a923e9404686250e061c0472581d083e700bc1d985af0a9201443a7870907a20f5c3c18775065e022c0f9876103e21d640fa83530efa39e438d41f580ae01440fa41f38c8e189206dc0d50f3e1e4401783b307a22814577870b01163b8a06ac7ad01aa036c2d7854903e60cbc431870083e7090c2d7832f096647ec20687f50e0e00bc1d9805300a2023474986030d260e0c0e8c3d70bd61c1206ac0db03e200bc1d985af0a92014c02881d1065e12cc431840d03e60f5c101808901aa180c755869323ae0dfc28e81e50e920a7c3a5420380ae014438987150e2e022c0fac355053e0e0c8c0832c83e7014c0288a050eb6181438e41d181b607c401785af0a920f44028874d0eae0cbc1a988630e31036e3b5802f0b5e1524029805103e60cbc43181d1140a1c4c1eb87f50e92022401f8f4101b50746029805100aa1894324864b0d02181c749871d1e4a1e1426c81d083e700bc0f983d115dd07ce01781f30c4a19243408f2507a21894784858300a601543bd878508fa217426c874083e700bc1e8874c83df1de43d241d18e2e2174388416b8ac20b1c0da807103de136c0a882c703a208740f9897512be26042a8848d0aca1b9c2e2886f0a12071c0b541f383e607be0a881d1043a07bc4bf895b130a47642a883c10aca1ba4358886f085d07be0da82c70ac201c20dac1d1043a07bc5778a01036a2abc115848d097507be0e88bf103ea0edc24682a303dd07d60e8821d03e62ab451483c11cc61b8451489e70646241a0f9c1f3091a08b20f9c1d117e107be26a8e7283c339840f987e50d9d07460e881e1036b06d4523860b147106d646081ef09b605440da8997090e33a44a98cb11ebd06d626d82a5036907be502860b13ed07860e884db0146054400d8dd51f8e0a6c3ae89b083a3135410e81e0836b121c40b41a78ac201720a8c151030a06fa0a8ce9b09ba2c1a0a6cd611b2202ac65a412d89b22552089c5470bd901c60388033018a0d9c76d811307163edc0a6411380360432038cf2b01fe006e20c80710036019c074407180920314089821f00e1044e096852b02a202440894071818a00cc024807116ea4234403849d1449044e062806706ce152c2ad8c370226077a0a8c12d00e2012406280f7044204a441d826314ae3b6c70d414d96ea127417a412d86ce01c4048801b018a03dc03388370a624642038c3cd0092019c20c854b00e206d4093c0f70b6501c6024803300e20e2c06280f7044225b45684071818a00cc024838b02520b1c563821f04f1012620c80c506ce0f442ab8cf921a9006e06f80f70832435479580c5182200cc0338221025a04a400d8049024e0c64038883a824f019c1b384e5041e0e5a024c0c50252106486a806714ae01242728ee51ea10126062826308324354110836723de03440198185057a43fc6948903188a271c0248cbe8037106486a81290442099c00d865316e9006e20c8c111e5643541b391ef053608840948fd7104e2b94295801b052a)) (q (ReplayFast.packedGroup 6 0x22640a28832834b069416385612146081c252823300360f820d2c0fb030f06041638e9b149e22640e685510b723b020c0c2c7118a158425282b50932158410f85070fe905de2ac857482cf25b415a415b87be21d20a1c48b00c6071c7f0414189aa2fca09cc5710c5d04ae1e182b482430d5c15a410385460ad207ec41102ee449204fc001050d02660b7820280c7048c6a0404d8242059a014ce9b005207ac2a880a30aca1b8431a88991f7a20ca014c1eb01462832009caef0f762812000c0010a92027c22b801300c603f459d8bed179a3bbc77385cb00520b3447d84a5182900a62a58bf7009a2ee401280291e3202645c240fd8026167c2d181a501f9018e00980010b46167c0d28138802700042a4812b025e042c0c28133007a004c0318c0f179a2da4603815b17f230540818c0880c7004c095810b026600f4097818500021524031816502b22f8c5b28bd917d22fe40818bdc80c704ac009810b026600f40978185000215245a58b39164e2d140ad8140802704ac0858133007a00e4012812f030a027c00085490026018c5a58b27168a140c0a0cbf916a2040c5a340638b3e16841a084570a92152c0a08be316e630e45c783f9059a050c18481eb01a20be4031414188ae05045ec836b1869050622b84bd0b96173433485d904122fe45b64013981e2cec5b48c07002612f2095c30d01fb000409c85a30b3e04ac5a5850301fa2d42095c0010272168c2cf812b17c6140c5f480fd835203f2095c09f0a92000409c812b0056115c90d8ee70b96491c47d828e8257115c0008b35176a04ac5e041398272050459a8159176905060af8e0282732cec5dc8155179903f604f84570a92129416680fd08f20004635813916762ee45e6814117ee0fcc2a885cb1a3e3b9c807413988ae06fc59a8bb502570dac5df40fd80022d2c5f18c0f17820564134921a813f00042a4849f127a2d4460a8c5917d206b40ac84fd18c60aec166809f09de313c07e8bc3074a2fdc0f585d3184e18c413581c9030a08a207ec12f030a2ddc7fe8ec714b5027e2a4893d093e316460a815909fa318c28085a10b46165c2a5859f17fa027c08380fd023604ac59089390dea1afc31e813903d62e74014866108c104e62a488c7182a309c1358b430bf104ae2a4849f127a2ff404f84ed094e1b3c2e08f0f05c503f604f8c150b4615242cf8bc3034204ac1f983a500ba07ac16340018b4615242cf81390002127c49e8f7d16a2305462c809f03022f0c0d0815f07e622c445784fd01f906062d1859f0349027e0c2812f182a2f0c0c38bfc8003027c0c082cb03020a3c00081b1013d0a3e2a482cd094a44220d8c12f08ae06c42348c59188e2f0c0af90aa8363152402e826b025e115c0d884fd178e057c0158c19189106c662e8bc10362057c01582ef0ba618c41478b7285972d442348b5509fa2d2a000c09f030200046218c4708d213f462440018302168c2cf800108d2442415a82cb05fd00060c2809f08ae1494290854908de1294166831300020c5461f82090cd617645fc8b78862b13f404f40018a92317461c81b10002307c10f81fb03fe30b40788b9e8627168c2cf82cb859606a204fc18118123054607809f061b2ee42d1859f035206fa04fc549059604bc6038b69030a027a0c0c30d1676303c17982b508f2115c60482ff05e60b2c5dc8ce1068a0602186c479061a140c62182e1056a0bfc16585a30a92167c5e08b730352063455483f2861b140c5a542f586f64022177c15f0099056e0ae815b167506960d2812e828705640d68143248d0bae74d8a4f037e0b8e4a98a0c858713ac58d42bd9c9e2c4a15dd109056908a62a4812f0a96087c59f8bbd000e0fcc11480b302aa0b1c48c8f9911890ad648285cf13c909fe13f8c4085531804256429988720c82149c9dd14090a3e0c681c8850705443708635025a2d0c56c422b940a29f4115906e836b06d439342798b161c9426c899084eb135411e426782de1dca12fc6410d65096e2a0908f0d65094e58f890484870bac50241ab825e06aa11ec5410479032e00a811b0c6a150435986171686032a11ec52f02a108d67a28f2b214508ce2b08e7c845f05446cb400980120542116c5412401085626c85d4822f1cf47df811684233ae428e8cf0825b1354096420382a21b842a081f58d661604044415184060544657829b1e56020c0628e9b0be6144428681f5135a425435f863d018a07944ac41f584060544657829b1e56020c2f985110a16143474d81f5141a136456541f589b23ae20a8c203018a07d410180c51d3615a41e287e102a220ca101ce9b0ad2080c1df87cf02de3ca48b887f4840727dc57a85f30a161af449041f5961a05444d241ef92ce0a8c4a48803077a47e43ce41df8a963a1c72d8eb30725066647488e502a2228a000c00106a1065e0008ef283170e644be81c7116d05de7f4801e82eb03141f041378aba13c423741178d7a048c8be40d58246094a060d023091613540918f810cad02260448b00817f41cc047c08b11e102264fe892b0d7a144c28b85bc80df01bc0ac81651bed01be4bd8e1080cb0b3476b40638fe6231a030c4fb0c29015e20d84e10b0a0c44753837700c20abc30f854d15620dd408b806480ab2d0c4014053810604da028c5450b1901264f5886500b2255a000c0010f4e) (ReplayFast.packedGroup 6 0x1bc06584e1039605443708635087e16142b08ab300ba0c4418d8203025a0a0c0f288df011a2162065c06f082602640ec81d70a7a0f34082406f8132072c0a886e10c6a01040a280cb013205ec06280370ac20b742b084a51d3601042b081751c7233940fb806e82f7075474d803717be2bb40b7c0371c42099a0a2c037135a454450640cb823a002404c81d903ae075429e81510dc218d42ae8585006e08ac71080cb028a149c08d826f026600f48f7816f168629a453783b71b5905be37486b1006e27cc4f483b72459051604c81d5006e05443708e210196002427185850ac215042d986b3241605ba04cc009087e09ac2c29029013104a63de81e8823b158408e805c817b007443340a397be00fa004c00902a21b8401b86bb1635002600480a1806e00a2004c0f70011014e293811b05c500262b0805d014204a401b804100a6022458d84cd0011014e09481510dd6197c37086450c6a00dc5518a0d0c86014c1288d6d1505028609481510dc200dc751825a80c7031402e4041927600de01b81f50036028c0508037890e010405e8037014607d446082c700c605ec0a281b704ae274c0448567100906de05e8063006e0b1c0bd8a1d041e23b20bdc4d5017a00dc05181f51182138c12684a700c6061451885510aca1b8436f86eb0d6e191431f865f02f629b40f0881322c905ee518855104ae36ac0444041817a06da01bce9b006e01040bd821d006e05443708e9b00c613545368b1503ea32c41c3417b806e018c0bd8e5900c6423c11e417b82a21b8435b8e9b0cee1434289817a843b160c13a417b82a21b84152901302f500de01b81b780c62b4a01bc063043a08b414281d5006e02243fe826a806f0874116828503aa08940a886e10d8a1a8435b8e9b03ea0614144878d15f210e47f38305064a00dc14e8169036e08fc1b2914e85130874116828502a21b8435b8e9b207e2be2142c1f303e908b626a81510dc215047af86b2843b018c216418783f6420459940a1818a07d2031c0a1043a05443708063045a046c091818703ea1394377422d843a05443708e9b070e1c92031c21d01420544370806304f61c920b5c413061e0aaa050c21d02a21b8c0fa856105120a1405084d5045a022403385b3052d028626a8289043a02845ff816a82e30edc0b84285843a0a241428151068e1b82144c21d02a2284c2bf87d68143054437081f501420a2404443478c1e27421a2c24b08360c820fac1a7058e054437086b71d3607d4414903e83eb13540fa834508fe22ca1a2c4d5034e0b1c74d81510dc21adc1a28455053604741a38ea701110d1e0d382c709aa00221a2c1a7058e13540fa81510dc215043ef80751aea47e2191c3ff011107d619184e9034e0b1c74d81510dc2319426e86b70a820474414864f089e10d43a181f48647069c16381510dce171474d89930dc23194464420f83d60b1c0518561041e07ac46084a7058e1544247856100ba15940c286e10dbe1bac35b86450c7e197c1918347068a046c37a81e113b50d160f588c1058e0d1c2a8848f0aca1b8432284e322ca276a191c323090e143a191c5510aca1b8447589d106462a0a1a0c9a7140e065449a429f853e0ad2171c2e3149d0646538900913e9063e0c7906d2255063e0c880dd0c06181c0c7425781ee0fd2107c24d00b903262a883b715ea00cc06441a980ce139410781a904ae3c64387422989ca104c114433f8c32022219dc5470da90bf61f387ae84bb097417e82b480a72d0c789811b00a500060008e5a8667000433d40ed800203b2198c0010bed09be000826e865f00046ee432d80022daa195c00116fd0c860008b4e863b0004364431b8002198a18ac00106750a5e0008296862700044f0430d8002392a184c0011a2d0be60008dfa85df00047ab42cb800211b215dc00123d10a8e0008e7a851f00045eb428780023e5a135c0011db909a60008a6084bf00047bc423780023b6211ac0011d3908ce000908484530004748420980023dea0e4c0010df506c60008e86835b00042d541a5800214fa0ccc1f70b6d01860cc88c71272250445a84391e2618e430881cf024a018479b41879d021c920c0c70d11bd05ae0a886e10a82097a09dc0010abe407c29f40ef881a022201fc0ef00ae087415c803f027605ac15a848d014604a42a089710ad21b843718645030228e44fb8ad3240e2cc426d9201132e046c04484e3049a0fd48b28a72830318d48208a31103a417c4f640ef80ae08740b582b5091a028c00d8caf131a03ba09dc05702d60ad401f856102760ad402b803f152a0eec0a2848d043a15f454941458aa2288209dc221043a04ec1e68ec91f72156c403413b878e202203dc00121fe18a202bc057007e069a02bc057005300a452740578036015c506403f830200fc1638057949e20cc7cc8af4807f06041638561056a00fc1e382350ff6020c09d84fe807f00fc163818120e23e4201fc2b5058e061c01f90a310420b1c21e89ac807f0b1c0c082b50752428c4a786e90d62015c5b087fb007e28fa02bc2c70752428c4a786e10816061c0c0808300ae069412580e9018638748378a8280af020c1d482c7030e060402b823700f621ac74d8ea31f91015e0c08187058e020c6c2829b0752428c0a2805722ba409a0d2c369081600543bf85ba830f06940c34145949e)))) (q (q (q (ReplayFast.packedGroup 6 0x9240978dd281f300d402e4085868e43a201ac0f9010a05ac0a2825b0a8600d4093830f01ee16cc19881e105c6006c192823d0805049e04281450b02049c037816b060a096c2c0816b0a861b0c00d823c824f00d412d808502d6136c12384e302f23be40e582670236068201ac085006a030c0938179087e138c2648d5d03360a9a093c0c3016a021412d806f003605ac096823d03b50216093830c806b091c1bb80c3061e00d40b5830d01d216cc13e801b04760774688403586ee0c3c061825704b60c7c1b981f300de02141ba81bb060600d411e437786ee07cc037437784ae051412d824706ee05ac27283db007e1a5400d812d1f4a09621bbc30506eb129c12d8257086e0dcc042893d1d750dce1ac814486d30da471640dd887201044b1803e80b33b0c02c80dc859b0c441664059823a016409443718e3e20421b7d07101f6036c101413984060bf401785e3065e04e2195c32b09cd0db60238c9a86d7070c04381b4831b34b4700818d1b950da671983e51b510d9633c82d916050d8e00188a700910c2e2a1830a86c3096c091803e806b00d4192435b88f224f48e4855906b623642458a4886b7121423d88d686af38d466682f121150d5616d8e3485ef157c01442cd85c60c8a0edc36103b5012e166804a858b0b3416242c9859a0b2215ac2f705690b3e16782b485b30b6415a42d785ae0ad216ac2d505690b6e16d82b485bf0b7c15a42e785ce0ad2179c2f305690b8617082b4808f011c15a435389220ad2172c2e505690b4e16982b485db0bb415a4351877a0ad21a6c35b05690bc617882b4868f0ed415a432f892e0ad2194c3e30845033e1f180ce819b0f8c066408988020222192c40501110c6e203808886230c44044431988420222061c0c301110c3e207808885f7102c04442eb88120222171c36f01110b762c38088803f00ec00f418783ee061a163c4d523710b0e7c68422857b155c43642ab8a8613e2150c4d52351041620b8104853b11cc7e3429789aa096a144c48905690a164b5811f11c905c647989d9153a29747c38aa4808b01140b8428385420ad2021c043000d09e61248af680230bec00882b484eb281453e88c31d1109be0e18125039d09ae1aa82b484cf3f7401f41b78dfa06da0c8ca2f05690026004819084b7002458e4061801201820d5c0090355090e0048242809300240244259801220ea12bc0091641092600483f2847f0024452423d8012170a117c0090fb108b6004831884570024542422980122032111c00913bd0876004916a841f002426f420380121efa042c009010907d60048a5683c300247eb41d9801244f20e7c0091315070e00489ea836f002454841b58012220a0d3c00910b5062600489ce82f700244a241758012268a0b8c009148905be0048aaa82d70024574415180122a220a2c009162104b60048afa82530024535411d801225ba065c00914e103260048872818f002444e40b780122442051c00912ad028600488648133002448f407d81164022037c009142601bc7eb86bd163901be004894080af00243bb4041801226da01fc009142900f64d98088806f0b0c15e403586d20222014c58903aa069200ac4130641002601480371c42005401f8009006a01042a08495045e1b8401e80b70d6500f6126841b1a22015c78c8133007a00e4753887e80af13cc4e4403f805200540048585008200dc2b0803f1c42015c24a84d900ba047427080a3063606d202bc037135900fe08e800909c200a401b8e21007e054437086351d3600542c280410ac2150402e831b0d6604b456c8e4104f2417460d87e0807f158402e81510dc218d401f4029806a00a40a78561093e015c020812f043e381202bc00902f2138c4cc8014805300244478075034d005601b802900ae05d4004803702a2031c370863500de005408d812880df002402b80c71d3600d401b8561012e1ef424f8d7100de088c1d9807502dd01be01b87bd012e015c00485850ac2360c6b88aed0452088a02bc1a70082125401a822f0dc218d402b803f807e047202bc041092a00d411786e10c6a00dc50687bd037e07a201fc009008200dc5ef803f00ea051450681cf1505014e0e181c712f100d601b806f05d60024447803700de015c16680090b0a010403e805317be08a45418a4f161a2bd47d786e10d4200d412c808902e23dac05c8898806b1a8434883b7063e129c01b841d19ba022420f817120ee0ca444c80350172199a029c00909c601f41248053065e149c01b806f00ae388421f85850ab60dbc0d2852908f2026420e8a4f15c22c341ac855101923a9204cc43f0ab616141b781a5129a0ec2029c009006e01bc03e843f03120524830847900a501f6037800900fa02840c48149006e01bc6308009087e026481740a180de00242c2856101420a8c07c85b280fb002412c806f006e318403e809989d2010401b8aa31d3602dc282407d8ab6002421f84bf00df032c08e806f0132075406581d903960544370863502d6080c30b81e303ca046c041801500fa093443f416b80de026400480cb039605443708635081205d40f1811b002a05ac1984175806e28320b5c24d03c6046c25c40cb80120264037817502d6032c15a416b89c2112c0b583a0819702640ea80cb02f600dc57a417b9d360eec0b74175806e002404c81d503ae) (ReplayFast.packedGroup 6 0x884031825b009e000403a85c900de161403d80451fd20d5c04a849d040201cc18e407b8052013c12d8001003a01ea03ac02900c6013c12d8001003a01d403dcf2b008b0d34022407580c60074014822100f6013c12d800106ce020c5e5834d00ea0d5c652849c80f700a4027825b000232bc8318083069a01d2031c29b009e0004014810d01f2007411082cf03ea098c70b4045940a01140ba406180022b52027c04f00520004252404f80520074027405998fe36041708d7a806734b46d480d31add000600083cf003a0d9c652802900662f7c107825704b6127c49e84370052096c2a18249025e113c5e28e8a80030f3c78282fb0b52164c1b38f1100662f7c014801d0342068c2ad9049074e3044000833300f20cd421f821f049201bc12f8dc9060a02da01dcdc105e23262014c03b005101261a6812115ad00ee2ab83d1003a09b2014c3d1005e007410c84d0803f387c66382d51c49007600f8411003a0f440178240803b031402e8049003a0d9c00f8593018a105c20c855f03620824107825b05f6221c06680290075012600f8417018a083c84885930abe0d9c024811b0002077c7598efd0766096420c80c505f6160420b84110dee0d8c358836b00c2090a024c01f082e031410784192122096c17d858100b202d437b803b0c0e096406c80d7010e0122030c26b085d00ee20c80c5082e00ea02cc01f082e0314107841904b6016401dc0a10076069a02cc0c500530924014403b836a049417d8581007500a600f8417018a083c20c825b05f616042d480290146073c01dc8a70616020c0ca4029841e424412d8581005200ec0ea823b13523a541288169022206da01dc18904b2021c02c8ead217900a610780b91a1a3a24024401f805205ac0309125003e024401d83d1005e020c062836700c611e408e91631d0604d414a861f0892026c3e384ed006e04546e38de10256055c462406380520314031895500c20f4401789d700f623140e091250d8e05ac00f809100760d9c1838093027501ee014806107a200bc03189d7018a255489288c5175e196c2e2816b003e0d9c01d80910136037450989cb01fa35cc741834080c700a40b58061224a007c048803b07a200bc04180c506ce018c04d807b0f8e04ac0978dc480f705ac0309125003e0d9c062803b0122018c04d802907a200bc041807b025e04ac336407b80c6049c2af8367018a01ec0b58061224a007c01d80910136037401483d1005e020c3e3812b1b7a15b409d81ad1d060412095c7c711ee064c142412786ce03140b58061224a007c01d809100c6026c06e802914fe151c1e8802f0106167459e813b1d0612845ef8e1d0f8e229c8dd88f6812714ec741861f0862024c127855f13820314566810589422f7c27340938a76091c06f8e9480530d9c030912507a205ac0498435023a157c0148439003e041406e8a12823b157c23c86ed0ae6163c09d41058126146c0b5808303ca18e4355855f06ce024c21a802908720184892829b02d6031406e915d0fbe1152049c06306ce03140b58061224a0a6c01d801f0122024c04d80dd0eda13540df8af681fb01841b383d101fa0ba419640fd80c244943fa8a0502d6007c1e8855f06ce04ac59281a503ae0adc1498cef1c610376048803b07a2157c062836704aa187c222900d055a0c4c2cc8976813743ec30f8118812705ac030912506ce031414d801f0106037467a84d50126030c07e8479051211ec14e8e81013503f6827844d0f46228a06ec367018a05ac03083d1224a00ec031812f0106157c00f809119ea1f3c04982dd064a3b7c14880dd046e082412a8bdf090613b425080050bbe04ac45640938b02449414d80c506ce13540498479051211ec14e809b8fce22c2049c54309a5018e0b58061224a00ec1e8855f018a0d9c2d686c701fa024403180e5075a14ac808832b0359018e03083d10b5a05ac07e8091224a157c01d836717be3fac15783a10a5608ca030c06100c501d60ba904f1409018604d80c501f6024c6ea81270136024c6ea836700ea05ac06280830abe01842f1807b0492081c2528dcc80c309641408249025e0d1410384a500c2011c653409380ea026c0b58091018a08a4049825b05360414156825500de08ac21c8278820b04140b58075013603ec08e8bfb06ce443c1948324820b05ac04d809101f60e2c12c836717be041411f812b164a08dc372849d069a394a08ec38b06ce3f7a06ec255062d026e062816b00ea007c657825b06ce088c04d87e7007d026e04180a3034e04748ad900903b2083c166831101360b0a03ac07502d603e400f8cae80eb03e41b382f702d6020c0dd80dd174a01d407f41c3869a17b206ec0c50452075412d8c3700de081c06e41bb81f205ac00f862682d743540b5419585363bf4141416b9e560314114825b0abe0d9c75783950512074c14d8195014605d41a681bb02d604742c1895d038619d435682b5245a01ac1378ecf104e0e840d284351595070e35b881918563f9c137825700de209c45e41bb814608bc2178f2f0d5d065601f8367072a0a6c12d8eaf0512049481586bf0c7a078c28b87e68193032404680ca82530d847444085853e021205bc1cf016e070c0ca812883570a9425540f981ee03e2093c22d040e049a0d0c93d093e066e10f81aa82d700d40204127894a)) (q (ReplayFast.packedGroup 6 0x6fc0c58bba8053004c09781bf0316370a006c00d0052214a006c009001a166c03a85e1127e232404685a90b4a24ec67b83ed105101d600988c9011a16a42d2801d126623e41a38075122603bc2c08fa3031e1a6445b863d07f901d61a3829f04d641d43094029803a24cc20d830f122600a426b80848053002420d8913061e00342cd85e1127e06ac49d400d8f9e004c1d9801d12660de447c88c900ea023c00686571741003600483b3003a24cc1bc88c9056201d400683d705cd007649d801d122602542c082eb1d02232401480a2812b002404a801d122624ec26d85ad1192028c20a8331037e02d4141830a816b00242d680951276007448988c90146105419881bf0d4e0aac49f409580120074489893b012a1a9c49f80b50462248205ac01300120254353893f1276007448984db1286150c15484790169025649d801d119202543e740b787aa002200ec93b119200743e740a38146214a05ac28d0531028e04c807d89b60a9413b401d8002248400e841301de24cc2c08140803b004c00e80ff00120004490808b0b5a028427282351f1e23aa00ec4d5003a00242d6831511d6000403e8920803b24cc000892117e61604740827b05c6030c00e40a1802623e409788b71052062c5dd81bc812b244c04a80998002248204ac28309b60ac203ac0bf124101ce577810315de281400783511f3901c60008aef140a2c34081828901ea489a00dc32f09ae006a017c02f15e901be0048013009f1b1c07f4049867e0022017c013152a27dc0608920802700240e880130002208c004802f0026000404c8aef069a01c2017c0090026000404c8919005e0744050402f8012000401782fd0026246426a809900ea16bc186809511c60124744402f801207440048013000201bc04c8aef1232135403a900911c600bc2b883b30b5e0d340508289061a025c5cb8112809301d40008180802701d400985810b060124045804f0106200c125830f018603a2027c0130092000460640498012145c28a80751eda00ba009c0f70012013c03a804901161f3c000836f011a00bc1d980130f6e1ef4152848b0a461ab4916404f80ea0124045804f00e600243e7800106de01d42d780b31d12200c18680b480e7012403a808b0f9e000404a80b4809f000403a808b09aa28f404a87bc8093002403782170146136426a804912c20024265802f00de15c403a83b3096e387407780728093002426a84d7099a132c017806f0ae2013c03a83b3213e02dc25b80ef10360024037802f0ae2013c265909f076601d426684d709aa02dc25b80ef0132002426a890d03a2012205bc00900de085c03a802f076602dc07790191f461a6431e81e90236292c1538a18816f002403782171459028e004802f0766084403a40a1801201bc017857100020ae412983f90512391a024c049001201c6037802f0ae201ea037c00900de16bc15e406f801236dc00080b7014201bc038892080df002407b8075016e03146db80a301423f6c23c8001012e35bc09080c90206031c827883d109601bc42240c9801236dc05b80a301ee000404b8d6f0242028448380c900de2bba064c0f70002025c03a812f0e1a352a063c00900ea00bc1d98103026223aa062c009014202dc6db80f700ea00bc1d9800103e2214c49088dd02063f8a050c009016e0284363892c814300246db834d00ea03dc05b884d0002246404680a081731b1c00440b780ea02dc1a18009016e36dc07b8001012e31e40238832816f000407b80750f7a02dc2898116816f000407b8075016b1af43de40a386de03dc03a8001122d028604b8d6e81370d648c9409981b6002204ac6730011024e29582a280df104c037408986a63f52038c4d502060df4038406f8012000404b806f0cfd01d6004802f07aa0744502834d00e9021e63c82db1ad501d64648009005e1fd40e8804700ea00041d98a0d13ee040c26a82b51e5a19d203ac00903a201d203dc047065e338a03ac289065e2312007c00f140901ce004827f009f00240e8804e80df000409c865080bb0bb41698cda808b011417982e505b2334a022c04519b20b3c66f40519c9a0b54671404f86ca18ba022c2e705b6390a01fc04f1986013c01f8e288083030c8d9400d8116023c006403f85e6389201ac0df01fd006e09089cc8013000401f800900360542004c009052e080c80440098012010401a8051008a0a5c0944045801201d404c4009808a010407d8035052e402453e8009044608441dc82588083006c020817b042a0542028c07501950116028803f0a8e0a5c037805d008a088c2c6863d00e501be08d805d02e601ba038c347020601c2037c29700a204b400d803f0a8a01bc2bf858d0c7a031c8af815080a30a5c0968051008203e40a8803f042a05ea028c21d008a05bc111816d00a101d6045825880e72d0c06481e880e30a243f4406385b62bc46b540618ae22c9424d867905ae2c0a02bc3690d720b6c7138da707ca388a027c04f05c20b64663404f86aa3332022c88f00ae0784037825b0a861b6c3558439007e1cf40bd401b81f2006a014c2e30632030c044401d86220c9200dc01b007e05ec1a1825a8037080c000c0290002081c02280010052007400d8067009e16c43f88060809f00a40278001069a051200ec02900020074252819a808b00a4038801d0052) (ReplayFast.packedGroup 6 0x2ec01f407d806202a400381d5213a11ac076400f800e02ec01f801700fa001c01680d9061a202c129804718f20004007407d800e2f2c0b3406f800e02ec03e803e801f003c03780170116026a03ec0070176128202bc057063501ce3568baa80df277400b4031800e02ec0184013825e230c0098dbc806302e40188a0500de23540e687cf00e624b2037c017017200c4037807d0352202c0238cb502420272039c00100e501f6097807111860db2018c007017600c203bc001057101c609780b301b636f2032c0bb000d016602988b1038a0192003c007014a02f40338059015e01c4018c34d002d001e06b8479000e2844018801d162e071c26a8c01185d001e00380e91eee01f2003c01d188a332400384ed002e039c056813301d6042c08784e30989001e00e800701e601dc22f8dfe81d704bc03ec1bf00f903a67be814f1eee02a47f78058813b242c0e3809c81cf0bc416b8cc280bb267c13a4021869a01c200cc001000700640018ba30032008400b805b00a30144073402180060064010405180ba0142073ccd51c8e0b8471f40219746097200cc01d0002008400180190cc2328c65681531971008600180190041004e009918c801317a400440e5802605c2030c0610011014e009805281bf05dc00440dd8026062a06dc01306b90366009826481af1bb400440d38026226a066c0130855032e53d80088193400400440c7a3920022062ca330011030e3538008817f411400440bd966e002205dc3d7001102d62b98008816315b400440af8b5a0022054c5590011029e2ab8008814b155400440a3802621e2050c013152902760098a8c812b004c547407f8026202203cc013117501b600989d680d7004c4ed406789360022032c01311e5016e2b8800880b315dc004404f80262a8a018c013154d00b62b58008804f15bc004402580262972010cb9b194632e40b08ce300ce002424d8f7d033d00660128009003200b46ed80211c1e0574001801703d615648e4801f004e07f46c980df0062368c2e580eb00da17bc05240279bb638240dc81eb01a2349401880270b96173477385d9211204f402d8dc10202084a018cd25004e21c2016c009004200640358003002e0164012855903ee07fc0fd91c9005a38242b783dd012e039c06f8cfd01a206b46928da3236601946fc8031009d0196684818680b3008400c80031c1e1f3c0b1804f97363702010c0090032000c00b8571093600840128ddb17363df40ff8dc1005a067c059402d9c1a02bc6c940218032000c00e8155000219846e04019803200b401081eb004900b600480010032000c01283d702b21f3c8ca80970cc2034400b81eb02b2374405780e501be362c68a8f0703f2009c43885dd047617346dc85d9237e05f2015c5fb001100860ac802b00ca252a00cc0010032008400e800902ca057c6e98db30936052a010d1950005006633080038012005c02780590ae201ec00180ad0265000e63f807b0216357c0848d59004200646b18079030a013c02c847900022e345c88159005a35dc160831f0006289c36b8ec710e100b60ac802d10e2041c2e5861d1dce27542fa813e80f7358c00e8d4f02be31fa03ccd63025e353c00e80678026071c47b40599b0200746b1816518fd013e004804f1b020c9c6bd82df18fd013e23c80588097004c3e340438026086201cc5bf13e500d600980348067458c00440258026086400bc017004a372c3fa87cf024601ea012c0090086019c004802500863c64097818507ae00cc7198e25015a3a641a7813305c604040858109019e37f4003822503662ec43108efb0592117c2798e368067002402183d70d8e155c012903d1c5a04bc0c280250086308c71280ad06960a2c09982c50202042c08481b10cd637f4003807f1e0206cc68540258086005c3fa87cf009e01e40c2824500f6048c6e58ea10266009401c8cc71a5a00cc02d8ec7009501ee00b883280cf126c2bc404f802e1f3c02780671c0202f40048043093638d478c81611b95019e0048013002e1f3c021804f00f6025403380011fa6166c07f8cc71c02057c0748f5d1b9502560ad8008809f004c00b898f0fa9010e0218e311c4a0b7c6634043802600240278009012a02742b58e1f0002308c021409d9c3e38d41768cc6812b005c66387cf012a38d40b28e0081330cbc3e7409580120004611856b00f2021615182b880f3005c03d4043802e01ec1518370802f005c66380470039005e0048cc7002e07ac60e8c2100f200041eb8579014e38c423c849b1c0202c46968d6f232a3d740a580431b9501e60048cc71b3202bc1eb8e30803f004c07f4017817234b40048c23010a366476d80a900f200042ab8d6f002e02c471883d7051e007a042c01301fe0344611809d04c2037c6d48001232a052400380850072002400091950aae2d6c15d408581d601b40558e011b9606342f386f30bb6175c77a860d0be20294394821b017501ee009835d1c01006e00e8071069a0024009807b0ae2308460e8cc7008e006a03dc013065e01ec62d8c570037202400d881c80fb004c0c58dbc8077004c09781bf031600ec014401d81320036464800d003a021449d84d500fa09dc489829b2061021646480a1127500764298085003a24cc464893b09aa2fcc3e7408580261604740827b0186079c03ac013025e))) (q (q (ReplayFast.packedGroup 6 0x26004801c802b12840014009941a000c00c800900ce01d40df82ab1421002600d810300d6006400b8003001211e401481bf12b20a8417880148037000400c84d5025e01ac00b85430fda2eec8a040198036000c00c806700d6284461586bf0d6e197c36882c709d213ac509864304a239d444989d080370004001800713ee0a944f6801b0b02160c077830913a1006e2df806a8033000400c810313ed00663fa800109aa27dc0018007001211e4023835100322c940428cd6803300044fb8097181a2e4c3f4401586a6022430d804c8023019c0014005800600142504003800600440d480188007000c3fa883300ea188a008c00300fe000c3e78eeb0fea00cc41983390285002e00a801e800700040058003011600ba005c02d000227dc005801100d5002e2a28019001609440ea8247047201042c0801d00d6006c0bc895909b2432a00dc01d00d6071c5098005142213b424284eb1c290066019801e802300744e885830b7e2832005c033003e002c000895913ee01ac00e84d90a8a01d4865400b800200cc50289f700d600741dc81c700160d640d489ec8007004450680010006109400e848b000a00640088a1113ee01ac1dc81c70f8227b400f803f1acd000e00080050006006400880a7140a28444fb80af018e0d4404f87c113d9000e00880a70006031c00d802301760082011c001140a0ee445f8f5f0071008600284f30bbd006e0008011014e031c50280a100f20ee400d80bb1b0633943308d071c21006e03c848b00d900660008011141a27dc00180190002004415f84d5140a0ee44ac806b038a09cc32b8e492281000e0198001002228141a680028033029c063401397e6023c0394011802200cc000801d038e0d0c139865715ea023c1dc8b0c802300741a1804e801b084428a85171f3d002e138842e800f02c4003400980b6001a002c001000e0024002806700b60ae412e4009800a002c00e800700320044000800500ce016c04b800d00261ec401880088027004400c84130026139406680be8033004400f4013800e001403380b100b6007c04f803a8023001c00280b10546019c02d803a801701840034005800e00440288005004e006c015801f061e106c20c83b300410016003801100a2006c00f83b3014a00b400585a719fa091c0708075003207fc00284c70d16457429c844101022eb401180130cde0cf415f81ed15ba0172009c0770025008e003802700550016003801100a2006c005802d003e091c67e81990032165416583670b4e110c0be8be1060607fc06c8027002600ac14d805d025e0ecc00282e3003a265c02983eb00ae089c347400b800e00b40088027001606b42c28533026d002e003802d014a16440058ff303ee0724009c2ff0025002e0058019803604bc021400b800e00b40fb81fb0036014400f800b023208e421f84b50d15002e003802d028e07fc265801100a2007c00d83b30016008c00082bf025e01d402e80450db23f44755841d007a349c06e81bf19323624055804a80170004003801b005a07fc265801100a20ecc15f800b00ea01747e8841d1e3e0294821400b800e00441d98027003600b400c8035057e07dc2c884cb08d60b2c1af8137064201d40228f8505360bfc0054045814201248a04035899600d41af82bf00c900d600381f70b2204bc05281a500aa10fc17f82b309cd006600381f703f60044028801b003e0ecc0418035003246cc0318c9705fe0112032c0750d6633c432b80a1009209ca031c00703fe164426580a5012209a415f843f21ca01747e8841d20b1010e64a801c8037001c0088051003e010c01382f90056006a021c001000e0044028801f004e024c00380510086007c12680a500c614ac2f2819908860bbc0bf8183033d018e00880bb0025001600280e30131015e0f7896a80ab01ec02a82d905e631f202acc8305b635f2029c001057e014c51e82d11f4e038c4ac40538b02070a010c581057e387402980210bd9014e57790e90016349a028c0b70021012e02a87f4807f19846884011860200fc05280b5015e007c0d4800105720042024cf69014100fe180803a8063011c6408c7706a2034a016c043000d005e0e281c7113d00560168097170e00bc15f80311a9202bc13986570c6a1a4458a81e909961d9430b8015002e06741888fb480632e1c08d82730cbe163426583ee805b025c5c3802f04e6195c3488b15099638740248017a2360a6c73f400d812e303400681c5170e00bc26c8b1520d5003603f801f0142003404b8c0d00d6061408f81e90c721aac00b80c3025e352402990970095005e0f4863b0d2e02841a88fa30091004e003825d00b60114028400fa11e0cc470e40078172001a005c37102060a7c3e24007803e003c037801300ca005c01885e3001608140038465007d001e01880ed000d002e01880a9001611da00bc065002e00b440581a900e100b60038065001e004c00b803103d6059c5e58087029a271c03181af199e32241a4806901e2065a009c06f0062005c016859d049a037c033834d002500b600780310152001c016807d041608347b280c5073e075c05d816700ae203c5f290cc80fb01bc0038469013500b603780310bc6003c03e80a9000e0274016806708c611a4143820b1eca059c067839f101e000419181ad066e064204ec0070137) (ReplayFast.packedGroup 3 0x3c081806700160024051808d0685003e00080070012013c091800308f2135400680a100161ee422a86bf0c7a00140338025062a3c34051400d8002013c001847901420034081800924520072006c001000611e4050800b0012019c00e80d50129002e00b804f0002002400b801b00162bd4586808b07720034047858b0cae004a005c02d0016002400e8019002e226400381eb08ae10540648ea3002a0d6c2768037003e003c19d401f800e12a4151401b802e20ca005c001003a071c068802f001202340054019802e26b400080dd003a005c004811f10662bd4027808b18be07a2003c0070005005e004805f0039)) (q (ReplayFast.packedGroup 1 0x24060801d0002001c0018479009e135400680a100160024091800f0206019c009841b062a00940728331025e016417a80ca80270004001804f0142) (ReplayFast.packedGroup 0 0xa00440058b17003a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25654 : (runProg 6 (evenMask 217) (s25654,get4 s25654 0) p25654).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h56 h63 h64 h72 h76 h80 h84 h90 h99 h107 h114 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u69 := (R u72 (R u71 Z318 71) 72)
  have u67 := (R u72 (R u71 Z319 71) 72)
  have u79 := (R u72 (R u71 Z320 71) 72)
  have u87 := (R u72 (R u71 Z321 71) 72)
  have u103 := (R u72 (R u71 Z322 71) 72)
  have u8 := (R u72 Z334 72)
  have u70 := (R u80 (R u72 (R u71 Z362 71) 72) 80)
  have u68 := (R u80 (R u72 (R u71 Z365 71) 72) 80)
  have u88 := (R u80 (R u72 (R u71 Z368 71) 72) 80)
  have u104 := (R u80 (R u72 (R u71 Z369 71) 72) 80)
  have u16 := (R u80 Z758 80)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s25654 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4816 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1376,(R Z5399 u90 90),Z1376,Z1376⟩,⟨Z2344,(R (R Z6495 u28 28) u88 88),Z2344,Z2344⟩,⟨Z3452,(R (R (R Z7692 u28 28) u88 88) u104 104),Z3452,Z3452⟩⟩,⟨⟨Z436,(R Z5006 u114 114),Z436,Z436⟩,⟨(R u80 Z1651 80),(R Z5575 u114 114),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u56 Z2671 56),(R Z6744 u68 68),(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3675⟩,⟨⟨Z811,(R Z5133 u84 84),Z811,Z811⟩,⟨(R (R (R Z1869 u68 68) u99 99) u104 104),(R (R (R Z5827 u63 63) u114 114) u127 127),(R (R (R Z1869 u68 68) u99 99) u104 104),(R (R (R Z1869 u68 68) u99 99) u104 104)⟩,⟨(R u56 Z2894 56),(R Z6898 u70 70),(R u56 Z2894 56),(R u56 Z2894 56)⟩,(R Z3975 u76 76)⟩,⟨⟨(R (R Z1073 u69 69) u87 87),Z5251,(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R Z2161 u46 46),Z6114,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7165 u104 104),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R (R Z4551 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4866 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5442 u63 63) u127 127),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u107 Z2428 107),(R (R Z6551 u28 28) u104 104),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3521,(R Z7746 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z514,(R Z5058 u84 84),Z514,Z514⟩,⟨Z1724,(R Z5641 u114 114),Z1724,Z1724⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),(R Z6800 u68 68),(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩,Z3735⟩,⟨⟨Z877,(R (R (R Z5156 u63 63) u84 84) u127 127),Z877,Z877⟩,⟨Z1925,(R (R Z5868 u63 63) u127 127),Z1925,Z1925⟩,⟨(R u121 Z2949 121),(R (R (R Z6982 u28 28) u70 70) u88 88),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4115⟩,⟨⟨(R Z1124 u88 88),Z5294,(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R u107 Z2225 107),Z6247,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u126 Z3205 126),(R Z7322 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R (R Z4671 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4906 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1499,Z5489,Z1499,Z1499⟩,⟨(R u121 Z2547 121),(R Z6632 u99 99),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3574,(R Z7799 u99 99),Z3574,Z3574⟩⟩,⟨⟨Z632,(R (R Z5080 u84 84) u90 90),Z632,Z632⟩,⟨(R Z1763 u114 114),Z5691,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2764,(R (R Z6840 u28 28) u68 68),Z2764,Z2764⟩,Z3789⟩,⟨⟨Z941,(R Z5188 u84 84),Z941,Z941⟩,⟨(R (R Z1976 u70 70) u104 104),(R (R Z5991 u28 28) u68 68),(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7044,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4231 u114 114)⟩,⟨⟨Z1193,(R (R Z5321 u90 90) u114 114),Z1193,Z1193⟩,⟨Z2259,(R Z6382 u104 104),Z2259,Z2259⟩,⟨Z3326,(R (R Z7517 u88 88) u104 104),Z3326,Z3326⟩,(R (R (R Z4750 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u7 Z308 7),(R Z4944 u90 90),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1600 u79 79) u87 87),Z5519,(R (R Z1600 u79 79) u87 87),(R (R Z1600 u79 79) u87 87)⟩,⟨Z2635,Z6708,Z2635,Z2635⟩,Z3620⟩,⟨⟨(R u80 Z681 80),(R Z5104 u84 84),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨Z1828,(R (R (R Z5742 u63 63) u114 114) u127 127),Z1828,Z1828⟩,⟨(R u126 Z2806 126),(R (R Z6874 u68 68) u104 104),(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3859⟩,⟨⟨Z983,(R Z5216 u114 114),Z983,Z983⟩,⟨(R u57 Z2089 57),(R Z6039 u70 70),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3071,(R (R Z7118 u28 28) u88 88),Z3071,Z3071⟩,Z4391⟩,⟨⟨Z1296,(R Z5356 u90 90),Z1296,Z1296⟩,⟨(R Z2294 u76 76),Z6428,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3382,(R Z7587 u88 88),Z3382,Z3382⟩,(R (R (R Z4783 u63 63) u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4837 u63 63) u76 76) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1386,(R (R Z5404 u90 90) u114 114),Z1386,Z1386⟩,⟨(R u126 Z2377 126),(R (R Z6506 u88 88) u99 99),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3458,(R (R Z7700 u88 88) u104 104),Z3458,Z3458⟩⟩,⟨⟨Z453,Z5019,Z453,Z453⟩,⟨(R u1 Z1666 1),(R (R Z5586 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u56 Z2678 56),(R (R Z6754 u28 28) u68 68),(R u56 Z2678 56),(R u56 Z2678 56)⟩,Z3690⟩,⟨⟨(R u65 Z840 65),(R Z5140 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1893,(R Z5838 u114 114),Z1893,Z1893⟩,⟨(R (R u56 Z2904 56) u64 64),(R Z6905 u70 70),(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩,(R Z4019 u76 76)⟩,⟨⟨Z1079,Z5264,Z1079,Z1079⟩,⟨Z2175,Z6139,Z2175,Z2175⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7204 u88 88),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,Z4575⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4882 u63 63) u76 76) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1461,Z5454,Z1461,Z1461⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6563 u28 28),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3531,(R (R Z7752 u28 28) u99 99),Z3531,Z3531⟩⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R Z5063 u84 84),(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨Z1735,(R (R Z5649 u63 63) u127 127),Z1735,Z1735⟩,⟨Z2723,(R (R Z6807 u68 68) u88 88),Z2723,Z2723⟩,Z3741⟩,⟨⟨Z885,(R Z5170 u84 84),Z885,Z885⟩,⟨Z1940,(R Z5958 u68 68),Z1940,Z1940⟩,⟨(R u121 Z2953 121),(R (R Z6992 u28 28) u70 70),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4147 u84 84)⟩,⟨⟨(R (R Z1128 u70 70) u88 88),(R Z5299 u114 114),(R (R Z1128 u70 70) u88 88),(R (R Z1128 u70 70) u88 88)⟩,⟨(R u107 (R Z2237 u99 99) 107),Z6260,(R u107 (R Z2237 u99 99) 107),(R u107 (R Z2237 u99 99) 107)⟩,⟨(R u126 Z3209 126),(R (R Z7357 u28 28) u104 104),(R u126 Z3209 126),(R u126 Z3209 126)⟩,Z4715⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4913 u84 84),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u126 Z1541 126),(R Z5494 u114 114),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2556 u114 114),(R Z6650 u99 99),(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3594,Z7813,Z3594,Z3594⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R Z1790 u43 43),Z5700,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2770,(R (R Z6844 u28 28) u68 68),Z2770,Z2770⟩,Z3806⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R Z5194 u90 90),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨(R u7 Z1987 7),(R (R Z6004 u68 68) u99 99),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7084 u88 88),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4267 u90 90)⟩,⟨⟨(R Z1203 u8 8),(R Z5332 u90 90),(R Z1203 u8 8),(R Z1203 u8 8)⟩,⟨(R Z2263 u43 43),Z6400,(R Z2263 u43 43),(R Z2263 u43 43)⟩,⟨Z3341,(R Z7525 u28 28),Z3341,Z3341⟩,(R (R Z4758 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z389 1),Z4959,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),(R Z5536 u114 114),(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,⟨Z2646,(R (R Z6718 u68 68) u70 70),Z2646,Z2646⟩,Z3642⟩,⟨⟨(R Z703 u70 70),(R Z5113 u84 84),(R Z703 u70 70),(R Z703 u70 70)⟩,⟨Z1832,(R (R Z5752 u63 63) u127 127),Z1832,Z1832⟩,⟨Z2825,(R Z6885 u70 70),Z2825,Z2825⟩,Z3863⟩,⟨⟨Z1023,Z5227,Z1023,Z1023⟩,⟨(R u121 Z2115 121),(R (R Z6058 u70 70) u88 88),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7128 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,(R (R Z4417 u63 63) u127 127)⟩,⟨⟨(R (R Z1314 u28 28) u30 30),(R (R Z5367 u90 90) u114 114),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2318 u46 46),Z6442,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3388,(R Z7591 u28 28),Z3388,Z3388⟩,(R (R Z4789 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4843 u76 76) u114 114),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1391,(R (R (R Z5411 u63 63) u90 90) u127 127),Z1391,Z1391⟩,⟨(R u126 Z2386 126),(R (R Z6516 u88 88) u104 104),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3498,(R Z7728 u88 88),Z3498,Z3498⟩⟩,⟨⟨Z473,(R Z5036 u114 114),Z473,Z473⟩,⟨(R u65 Z1692 65),Z5606,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2682,(R (R Z6768 u68 68) u88 88),Z2682,Z2682⟩,Z3708⟩,⟨⟨(R u65 Z849 65),(R Z5146 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1905,(R (R Z5852 u63 63) u127 127),Z1905,Z1905⟩,⟨(R u57 Z2941 57),(R Z6926 u70 70),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4055⟩,⟨⟨Z1092,(R Z5271 u114 114),Z1092,Z1092⟩,⟨Z2185,(R Z6151 u104 104),Z2185,Z2185⟩,⟨(R u126 Z3197 126),(R (R Z7238 u28 28) u88 88),(R u126 Z3197 126),(R u126 Z3197 126)⟩,Z4623⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4892 u76 76) u114 114),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1476,(R (R Z5463 u63 63) u127 127),Z1476,Z1476⟩,⟨(R u80 Z2487 80),Z6594,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3550,(R (R Z7759 u28 28) u104 104),Z3550,Z3550⟩⟩,⟨⟨Z561,(R Z5068 u84 84),Z561,Z561⟩,⟨Z1749,(R Z5657 u114 114),Z1749,Z1749⟩,⟨Z2744,(R Z6816 u68 68),Z2744,Z2744⟩,Z3762⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R Z5176 u84 84),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R Z1949 u46 46),(R Z5966 u68 68),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2957 121),(R Z7005 u70 70),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4183 u84 84)⟩,⟨⟨(R u7 Z1139 7),(R (R Z5306 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u107 (R Z2241 u99 99) 107),Z6288,(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨(R u126 Z3306 126),(R Z7491 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩,(R Z4734 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4919 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1553,Z5499,Z1553,Z1553⟩,⟨Z2584,Z6672,Z2584,Z2584⟩,⟨Z3610,(R Z7835 u104 104),Z3610,Z3610⟩⟩,⟨⟨Z652,(R Z5092 u84 84),Z652,Z652⟩,⟨Z1820,(R (R Z5707 u63 63) u127 127),Z1820,Z1820⟩,⟨(R u62 Z2780 62),(R Z6854 u68 68),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3827⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R Z5200 u90 90),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u7 Z1996 7),(R Z6022 u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3022 57),Z7091,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4291 u90 90) u114 114)⟩,⟨⟨(R u57 Z1245 57),(R (R (R Z5339 u63 63) u90 90) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u107 Z2271 107),(R Z6410 u28 28),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3355,(R Z7557 u104 104),Z3355,Z3355⟩,(R (R Z4768 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z418 65),Z4971,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5549,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R Z2662 u99 99),(R Z6731 u68 68),(R Z2662 u99 99),(R Z2662 u99 99)⟩,Z3649⟩,⟨⟨(R u7 Z722 7),(R (R Z5121 u84 84) u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1836,(R Z5775 u114 114),Z1836,Z1836⟩,⟨(R (R (R (R Z2875 u87 87) u103 103) u120 120) u127 127),(R (R Z6890 u70 70) u88 88),(R (R (R (R Z2875 u87 87) u103 103) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u103 103) u120 120) u127 127)⟩,Z3873⟩,⟨⟨Z1047,(R (R Z5234 u63 63) u127 127),Z1047,Z1047⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6079 u70 70),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3117,(R Z7135 u28 28),Z3117,Z3117⟩,(R (R Z4467 u63 63) u127 127)⟩,⟨⟨Z1359,(R Z5375 u90 90),Z1359,Z1359⟩,⟨Z2325,(R Z6456 u28 28),Z2325,Z2325⟩,⟨Z3425,(R Z7595 u28 28),Z3425,Z3425⟩,(R (R Z4795 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4852 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5425 u114 114),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2393 126),(R Z6536 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3506,(R (R Z7736 u28 28) u104 104),Z3506,Z3506⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z5046 u63 63) u114 114) u127 127),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u65 Z1704 65),Z5634,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2686,(R (R Z6795 u68 68) u88 88),Z2686,Z2686⟩,Z3715⟩,⟨⟨(R u65 Z856 65),(R (R Z5151 u84 84) u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1921 u69 69) u103 103),(R Z5858 u114 114),(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨(R u57 Z2945 57),(R (R Z6961 u28 28) u70 70),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4083⟩,⟨⟨(R Z1101 u30 30),Z5288,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u107 Z2216 107),Z6164,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u126 Z3201 126),(R (R Z7252 u28 28) u104 104),(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R (R Z4647 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4900 u63 63) u76 76) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1495,(R (R Z5472 u63 63) u127 127),Z1495,Z1495⟩,⟨(R u57 Z2512 57),(R Z6610 u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3568,(R Z7764 u28 28),Z3568,Z3568⟩⟩,⟨⟨Z609,(R (R Z5073 u84 84) u90 90),Z609,Z609⟩,⟨(R Z1759 u114 114),(R (R Z5671 u63 63) u127 127),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2755,(R (R (R Z6834 u68 68) u88 88) u104 104),Z2755,Z2755⟩,Z3778⟩,⟨⟨Z917,(R (R Z5181 u84 84) u114 114),Z917,Z917⟩,⟨(R Z1971 u104 104),(R Z5978 u68 68),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 Z2961 121),(R Z7023 u70 70),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4211⟩,⟨⟨(R u7 Z1146 7),(R Z5313 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2255,(R Z6358 u88 88),Z2255,Z2255⟩,⟨Z3319,(R Z7507 u104 104),Z3319,Z3319⟩,(R Z4743 u76 76)⟩⟩,⟨⟨⟨Z267,(R Z4931 u114 114),Z267,Z267⟩,⟨Z1559,Z5511,Z1559,Z1559⟩,⟨Z2619,(R Z6682 u104 104),Z2619,Z2619⟩,⟨Z3616,Z7851,Z3616,Z3616⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z5097 u84 84),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1824,Z5736,Z1824,Z1824⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6861 u68 68),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,Z3833⟩,⟨⟨Z976,(R (R (R Z5207 u63 63) u90 90) u127 127),Z976,Z976⟩,⟨(R u56 Z2044 56),(R Z6029 u70 70),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u121 Z3048 121),(R Z7102 u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4339⟩,⟨⟨(R u121 Z1277 121),(R Z5347 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2279,Z6418,Z2279,Z2279⟩,⟨Z3373,(R (R Z7578 u28 28) u88 88),Z3373,Z3373⟩,(R Z4777 u76 76)⟩⟩,⟨⟨⟨(R u65 Z427 65),Z4986,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u80 Z1638 80),Z5564,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2666,(R (R Z6738 u28 28) u68 68),Z2666,Z2666⟩,Z3663⟩,⟨⟨(R u80 (R u72 Z799 72) 80),(R (R (R Z5126 u63 63) u84 84) u127 127),(R u80 (R u72 Z799 72) 80),(R u80 (R u72 Z799 72) 80)⟩,⟨Z1858,(R (R Z5785 u63 63) u127 127),Z1858,Z1858⟩,⟨(R u56 Z2884 56),(R (R Z6894 u70 70) u99 99),(R u56 Z2884 56),(R u56 Z2884 56)⟩,Z3877⟩,⟨⟨Z1058,Z5242,Z1058,Z1058⟩,⟨Z2136,(R Z6098 u70 70),Z2136,Z2136⟩,⟨Z3121,Z7148,Z3121,Z3121⟩,Z4499⟩,⟨⟨Z1370,(R Z5393 u90 90),Z1370,Z1370⟩,⟨Z2334,(R Z6476 u104 104),Z2334,Z2334⟩,⟨Z3441,(R (R Z7638 u88 88) u104 104),Z3441,Z3441⟩,(R Z4806 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4825 u63 63) u76 76) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1379,(R Z5401 u90 90),Z1379,Z1379⟩,⟨Z2345,(R (R Z6496 u28 28) u88 88),Z2345,Z2345⟩,⟨Z3454,(R (R Z7693 u28 28) u88 88),Z3454,Z3454⟩⟩,⟨⟨Z440,Z5010,Z440,Z440⟩,⟨(R Z1654 u88 88),(R (R (R Z5576 u63 63) u114 114) u127 127),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u56 Z2672 56),(R Z6746 u68 68),(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3677⟩,⟨⟨(R u1 Z814 1),(R Z5136 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1871,(R (R Z5831 u63 63) u127 127),Z1871,Z1871⟩,⟨(R u56 Z2897 56),(R Z6899 u70 70),(R u56 Z2897 56),(R u56 Z2897 56)⟩,(R Z3995 u76 76)⟩,⟨⟨(R (R Z1075 u69 69) u87 87),(R (R Z5257 u63 63) u127 127),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R Z2162 u46 46),Z6120,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7168,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,Z4559⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R Z4867 u63 63) u76 76) u127 127),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5447,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R Z6552 u28 28) u104 104),(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,⟨Z3524,(R (R Z7748 u28 28) u99 99),Z3524,Z3524⟩⟩,⟨⟨(R Z515 u43 43),(R Z5059 u84 84),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1726,(R (R (R Z5642 u63 63) u114 114) u127 127),Z1726,Z1726⟩,⟨(R (R Z2716 u84 84) u114 114),(R (R Z6801 u68 68) u104 104),(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩,Z3737⟩,⟨⟨Z879,(R Z5165 u84 84),Z879,Z879⟩,⟨Z1928,(R (R Z5871 u63 63) u127 127),Z1928,Z1928⟩,⟨(R u121 Z2950 121),(R (R Z6986 u70 70) u88 88),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R Z4119 u63 63) u127 127)⟩,⟨⟨(R (R Z1125 u70 70) u88 88),Z5296,(R (R Z1125 u70 70) u88 88),(R (R Z1125 u70 70) u88 88)⟩,⟨(R u107 Z2228 107),Z6248,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 Z3206 126),(R (R Z7348 u88 88) u104 104),(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R Z4679 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4907 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u126 Z1530 126),Z5490,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u121 Z2548 121),(R (R Z6634 u99 99) u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3589,(R Z7801 u99 99),Z3589,Z3589⟩⟩,⟨⟨Z635,(R (R Z5081 u84 84) u90 90),Z635,Z635⟩,⟨(R Z1764 u114 114),(R (R Z5692 u63 63) u127 127),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨Z2766,(R (R (R Z6841 u28 28) u68 68) u99 99),Z2766,Z2766⟩,Z3801⟩,⟨⟨Z942,(R (R (R Z5189 u63 63) u84 84) u127 127),Z942,Z942⟩,⟨(R u7 Z1981 7),(R (R Z5992 u28 28) u68 68),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7058 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,Z4239⟩,⟨⟨(R u56 Z1195 56),(R (R (R Z5326 u63 63) u90 90) u127 127),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2260,Z6394,Z2260,Z2260⟩,⟨Z3333,(R Z7518 u88 88),Z3333,Z3333⟩,(R (R Z4751 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R Z4946 u90 90) u114 114),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1602 u79 79) u127 127),(R (R Z5520 u63 63) u127 127),(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨Z2640,Z6710,Z2640,Z2640⟩,Z3632⟩,⟨⟨(R u80 Z682 80),(R Z5105 u84 84),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1829,Z5745,Z1829,Z1829⟩,⟨(R u126 Z2807 126),(R (R Z6876 u68 68) u104 104),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3860⟩,⟨⟨Z986,Z5218,Z986,Z986⟩,⟨(R u57 Z2100 57),(R Z6047 u70 70),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z3092 u64 64),(R (R Z7123 u88 88) u104 104),(R Z3092 u64 64),(R Z3092 u64 64)⟩,(R Z4399 u114 114)⟩,⟨⟨(R (R Z1310 u28 28) u30 30),(R Z5361 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2295,(R Z6430 u104 104),Z2295,Z2295⟩,⟨Z3384,(R Z7588 u28 28),Z3384,Z3384⟩,(R (R Z4785 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4838 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1388,(R (R Z5406 u90 90) u114 114),Z1388,Z1388⟩,⟨(R u126 Z2380 126),(R (R Z6508 u88 88) u99 99),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3489,(R Z7703 u88 88),Z3489,Z3489⟩⟩,⟨⟨Z456,(R (R Z5020 u63 63) u127 127),Z456,Z456⟩,⟨(R u1 Z1672 1),(R (R Z5597 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u56 Z2679 56),(R Z6755 u68 68),(R u56 Z2679 56),(R u56 Z2679 56)⟩,Z3691⟩,⟨⟨(R u65 Z843 65),(R Z5141 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1894,(R Z5841 u114 114),Z1894,Z1894⟩,⟨(R u57 Z2938 57),(R (R Z6906 u70 70) u88 88),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4023 u76 76)⟩,⟨⟨Z1082,Z5266,Z1082,Z1082⟩,⟨Z2177,Z6140,Z2177,Z2177⟩,⟨(R u62 Z3181 62),(R Z7210 u104 104),(R u62 Z3181 62),(R u62 Z3181 62)⟩,Z4583⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4883 u76 76) u114 114),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1469 u30 30),Z5457,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R Z6568 u28 28),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3533,(R (R Z7753 u28 28) u99 99),Z3533,Z3533⟩⟩,⟨⟨Z548,(R Z5065 u84 84),Z548,Z548⟩,⟨Z1739,(R (R Z5652 u63 63) u127 127),Z1739,Z1739⟩,⟨Z2735,(R (R Z6808 u28 28) u68 68),Z2735,Z2735⟩,Z3756⟩,⟨⟨Z887,(R (R (R Z5171 u63 63) u84 84) u127 127),Z887,Z887⟩,⟨(R Z1945 u46 46),(R Z5959 u68 68),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 Z2954 121),(R (R Z6995 u28 28) u70 70),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4149 u84 84)⟩,⟨⟨(R u7 Z1132 7),(R Z5301 u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u107 Z2238 107),Z6271,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u126 Z3210 126),Z7366,(R u126 Z3210 126),(R u126 Z3210 126)⟩,(R (R Z4719 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4914 u84 84),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u126 Z1542 126),(R Z5495 u114 114),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2561,(R Z6652 u99 99),Z2561,Z2561⟩,⟨Z3595,(R (R Z7823 u99 99) u104 104),Z3595,Z3595⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R Z5088 u84 84),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R Z1791 u43 43),(R (R Z5701 u63 63) u127 127),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2772,(R (R Z6845 u28 28) u68 68),Z2772,Z2772⟩,Z3808⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z5195 u90 90),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R u7 Z1990 7),(R (R Z6010 u68 68) u104 104),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7085 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4271 u90 90)⟩,⟨⟨Z1235,(R (R Z5334 u90 90) u114 114),Z1235,Z1235⟩,⟨(R Z2266 u43 43),Z6404,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3351,(R (R Z7526 u28 28) u104 104),Z3351,Z3351⟩,(R (R (R Z4762 u76 76) u84 84) u114 114)⟩⟩,⟨⟨⟨(R u1 Z392 1),(R Z4960 u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1606,Z5540,Z1606,Z1606⟩,⟨Z2652,(R (R Z6719 u68 68) u70 70),Z2652,Z2652⟩,Z3644⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5114 u63 63) u84 84) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1833,(R (R Z5767 u63 63) u127 127),Z1833,Z1833⟩,⟨(R u56 Z2826 56),(R Z6887 u70 70),(R u56 Z2826 56),(R u56 Z2826 56)⟩,Z3864⟩,⟨⟨Z1032,(R Z5229 u114 114),Z1032,Z1032⟩,⟨(R u121 Z2117 121),(R Z6071 u70 70),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3114,(R (R Z7130 u28 28) u99 99),Z3114,Z3114⟩,(R (R Z4419 u63 63) u127 127)⟩,⟨⟨Z1341,(R Z5371 u90 90),Z1341,Z1341⟩,⟨(R Z2319 u46 46),Z6448,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3390,(R (R Z7592 u28 28) u104 104),Z3390,Z3390⟩,(R (R Z4791 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4845 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1392,(R (R (R Z5414 u63 63) u90 90) u127 127),Z1392,Z1392⟩,⟨(R u126 Z2388 126),(R Z6524 u88 88),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3500,(R Z7729 u88 88),Z3500,Z3500⟩⟩,⟨⟨Z484,Z5038,Z484,Z484⟩,⟨(R u65 Z1694 65),(R (R Z5607 u63 63) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u56 Z2683 56),(R (R Z6769 u28 28) u68 68),(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3710⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1914,(R Z5853 u114 114),Z1914,Z1914⟩,⟨(R u57 Z2942 57),(R (R Z6927 u70 70) u104 104),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4059 u90 90)⟩,⟨⟨Z1095,Z5273,Z1095,Z1095⟩,⟨Z2186,Z6155,Z2186,Z2186⟩,⟨(R u126 Z3198 126),(R (R Z7243 u88 88) u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R Z4627 u114 114)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R (R Z4893 u63 63) u76 76) u114 114) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1485,Z5466,Z1485,Z1485⟩,⟨(R Z2501 u104 104),Z6600,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3563,(R (R Z7760 u28 28) u104 104),Z3563,Z3563⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z5069 u84 84),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1751,Z5661,Z1751,Z1751⟩,⟨Z2748,(R (R Z6818 u68 68) u88 88),Z2748,Z2748⟩,Z3763⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z5177 u63 63) u84 84) u127 127),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R Z1950 u46 46),(R Z5968 u68 68),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u121 Z2958 121),(R Z7010 u70 70),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R (R Z4187 u63 63) u84 84) u127 127)⟩,⟨⟨(R u7 Z1141 7),Z5308,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2242,Z6292,Z2242,Z2242⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7496 u104 104),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩,(R Z4736 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1554,(R (R Z5502 u63 63) u127 127),Z1554,Z1554⟩,⟨Z2585,(R Z6675 u104 104),Z2585,Z2585⟩,⟨Z3613,(R Z7844 u104 104),Z3613,Z3613⟩⟩,⟨⟨Z657,(R Z5094 u84 84),Z657,Z657⟩,⟨Z1821,(R (R Z5716 u63 63) u127 127),Z1821,Z1821⟩,⟨(R u62 Z2781 62),(R (R Z6856 u68 68) u99 99),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3828⟩,⟨⟨Z971,(R Z5201 u90 90),Z971,Z971⟩,⟨(R u7 Z1997 7),(R Z6024 u68 68),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3033 57),Z7093,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4307 u90 90)⟩,⟨⟨(R u57 Z1248 57),(R Z5341 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2273 107),(R Z6411 u28 28),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3357,(R Z7559 u104 104),Z3357,Z3357⟩,(R Z4771 u76 76)⟩⟩,⟨⟨⟨(R u65 Z421 65),Z4977,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R Z5550 u63 63) u127 127),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2663 u99 99),(R Z6734 u68 68),(R Z2663 u99 99),(R Z2663 u99 99)⟩,Z3651⟩,⟨⟨(R u7 Z723 7),(R Z5122 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1837,(R Z5777 u114 114),Z1837,Z1837⟩,⟨(R (R (R (R Z2876 u87 87) u103 103) u120 120) u127 127),(R (R Z6891 u28 28) u70 70),(R (R (R (R Z2876 u87 87) u103 103) u120 120) u127 127),(R (R (R (R Z2876 u87 87) u103 103) u120 120) u127 127)⟩,Z3874⟩,⟨⟨Z1049,Z5237,Z1049,Z1049⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z6082 u70 70) u104 104),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3118,(R Z7136 u28 28),Z3118,Z3118⟩,Z4475⟩,⟨⟨(R Z1363 u28 28),(R (R Z5376 u90 90) u114 114),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2328,Z6460,Z2328,Z2328⟩,⟨Z3427,(R Z7596 u28 28),Z3427,Z3427⟩,(R (R Z4797 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4853 u76 76) u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5430 u63 63) u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u126 Z2394 126),(R (R Z6543 u28 28) u99 99),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3509,(R Z7737 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z5053 u63 63) u127 127),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1712,(R (R Z5637 u63 63) u127 127),Z1712,Z1712⟩,⟨Z2700,(R (R Z6796 u28 28) u68 68),Z2700,Z2700⟩,Z3725⟩,⟨⟨Z864,(R Z5152 u84 84),Z864,Z864⟩,⟨(R Z1922 u69 69),(R (R (R Z5859 u63 63) u114 114) u127 127),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u57 Z2946 57),(R Z6965 u70 70),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4091⟩,⟨⟨(R Z1102 u30 30),Z5290,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u107 Z2219 107),Z6172,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u126 Z3202 126),(R Z7285 u104 104),(R u126 Z3202 126),(R u126 Z3202 126)⟩,(R Z4651 u114 114)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4903 u63 63) u76 76) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1496,Z5481,Z1496,Z1496⟩,⟨(R u57 Z2515 57),(R Z6611 u104 104),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3569,(R Z7765 u28 28),Z3569,Z3569⟩⟩,⟨⟨Z620,(R (R Z5075 u84 84) u90 90),Z620,Z620⟩,⟨Z1760,Z5685,Z1760,Z1760⟩,⟨Z2757,(R (R Z6835 u68 68) u88 88),Z2757,Z2757⟩,Z3780⟩,⟨⟨Z932,(R (R (R (R Z5182 u63 63) u84 84) u114 114) u127 127),Z932,Z932⟩,⟨(R (R Z1972 u70 70) u104 104),(R (R Z5986 u68 68) u88 88),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u121 Z2962 121),(R Z7025 u70 70),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4215⟩,⟨⟨(R u7 Z1148 7),(R Z5316 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2256,(R Z6359 u88 88),Z2256,Z2256⟩,⟨Z3321,Z7510,Z3321,Z3321⟩,(R Z4744 u76 76)⟩⟩,⟨⟨⟨(R Z268 u8 8),Z4935,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R Z1575 u63 63),(R Z5515 u114 114),(R Z1575 u63 63),(R Z1575 u63 63)⟩,⟨Z2620,(R Z6683 u104 104),Z2620,Z2620⟩,Z3617⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5098 u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1825,(R Z5738 u114 114),Z1825,Z1825⟩,⟨(R u62 Z2789 62),(R (R (R Z6864 u68 68) u99 99) u104 104),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3840⟩,⟨⟨Z977,Z5211,Z977,Z977⟩,⟨(R u56 Z2047 56),(R Z6030 u70 70),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7107 u88 88),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,Z4343⟩,⟨⟨(R u121 Z1279 121),(R (R (R Z5351 u63 63) u90 90) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2280,Z6420,Z2280,Z2280⟩,⟨Z3375,(R (R Z7583 u88 88) u104 104),Z3375,Z3375⟩,(R (R Z4778 u76 76) u114 114)⟩⟩,⟨⟨⟨(R u65 Z428 65),(R (R Z4990 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1639,(R (R Z5565 u63 63) u127 127),Z1639,Z1639⟩,⟨(R u56 Z2667 56),(R Z6739 u68 68),(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3665⟩,⟨⟨(R u80 Z800 80),(R Z5127 u84 84),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R (R Z1865 u99 99) u104 104),(R (R Z5788 u63 63) u127 127),(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨(R u56 Z2885 56),(R Z6895 u70 70),(R u56 Z2885 56),(R u56 Z2885 56)⟩,Z3878⟩,⟨⟨Z1067,Z5245,Z1067,Z1067⟩,⟨Z2151,(R Z6100 u70 70),Z2151,Z2151⟩,⟨Z3123,(R (R Z7153 u99 99) u104 104),Z3123,Z3123⟩,Z4515⟩,⟨⟨Z1372,(R Z5395 u90 90),Z1372,Z1372⟩,⟨Z2336,Z6484,Z2336,Z2336⟩,⟨Z3443,(R Z7641 u88 88),Z3443,Z3443⟩,(R (R Z4807 u76 76) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4827 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1381,(R (R (R Z5402 u63 63) u90 90) u127 127),Z1381,Z1381⟩,⟨Z2346,(R Z6500 u88 88),Z2346,Z2346⟩,⟨Z3455,(R (R Z7695 u28 28) u88 88),Z3455,Z3455⟩⟩,⟨⟨Z446,(R (R Z5011 u63 63) u127 127),Z446,Z446⟩,⟨Z1659,Z5582,Z1659,Z1659⟩,⟨(R u56 Z2673 56),(R Z6747 u68 68),(R u56 Z2673 56),(R u56 Z2673 56)⟩,Z3679⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5137 u63 63) u84 84) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1879,(R (R Z5834 u63 63) u127 127),Z1879,Z1879⟩,⟨(R (R u56 Z2899 56) u64 64),(R Z6900 u70 70),(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩,(R Z4007 u76 76)⟩,⟨⟨Z1076,Z5261,Z1076,Z1076⟩,⟨Z2164,(R Z6126 u88 88),Z2164,Z2164⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7184,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,Z4563⟩⟩,⟨⟨⟨Z35,(R (R Z4877 u76 76) u114 114),Z35,Z35⟩,⟨Z1447,Z5450,Z1447,Z1447⟩,⟨Z2454,(R Z6555 u28 28),Z2454,Z2454⟩,⟨Z3527,(R (R (R Z7749 u28 28) u99 99) u104 104),Z3527,Z3527⟩⟩,⟨⟨(R Z519 u43 43),(R Z5060 u84 84),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1729,Z5643,Z1729,Z1729⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),(R Z6802 u68 68),(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩,Z3738⟩,⟨⟨Z882,(R (R Z5166 u84 84) u114 114),Z882,Z882⟩,⟨Z1931,Z5930,Z1931,Z1931⟩,⟨(R u121 Z2951 121),(R (R (R Z6987 u70 70) u88 88) u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4123 u84 84)⟩,⟨⟨(R (R Z1126 u70 70) u88 88),(R (R Z5297 u63 63) u127 127),(R (R Z1126 u70 70) u88 88),(R (R Z1126 u70 70) u88 88)⟩,⟨(R u107 Z2234 107),(R Z6252 u88 88),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 Z3207 126),(R Z7349 u88 88),(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R Z4687 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4910 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u126 Z1535 126),Z5492,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u121 Z2550 121),(R (R Z6636 u99 99) u104 104),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3591,(R Z7808 u104 104),Z3591,Z3591⟩⟩,⟨⟨Z644,(R (R (R Z5082 u84 84) u90 90) u114 114),Z644,Z644⟩,⟨(R Z1787 u43 43),(R Z5696 u114 114),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2767,(R (R Z6842 u28 28) u68 68),Z2767,Z2767⟩,Z3803⟩,⟨⟨Z943,(R (R (R Z5192 u63 63) u84 84) u127 127),Z943,Z943⟩,⟨(R u7 Z1984 7),(R Z5998 u68 68),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7082,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,Z4247⟩,⟨⟨(R u56 Z1197 56),(R Z5329 u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2261,Z6395,Z2261,Z2261⟩,⟨Z3335,(R Z7520 u88 88),Z3335,Z3335⟩,(R (R (R Z4752 u76 76) u84 84) u90 90)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u8 8),(R Z4950 u90 90),(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u127 127),Z5530,(R (R (R Z1603 u79 79) u87 87) u127 127),(R (R (R Z1603 u79 79) u87 87) u127 127)⟩,⟨Z2643,(R (R Z6713 u68 68) u70 70),Z2643,Z2643⟩,Z3633⟩,⟨⟨(R u80 Z690 80),(R (R Z5109 u84 84) u114 114),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨Z1830,Z5748,Z1830,Z1830⟩,⟨(R u126 Z2818 126),(R Z6879 u68 68),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3861⟩,⟨⟨Z989,(R (R Z5221 u63 63) u127 127),Z989,Z989⟩,⟨(R u57 Z2102 57),(R Z6050 u70 70),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7124 u88 88),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,Z4407⟩,⟨⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5362 u63 63) u90 90) u127 127),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2310,(R Z6432 u104 104),Z2310,Z2310⟩,⟨Z3385,(R Z7589 u28 28),Z3385,Z3385⟩,(R (R Z4787 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4839 u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1389,(R (R (R (R Z5407 u63 63) u90 90) u114 114) u127 127),Z1389,Z1389⟩,⟨(R u126 Z2382 126),(R Z6512 u88 88),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3491,(R (R Z7723 u88 88) u104 104),Z3491,Z3491⟩⟩,⟨⟨Z459,Z5034,Z459,Z459⟩,⟨(R u1 Z1674 1),Z5601,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2680,(R Z6765 u68 68),Z2680,Z2680⟩,Z3696⟩,⟨⟨(R u65 Z845 65),(R (R Z5142 u84 84) u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1902,(R (R (R Z5842 u63 63) u114 114) u127 127),Z1902,Z1902⟩,⟨(R u57 Z2939 57),(R Z6918 u70 70),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4027 u76 76) u114 114)⟩,⟨⟨Z1088,(R (R Z5267 u63 63) u127 127),Z1088,Z1088⟩,⟨Z2180,(R Z6149 u104 104),Z2180,Z2180⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z7217 u28 28),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩,(R (R Z4585 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4888 u63 63) u76 76) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1470 u30 30),(R Z5458 u114 114),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R Z6582 u104 104),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3534,(R (R Z7754 u28 28) u104 104),Z3534,Z3534⟩⟩,⟨⟨Z550,(R Z5066 u84 84),Z550,Z550⟩,⟨Z1740,Z5653,Z1740,Z1740⟩,⟨Z2740,(R (R Z6813 u68 68) u104 104),Z2740,Z2740⟩,Z3759⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5172 u84 84) u114 114),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1946 u46 46),(R Z5960 u68 68),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u121 Z2955 121),(R (R (R Z6996 u28 28) u70 70) u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4151 u84 84)⟩,⟨⟨(R u7 Z1135 7),(R (R (R Z5302 u63 63) u114 114) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u107 (R Z2239 u99 99) 107),(R Z6276 u104 104),(R u107 (R Z2239 u99 99) 107),(R u107 (R Z2239 u99 99) 107)⟩,⟨(R u126 Z3302 126),(R Z7388 u104 104),(R u126 Z3302 126),(R u126 Z3302 126)⟩,(R (R Z4731 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4915 u84 84) u114 114),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u126 Z1546 126),(R Z5497 u114 114),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2581,(R Z6656 u104 104),Z2581,Z2581⟩,⟨Z3596,(R (R Z7825 u99 99) u104 104),Z3596,Z3596⟩⟩,⟨⟨(R Z650 u69 69),(R Z5089 u84 84),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1818,Z5703,Z1818,Z1818⟩,⟨(R u62 (R u56 Z2774 56) 62),(R (R Z6846 u28 28) u68 68),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,Z3809⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5197 u90 90),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u7 Z1993 7),(R (R Z6012 u68 68) u104 104),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3018,Z7087,Z3018,Z3018⟩,(R Z4275 u90 90)⟩,⟨⟨(R u57 Z1239 57),(R Z5336 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2269 107),(R Z6406 u88 88),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3352,(R Z7529 u28 28),Z3352,Z3352⟩,(R (R Z4766 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z398 1),(R (R Z4965 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5541 u63 63) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2657,(R (R (R Z6720 u68 68) u70 70) u88 88),Z2657,Z2657⟩,Z3645⟩,⟨⟨(R u7 Z719 7),(R Z5116 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1834,(R Z5768 u114 114),Z1834,Z1834⟩,⟨(R (R (R Z2872 u103 103) u120 120) u127 127),(R Z6888 u70 70),(R (R (R Z2872 u103 103) u120 120) u127 127),(R (R (R Z2872 u103 103) u120 120) u127 127)⟩,Z3866⟩,⟨⟨Z1044,Z5231,Z1044,Z1044⟩,⟨(R u121 Z2119 121),(R (R Z6074 u70 70) u99 99),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3115,(R Z7131 u28 28),Z3115,Z3115⟩,(R Z4447 u114 114)⟩,⟨⟨Z1352,(R (R (R Z5372 u63 63) u90 90) u127 127),Z1352,Z1352⟩,⟨(R Z2320 u46 46),(R Z6450 u88 88),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3413,(R Z7593 u28 28),Z3413,Z3413⟩,(R (R Z4792 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4848 u63 63) u76 76) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1393,(R (R (R Z5417 u63 63) u90 90) u127 127),Z1393,Z1393⟩,⟨(R u126 Z2390 126),(R Z6526 u88 88),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3501,(R Z7732 u88 88),Z3501,Z3501⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z5040,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u65 Z1695 65),(R (R Z5616 u63 63) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u56 Z2684 56),(R Z6793 u68 68),(R u56 Z2684 56),(R u56 Z2684 56)⟩,Z3712⟩,⟨⟨(R u65 Z853 65),(R Z5149 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z5855 u114 114),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u57 Z2943 57),(R (R Z6954 u70 70) u104 104),(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z4075⟩,⟨⟨(R Z1098 u30 30),Z5275,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2187,Z6162,Z2187,Z2187⟩,⟨(R u126 Z3199 126),(R Z7248 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩,Z4635⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4896 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1487,(R Z5467 u114 114),Z1487,Z1487⟩,⟨Z2507,(R Z6602 u99 99),Z2507,Z2507⟩,⟨Z3564,(R (R Z7761 u28 28) u104 104),Z3564,Z3564⟩⟩,⟨⟨Z599,(R Z5071 u84 84),Z599,Z599⟩,⟨Z1753,(R (R Z5662 u63 63) u127 127),Z1753,Z1753⟩,⟨Z2749,(R (R (R Z6829 u28 28) u68 68) u88 88),Z2749,Z2749⟩,Z3775⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R (R Z5178 u84 84) u114 114),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1955,(R Z5974 u68 68),Z1955,Z1955⟩,⟨(R u121 Z2959 121),(R (R Z7016 u70 70) u99 99),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4199⟩,⟨⟨(R u7 Z1143 7),(R (R Z5309 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2253,Z6350,Z2253,Z2253⟩,⟨Z3317,Z7497,Z3317,Z3317⟩,(R Z4737 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4921 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1556,(R (R Z5505 u63 63) u127 127),Z1556,Z1556⟩,⟨Z2586,(R Z6680 u104 104),Z2586,Z2586⟩,⟨Z3614,(R Z7845 u104 104),Z3614,Z3614⟩⟩,⟨⟨(R (R Z674 u16 16) u46 46),(R Z5095 u84 84),(R (R Z674 u16 16) u46 46),(R (R Z674 u16 16) u46 46)⟩,⟨Z1822,(R (R Z5731 u63 63) u127 127),Z1822,Z1822⟩,⟨(R u62 (R u56 Z2783 56) 62),(R (R Z6858 u68 68) u104 104),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,Z3829⟩,⟨⟨Z973,(R (R Z5202 u90 90) u114 114),Z973,Z973⟩,⟨Z2041,(R Z6026 u68 68),Z2041,Z2041⟩,⟨(R u121 Z3046 121),(R Z7096 u88 88),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R (R Z4311 u63 63) u90 90) u127 127)⟩,⟨⟨(R u121 Z1274 121),(R Z5342 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u107 Z2274 107),(R Z6412 u28 28),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3359,Z7562,Z3359,Z3359⟩,(R Z4774 u76 76)⟩⟩,⟨⟨⟨(R u65 Z422 65),(R (R Z4978 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1633,(R Z5560 u114 114),Z1633,Z1633⟩,⟨(R Z2664 u99 99),(R Z6735 u68 68),(R Z2664 u99 99),(R Z2664 u99 99)⟩,Z3653⟩,⟨⟨(R u7 Z725 7),(R Z5123 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1838,(R (R (R Z5778 u63 63) u114 114) u127 127),Z1838,Z1838⟩,⟨(R (R (R Z2877 u87 87) u103 103) u127 127),(R Z6892 u70 70),(R (R (R Z2877 u87 87) u103 103) u127 127),(R (R (R Z2877 u87 87) u103 103) u127 127)⟩,Z3875⟩,⟨⟨Z1054,Z5240,Z1054,Z1054⟩,⟨(R u121 Z2126 121),(R (R Z6083 u70 70) u104 104),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3119,Z7141,Z3119,Z3119⟩,Z4483⟩,⟨⟨(R Z1365 u28 28),(R Z5380 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2330,(R Z6468 u99 99),Z2330,Z2330⟩,⟨Z3428,(R Z7625 u104 104),Z3428,Z3428⟩,(R (R (R (R Z4798 u63 63) u76 76) u90 90) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z4858 u63 63) u76 76) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5432,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2401,(R (R Z6549 u28 28) u104 104),Z2401,Z2401⟩,⟨Z3517,(R (R Z7741 u28 28) u99 99),Z3517,Z3517⟩⟩,⟨⟨Z493,(R (R Z5056 u63 63) u127 127),Z493,Z493⟩,⟨Z1718,(R Z5638 u114 114),Z1718,Z1718⟩,⟨(R (R Z2713 u114 114) u120 120),(R Z6797 u68 68),(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,Z3729⟩,⟨⟨Z873,(R Z5153 u84 84),Z873,Z873⟩,⟨(R (R Z1923 u69 69) u103 103),(R (R (R Z5862 u63 63) u114 114) u127 127),(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨(R u57 Z2947 57),(R Z6976 u70 70),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4095⟩,⟨⟨Z1107,(R (R Z5291 u63 63) u127 127),Z1107,Z1107⟩,⟨(R u107 Z2221 107),Z6188,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u126 Z3203 126),Z7307,(R u126 Z3203 126),(R u126 Z3203 126)⟩,Z4659⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4904 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1497,(R (R Z5487 u63 63) u127 127),Z1497,Z1497⟩,⟨(R u57 Z2518 57),(R Z6612 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3570,(R Z7768 u28 28),Z3570,Z3570⟩⟩,⟨⟨Z625,(R (R Z5077 u84 84) u90 90),Z625,Z625⟩,⟨(R Z1761 u114 114),(R (R Z5686 u63 63) u127 127),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2758,(R (R Z6837 u68 68) u88 88),Z2758,Z2758⟩,Z3782⟩,⟨⟨Z938,(R Z5185 u84 84),Z938,Z938⟩,⟨(R (R Z1974 u70 70) u104 104),(R (R Z5988 u68 68) u88 88),(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨(R u121 Z2963 121),(R (R Z7029 u70 70) u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4223⟩,⟨⟨(R u7 Z1149 7),(R Z5319 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2257,(R Z6362 u28 28),Z2257,Z2257⟩,⟨Z3322,(R (R Z7512 u28 28) u88 88),Z3322,Z3322⟩,(R (R Z4745 u76 76) u114 114)⟩⟩,⟨⟨⟨(R Z269 u8 8),(R (R Z4936 u63 63) u127 127),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R Z1577 u63 63),Z5516,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2623,(R Z6686 u104 104),Z2623,Z2623⟩,Z3618⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z5101 u63 63) u84 84) u127 127),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1826,(R Z5739 u114 114),Z1826,Z1826⟩,⟨(R u62 Z2790 62),(R (R Z6865 u68 68) u99 99),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3854⟩,⟨⟨Z980,Z5214,Z980,Z980⟩,⟨(R Z2052 u8 8),(R Z6031 u70 70),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u121 Z3059 121),(R Z7108 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4371⟩,⟨⟨(R u121 Z1280 121),(R Z5352 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2282,(R Z6422 u99 99),Z2282,Z2282⟩,⟨Z3378,(R Z7584 u88 88),Z3378,Z3378⟩,(R Z4780 u76 76)⟩⟩,⟨⟨⟨(R u65 Z430 65),Z5000,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u80 Z1642 80),(R (R Z5571 u63 63) u127 127),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2668,(R (R Z6741 u68 68) u99 99),Z2668,Z2668⟩,Z3671⟩,⟨⟨(R u80 (R u72 Z804 72) 80),(R Z5128 u84 84),(R u80 (R u72 Z804 72) 80),(R u80 (R u72 Z804 72) 80)⟩,⟨(R (R (R Z1866 u68 68) u99 99) u104 104),Z5819,(R (R (R Z1866 u68 68) u99 99) u104 104),(R (R (R Z1866 u68 68) u99 99) u104 104)⟩,⟨(R u56 Z2888 56),(R (R Z6896 u70 70) u104 104),(R u56 Z2888 56),(R u56 Z2888 56)⟩,Z3879⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R (R Z5246 u63 63) u127 127),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R Z2157 u46 46),Z6104,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3124,(R Z7156 u99 99),Z3124,Z3124⟩,Z4523⟩,⟨⟨Z1373,(R (R (R Z5396 u63 63) u90 90) u127 127),Z1373,Z1373⟩,⟨Z2339,Z6486,Z2339,Z2339⟩,⟨Z3446,(R (R Z7647 u28 28) u104 104),Z3446,Z3446⟩,(R Z4809 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4828 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1384,(R (R Z5403 u90 90) u114 114),Z1384,Z1384⟩,⟨Z2347,(R Z6502 u88 88),Z2347,Z2347⟩,⟨Z3456,(R (R Z7696 u28 28) u88 88),Z3456,Z3456⟩⟩,⟨⟨Z452,(R Z5015 u114 114),Z452,Z452⟩,⟨(R u1 Z1663 1),(R (R Z5583 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u56 Z2677 56),(R (R Z6753 u68 68) u88 88),(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z3689⟩,⟨⟨(R u1 Z823 1),(R Z5138 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1888,(R (R Z5837 u63 63) u127 127),Z1888,Z1888⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z6903 u70 70),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,(R Z4011 u76 76)⟩,⟨⟨Z1077,(R Z5262 u114 114),Z1077,Z1077⟩,⟨Z2171,(R Z6127 u88 88),Z2171,Z2171⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7203,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4567 u114 114)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4881 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1459,(R (R Z5453 u63 63) u127 127),Z1459,Z1459⟩,⟨Z2459,(R Z6562 u28 28),Z2459,Z2459⟩,⟨Z3530,(R (R Z7751 u28 28) u99 99),Z3530,Z3530⟩⟩,⟨⟨(R u107 Z535 107),(R Z5062 u84 84),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1734,(R (R Z5646 u63 63) u127 127),Z1734,Z1734⟩,⟨Z2719,(R Z6804 u68 68),Z2719,Z2719⟩,Z3739⟩,⟨⟨Z884,(R Z5168 u84 84),Z884,Z884⟩,⟨Z1937,(R (R Z5954 u68 68) u70 70),Z1937,Z1937⟩,⟨(R u121 Z2952 121),(R (R Z6990 u70 70) u88 88),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4131 u84 84)⟩,⟨⟨(R Z1127 u70 70),(R Z5298 u114 114),(R Z1127 u70 70),(R Z1127 u70 70)⟩,⟨(R u107 (R Z2236 u99 99) 107),(R Z6256 u28 28),(R u107 (R Z2236 u99 99) 107),(R u107 (R Z2236 u99 99) 107)⟩,⟨(R u126 Z3208 126),(R (R Z7355 u28 28) u99 99),(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R (R (R Z4691 u63 63) u114 114) u127 127)⟩⟩,⟨⟨⟨Z161,(R Z4911 u84 84),Z161,Z161⟩,⟨(R u126 Z1536 126),(R (R Z5493 u63 63) u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u121 Z2551 121),(R Z6646 u99 99),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3593,(R Z7810 u104 104),Z3593,Z3593⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R (R Z5086 u84 84) u90 90),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1788,(R (R (R Z5697 u63 63) u114 114) u127 127),Z1788,Z1788⟩,⟨Z2769,(R (R (R Z6843 u28 28) u68 68) u104 104),Z2769,Z2769⟩,Z3805⟩,⟨⟨Z958,(R Z5193 u90 90),Z958,Z958⟩,⟨(R u7 Z1986 7),(R (R Z6002 u68 68) u99 99),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7083,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R (R Z4251 u63 63) u127 127)⟩,⟨⟨(R u56 Z1200 56),(R Z5330 u90 90),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2262,Z6398,Z2262,Z2262⟩,⟨Z3337,(R Z7521 u88 88),Z3337,Z3337⟩,(R (R Z4755 u76 76) u84 84)⟩⟩,⟨⟨⟨Z387,(R (R (R Z4951 u63 63) u90 90) u127 127),Z387,Z387⟩,⟨(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R Z5531 u63 63) u127 127),(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R (R Z1604 u79 79) u87 87) u127 127)⟩,⟨Z2644,(R (R Z6717 u68 68) u70 70),Z2644,Z2644⟩,Z3635⟩,⟨⟨(R u80 Z691 80),(R Z5111 u84 84),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1831,(R (R Z5749 u63 63) u127 127),Z1831,Z1831⟩,⟨(R (R Z2821 u114 114) u120 120),(R Z6884 u70 70),(R (R Z2821 u114 114) u120 120),(R (R Z2821 u114 114) u120 120)⟩,Z3862⟩,⟨⟨(R Z996 u28 28),Z5223,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6054 u70 70),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7126 u88 88),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,Z4415⟩,⟨⟨(R Z1312 u28 28),(R Z5363 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2316 u46 46),Z6436,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3386,(R (R Z7590 u28 28) u99 99),Z3386,Z3386⟩,(R (R Z4788 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4842 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1390,(R Z5410 u90 90),Z1390,Z1390⟩,⟨(R u126 Z2384 126),(R (R Z6514 u88 88) u104 104),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3495,(R (R Z7725 u88 88) u104 104),Z3495,Z3495⟩⟩,⟨⟨Z462,(R (R Z5035 u63 63) u127 127),Z462,Z462⟩,⟨(R u1 Z1675 1),Z5603,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2681,(R Z6766 u68 68),Z2681,Z2681⟩,Z3707⟩,⟨⟨(R u65 Z847 65),(R Z5143 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1903,(R (R Z5849 u63 63) u127 127),Z1903,Z1903⟩,⟨(R u57 Z2940 57),(R Z6920 u70 70),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4035 u76 76)⟩,⟨⟨Z1089,Z5270,Z1089,Z1089⟩,⟨Z2183,(R Z6150 u104 104),Z2183,Z2183⟩,⟨(R u126 Z3195 126),(R Z7227 u88 88),(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R (R Z4587 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4889 u76 76) u114 114),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1472 u30 30),Z5460,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z6584 u104 104),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3546,(R Z7758 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z555,(R (R Z5067 u84 84) u114 114),Z555,Z555⟩,⟨Z1743,Z5656,Z1743,Z1743⟩,⟨Z2741,(R Z6814 u68 68),Z2741,Z2741⟩,Z3760⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z5173 u84 84),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R Z1948 u46 46),(R Z5962 u68 68),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 Z2956 121),(R (R Z7000 u28 28) u70 70),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4175 u84 84)⟩,⟨⟨(R u7 Z1137 7),Z5305,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u107 (R Z2240 u99 99) 107),Z6280,(R u107 (R Z2240 u99 99) 107),(R u107 (R Z2240 u99 99) 107)⟩,⟨(R u126 Z3303 126),(R Z7490 u88 88),(R u126 Z3303 126),(R u126 Z3303 126)⟩,(R (R Z4733 u76 76) u84 84)⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z4916 u84 84),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1547 u90 90),(R (R (R Z5498 u63 63) u114 114) u127 127),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2582,Z6666,Z2582,Z2582⟩,⟨Z3609,(R Z7828 u99 99),Z3609,Z3609⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z5091 u84 84),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1819,(R (R Z5704 u63 63) u127 127),Z1819,Z1819⟩,⟨(R u62 Z2777 62),(R (R Z6847 u28 28) u68 68),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3823⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R Z5198 u90 90),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨(R u7 Z1995 7),(R Z6016 u68 68),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3020 57),(R Z7090 u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4283 u90 90)⟩,⟨⟨(R u57 Z1242 57),(R Z5338 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u107 Z2270 107),(R Z6408 u88 88),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3353,Z7537,Z3353,Z3353⟩,(R (R (R (R Z4767 u63 63) u76 76) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z415 65),Z4969,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5545 u114 114),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2660 u99 99),(R (R Z6725 u68 68) u70 70),(R Z2660 u99 99),(R Z2660 u99 99)⟩,Z3647⟩,⟨⟨(R u7 Z720 7),(R Z5120 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1835,(R (R Z5773 u63 63) u127 127),Z1835,Z1835⟩,⟨(R (R (R Z2874 u87 87) u103 103) u120 120),(R Z6889 u70 70),(R (R (R Z2874 u87 87) u103 103) u120 120),(R (R (R Z2874 u87 87) u103 103) u120 120)⟩,Z3868⟩,⟨⟨Z1046,Z5233,Z1046,Z1046⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z6076 u70 70) u99 99),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3116,(R (R Z7132 u28 28) u104 104),Z3116,Z3116⟩,Z4455⟩,⟨⟨Z1358,(R Z5374 u90 90),Z1358,Z1358⟩,⟨Z2323,(R Z6452 u88 88),Z2323,Z2323⟩,⟨Z3422,(R Z7594 u28 28),Z3422,Z3422⟩,(R (R (R Z4793 u76 76) u90 90) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4849 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1427,Z5418,Z1427,Z1427⟩,⟨(R u126 Z2391 126),(R Z6532 u88 88),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3505,(R (R Z7734 u28 28) u99 99),Z3505,Z3505⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z5045 u114 114),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u65 Z1703 65),(R (R Z5631 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u56 Z2685 56),(R Z6794 u68 68),(R u56 Z2685 56),(R u56 Z2685 56)⟩,Z3713⟩,⟨⟨(R u65 Z854 65),(R Z5150 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1920 u69 69) u103 103),(R (R (R Z5856 u63 63) u114 114) u127 127),(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨(R u57 Z2944 57),(R Z6957 u70 70),(R u57 Z2944 57),(R u57 Z2944 57)⟩,Z4079⟩,⟨⟨(R Z1100 u30 30),(R (R Z5276 u63 63) u127 127),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2188,Z6163,Z2188,Z2188⟩,⟨(R u126 Z3200 126),(R (R Z7250 u28 28) u99 99),(R u126 Z3200 126),(R u126 Z3200 126)⟩,Z4643⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4899 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1490,Z5469,Z1490,Z1490⟩,⟨(R u57 Z2509 57),(R Z6604 u99 99),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3566,(R (R Z7762 u28 28) u104 104),Z3566,Z3566⟩⟩,⟨⟨Z603,(R (R (R Z5072 u63 63) u84 84) u127 127),Z603,Z603⟩,⟨Z1756,(R Z5666 u114 114),Z1756,Z1756⟩,⟨Z2752,(R (R Z6830 u68 68) u88 88),Z2752,Z2752⟩,Z3776⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R Z5179 u84 84) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1956,(R Z5976 u68 68),Z1956,Z1956⟩,⟨(R u121 Z2960 121),(R (R Z7022 u70 70) u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4203⟩,⟨⟨(R u7 Z1145 7),(R (R Z5312 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2254,Z6352,Z2254,Z2254⟩,⟨Z3318,Z7499,Z3318,Z3318⟩,(R Z4740 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4927,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1558,(R (R Z5508 u63 63) u127 127),Z1558,Z1558⟩,⟨Z2613,(R Z6681 u104 104),Z2613,Z2613⟩,⟨Z3615,(R Z7848 u104 104),Z3615,Z3615⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R (R Z5096 u84 84) u114 114),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1823,(R Z5732 u114 114),Z1823,Z1823⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z6859 u68 68),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,Z3830⟩,⟨⟨Z974,(R Z5206 u90 90),Z974,Z974⟩,⟨(R u56 Z2042 56),(R Z6028 u68 68),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7097 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,Z4331⟩,⟨⟨(R u121 Z1276 121),(R (R Z5346 u90 90) u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2276 107),Z6416,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3372,(R Z7568 u28 28),Z3372,Z3372⟩,(R Z4776 u76 76)⟩⟩,⟨⟨⟨(R u65 Z424 65),Z4981,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u80 Z1635 80),Z5562,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R Z2665 u99 99),(R (R Z6737 u68 68) u88 88),(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3661⟩,⟨⟨(R u80 (R u72 Z798 72) 80),(R Z5125 u84 84),(R u80 (R u72 Z798 72) 80),(R u80 (R u72 Z798 72) 80)⟩,⟨Z1844,Z5781,Z1844,Z1844⟩,⟨(R u56 Z2882 56),(R Z6893 u70 70),(R u56 Z2882 56),(R u56 Z2882 56)⟩,Z3876⟩,⟨⟨Z1056,(R Z5241 u114 114),Z1056,Z1056⟩,⟨(R u121 Z2128 121),(R Z6094 u70 70),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3120,(R Z7147 u104 104),Z3120,Z3120⟩,(R Z4491 u114 114)⟩,⟨⟨Z1369,(R (R (R Z5381 u63 63) u90 90) u127 127),Z1369,Z1369⟩,⟨Z2332,Z6472,Z2332,Z2332⟩,⟨Z3433,Z7628,Z3433,Z3433⟩,(R Z4803 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4862 u76 76) u114 114),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5436,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2403,(R (R Z6550 u28 28) u104 104),Z2403,Z2403⟩,⟨Z3519,(R (R Z7743 u28 28) u104 104),Z3519,Z3519⟩⟩,⟨⟨Z499,(R (R Z5057 u84 84) u90 90),Z499,Z499⟩,⟨Z1723,(R Z5639 u114 114),Z1723,Z1723⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R Z6799 u68 68) u99 99),(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,Z3733⟩,⟨⟨Z875,(R Z5155 u84 84),Z875,Z875⟩,⟨Z1924,(R (R Z5865 u63 63) u127 127),Z1924,Z1924⟩,⟨(R u57 Z2948 57),(R Z6980 u70 70),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4107⟩,⟨⟨(R (R Z1123 u70 70) u88 88),(R Z5292 u114 114),(R (R Z1123 u70 70) u88 88),(R (R Z1123 u70 70) u88 88)⟩,⟨(R u107 Z2222 107),(R Z6214 u104 104),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u126 Z3204 126),(R Z7309 u88 88),(R u126 Z3204 126),(R u126 Z3204 126)⟩,Z4667⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4905 u84 84) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1498,(R Z5488 u114 114),Z1498,Z1498⟩,⟨(R u121 Z2544 121),Z6626,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3572,(R (R Z7798 u99 99) u104 104),Z3572,Z3572⟩⟩,⟨⟨Z631,(R (R Z5078 u84 84) u90 90),Z631,Z631⟩,⟨(R Z1762 u114 114),(R Z5687 u114 114),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2761,(R (R Z6839 u28 28) u68 68),Z2761,Z2761⟩,Z3783⟩,⟨⟨Z940,(R (R (R Z5186 u63 63) u84 84) u127 127),Z940,Z940⟩,⟨(R Z1975 u70 70),(R (R Z5990 u28 28) u68 68),(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨(R u121 Z2964 121),Z7039,(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4227⟩,⟨⟨Z1183,(R Z5320 u90 90),Z1183,Z1183⟩,⟨Z2258,(R Z6374 u99 99),Z2258,Z2258⟩,⟨Z3323,(R Z7513 u88 88),Z3323,Z3323⟩,(R Z4749 u76 76)⟩⟩,⟨⟨⟨(R Z270 u8 8),(R Z4942 u90 90),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1580,Z5517,Z1580,Z1580⟩,⟨Z2632,(R Z6688 u104 104),Z2632,Z2632⟩,Z3619⟩,⟨⟨(R u80 Z679 80),(R Z5102 u84 84),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1827,(R Z5741 u114 114),Z1827,Z1827⟩,⟨(R u62 Z2792 62),(R (R Z6867 u68 68) u99 99),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3858⟩,⟨⟨Z982,Z5215,Z982,Z982⟩,⟨Z2083,(R Z6032 u70 70),Z2083,Z2083⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7113 u104 104),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,Z4383⟩,⟨⟨(R Z1282 u90 90),(R Z5353 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2285,(R Z6424 u99 99),Z2285,Z2285⟩,⟨Z3380,(R Z7586 u88 88),Z3380,Z3380⟩,(R Z4782 u76 76)⟩⟩,⟨⟨⟨(R u65 Z431 65),(R (R Z5001 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u80 Z1644 80),(R Z5573 u114 114),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2670,(R (R Z6743 u68 68) u104 104),Z2670,Z2670⟩,Z3674⟩,⟨⟨(R u80 (R (R Z807 u76 76) u79 79) 80),(R (R Z5132 u84 84) u114 114),(R u80 (R (R Z807 u76 76) u79 79) 80),(R u80 (R (R Z807 u76 76) u79 79) 80)⟩,⟨(R (R (R Z1867 u68 68) u99 99) u104 104),(R Z5826 u114 114),(R (R (R Z1867 u68 68) u99 99) u104 104),(R (R (R Z1867 u68 68) u99 99) u104 104)⟩,⟨(R u56 Z2891 56),(R Z6897 u70 70),(R u56 Z2891 56),(R u56 Z2891 56)⟩,Z3881⟩,⟨⟨(R (R Z1072 u69 69) u87 87),Z5247,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R Z2159 u46 46),Z6108,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7163 u104 104),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,Z4539⟩,⟨⟨Z1375,(R (R Z5397 u90 90) u114 114),Z1375,Z1375⟩,⟨Z2342,Z6492,Z2342,Z2342⟩,⟨Z3451,(R (R (R Z7690 u28 28) u88 88) u99 99),Z3451,Z3451⟩,(R (R (R Z4812 u63 63) u76 76) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25654 ok25654)
