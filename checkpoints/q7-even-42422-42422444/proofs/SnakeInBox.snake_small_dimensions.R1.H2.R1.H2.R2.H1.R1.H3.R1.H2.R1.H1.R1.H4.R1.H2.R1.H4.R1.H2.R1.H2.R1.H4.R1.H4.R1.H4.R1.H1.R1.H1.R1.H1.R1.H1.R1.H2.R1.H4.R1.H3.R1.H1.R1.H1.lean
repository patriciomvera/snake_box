import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s37002 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 83564762955787) (lf 6051252713483388846100) (lf 155653)) (node (lf 105563922088088) (lf 819738701508034584) (lf 972891879727890468) (lf 105563922088088)) (node (lf 14161600707) (lf 128649974726708) (lf 14161600707) (lf 14161600707)) (node (lf 974899) (lf 909801899774525448) (lf 974899) (lf 974899))) (node (node (lf 1663115) (lf 819749699509993516) (lf 6051252714582900473878) (lf 1663115)) (node (lf 102816082665643) (lf 864785690750451740) (lf 909828291610361904) (lf 102816082665643)) (node (lf 16040714443) (lf 1116992771199860790) (lf 16040714443) (lf 16040714443)) (node (lf 140204243271870) (lf 6493920521460625080328) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 10403111059) (lf 102263910301754) (lf 1044957169407737878) (lf 10403111059)) (node (lf 105564995960976) (lf 136347495645212) (lf 8191264200311683235902) (lf 105564995960976)) (node (lf 52232909938767) (lf 1116998268757835840) (lf 52232909938767) (lf 52232909938767)) (node (lf 3162411) (lf 7453277314084833198088) (lf 3162411) (lf 3162411))) (node (node (lf 7969822190145161560200) (lf 136347495645191) (lf 7453277327278972731424) (lf 7969822190145161560200)) (node (lf 104466155454634) (lf 8634112148975479734316) (lf 104466155454634) (lf 104466155454634)) (node (lf 135805726941383) (lf 128649974726732) (lf 135805726941383) (lf 135805726941383)) (node (lf 3318163) (lf 6051252709085342334988) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597603) (lf 83567984181259) (lf 7453223277486374420500) (lf 1597603)) (node (lf 12013854883) (lf 864774697379168280) (lf 8781442903887011250214) (lf 12013854883)) (node (lf 56630687899719) (lf 1144050653250650164) (lf 56630687899719) (lf 56630687899719)) (node (lf 958517) (lf 792723702222815268) (lf 958517) (lf 958517))) (node (node (lf 253969) (lf 9328721972) (lf 1044925283570057238) (lf 253969)) (node (lf 11068262641749675245580) (lf 100060390408220) (lf 8191246178216592326704) (lf 11068262641749675245580)) (node (lf 1777875) (lf 8486367067296275890234) (lf 1777875) (lf 1777875)) (node (lf 3260681) (lf 7305586267904576503816) (lf 3260681) (lf 3260681))) (node (node (lf 84023517438318590189256710) (lf 105559156588555) (lf 828752501724708890) (lf 84023517438318590189256710)) (node (lf 11363716796102272647188) (lf 94562832252972) (lf 972891882009591878) (lf 11363716796102272647188)) (node (lf 193520556769312) (lf 1053947873035288640) (lf 193520556769312) (lf 193520556769312)) (node (lf 3522869) (lf 7453367386077380771848) (lf 3522869) (lf 3522869))) (node (node (lf 18143888236557) (lf 1117018061242564708) (lf 8191246169420499304480) (lf 18143888236557)) (node (lf 69823216705567) (lf 1144014369366392884) (lf 69823216705567) (lf 69823216705567)) (node (lf 61030076801099) (lf 125351037239382) (lf 61030076801099) (lf 61030076801099)) (node (lf 3424615) (lf 7453232280287582666764) (lf 3424615) (lf 3424615)))) (node (node (node (lf 13221601413) (lf 94567328481308) (lf 1044931880505704468) (lf 13221601413)) (node (lf 125355399856260) (lf 83568924131352) (lf 936856485773213734) (lf 125355399856260)) (node (lf 48933166948361) (lf 100060658991158) (lf 48933166948361) (lf 48933166948361)) (node (lf 17114783927) (lf 909823890007081008) (lf 17114783927) (lf 17114783927))) (node (node (lf 1433759) (lf 139647037456436) (lf 8781442895090918227990) (lf 1433759)) (node (lf 3288719399) (lf 105558888153116) (lf 127556101013566) (lf 3288719399)) (node (lf 52232641372183) (lf 1144016568389910586) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162391) (lf 7305631303900850290696) (lf 3162391) (lf 3162391))) (node (node (lf 48930482233367) (lf 126452897726536) (lf 7453340374375221149722) (lf 48930482233367)) (node (lf 101717107859607) (lf 9150422824656682041388) (lf 1071978771064406110) (lf 101717107859607)) (node (lf 1876069) (lf 6443155528) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 8191327221019652587528) (lf 3350935) (lf 3350935))) (node (node (lf 6375596055) (lf 83568655302680) (lf 828753601907441700) (lf 6375596055)) (node (lf 140200551866543) (lf 105559559241780) (lf 140200551866543) (lf 140200551866543)) (node (lf 7449960527) (lf 136347495694426) (lf 7449960527) (lf 7449960527)) (node (lf 3359091) (lf 936856484028383244) (lf 3359091) (lf 3359091)))) (node (node (node (lf 4899086345) (lf 9328836636) (lf 936859783100186644) (lf 4899086345)) (node (lf 3288653861) (lf 1116976278525394968) (lf 1044957170481479718) (lf 3288653861)) (node (lf 182524098199564) (lf 100061598629942) (lf 182524098199564) (lf 182524098199564)) (node (lf 136904768684216) (lf 15570960507) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 11879456905) (lf 1026920779927552054) (lf 7453376400973216923670) (lf 11879456905)) (node (lf 16040452263) (lf 6040420380) (lf 122059750834270) (lf 16040452263)) (node (lf 16711884953) (lf 9150639005135377612858) (lf 16711884953) (lf 16711884953)) (node (lf 3375389) (lf 1044925282630533128) (lf 3375389) (lf 3375389))) (node (node (lf 101715094462601) (lf 126452897726550) (lf 6493992592248802672672) (lf 101715094462601)) (node (lf 136902151184537) (lf 1116987273641558060) (lf 136902151184537) (lf 136902151184537)) (node (lf 61029808136231) (lf 139646433230920) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490121) (lf 6272568601973985820684) (lf 3490121) (lf 3490121))) (node (node (lf 35736342732825) (lf 837753097467363352) (lf 936845490522554404) (lf 35736342732825)) (node (lf 106115691389089) (lf 6040420404) (lf 106115691389089) (lf 106115691389089)) (node (lf 1076488969238724782) (lf 1117019159478976608) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 3416479) (lf 828744804740546580) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1138821) (lf 83571943833624) (lf 828750302298767380) (lf 1138821)) (node (lf 1335331) (lf 837753098406936600) (lf 1044957170347261988) (lf 1335331)) (node (lf 1613893) (lf 126450683084852) (lf 1613893) (lf 1613893)) (node (lf 811059) (lf 114358605488140) (lf 811059) (lf 811059))) (node (node (lf 24740957888517) (lf 94567328825388) (lf 7305631311597431685142) (lf 24740957888517)) (node (lf 129205167038635) (lf 1026915279751708700) (lf 1071957878195994672) (lf 129205167038635)) (node (lf 1712334) (lf 9150611981338590085174) (lf 1712334) (lf 1712334)) (node (lf 3162371) (lf 936830095480487944) (lf 3162371) (lf 3162371))) (node (node (lf 14161240211) (lf 1035930178205564986) (lf 6125039693076896153626) (lf 14161240211)) (node (lf 3959857203) (lf 128649974775836) (lf 1071971073275052094) (lf 3959857203)) (node (lf 105784551419033653416149022) (lf 1035933474257289280) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3309867) (lf 882806691161735176) (lf 3309867) (lf 3309867))) (node (node (lf 50031738724379) (lf 139646433181703) (lf 891813892027105312) (lf 50031738724379)) (node (lf 855786745484361882) (lf 9371999926323713490988) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 9076870068535266394310) (lf 139646433230924) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3473761) (lf 7010483400919983849484) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1409359877) (lf 83571944144920) (lf 7305658332095684329492) (lf 1409359877)) (node (lf 8338730055520019054755) (lf 9150449835259330035736) (lf 114361558679590) (lf 8338730055520019054755)) (node (lf 98530627489893313900199942) (lf 837769592691966006) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8121147479) (lf 127554355683364) (lf 8121147479) (lf 8121147479))) (node (node (lf 81605370723245044590002182) (lf 5771788299) (lf 7969741119849947774998) (lf 81605370723245044590002182)) (node (lf 1351106279510409228) (lf 100062001020956) (lf 8191264192615101841456) (lf 1351106279510409228)) (node (lf 1728661) (lf 102260621770810) (lf 1728661) (lf 1728661)) (node (lf 3244301) (lf 8191029983444245594120) (lf 3244301) (lf 3244301))) (node (node (lf 100615582834835) (lf 1116998269764829248) (lf 7305658335394219212826) (lf 100615582834835)) (node (lf 30239992635415) (lf 94564442865708) (lf 8191327255104513048646) (lf 30239992635415)) (node (lf 7181492323) (lf 9371972915721065496640) (lf 7181492323) (lf 7181492323)) (node (lf 3473719) (lf 7969885227341442498568) (lf 3473719) (lf 3473719))) (node (node (lf 1279039888305635340) (lf 1144040757645852683) (lf 8191264183819008819232) (lf 1279039888305635340)) (node (lf 96114251527134608588390430) (lf 102260353220660) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 13355992209000575352874) (lf 1035953265466703958) (lf 13355992209000575352874) (lf 13355992209000575352874)) (node (lf 3391851) (lf 7969759128750899150860) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1105927) (lf 100064618266652) (lf 999900282278887444) (lf 1105927)) (node (lf 6912532515) (lf 1116976278525280280) (lf 7969885243834116915238) (lf 6912532515)) (node (lf 1663051) (lf 1026920777310076982) (lf 1663051) (lf 1663051)) (node (lf 1693419988264583256) (lf 127555160940592) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1187857) (lf 864791188308672523) (lf 114361558548502) (lf 1187857)) (node (lf 4228243499) (lf 1053947873035026460) (lf 972885284000301124) (lf 4228243499)) (node (lf 1777753) (lf 1116994970223067194) (lf 1777753) (lf 1777753)) (node (lf 3293463) (lf 8191075019440519381000) (lf 3293463) (lf 3293463))) (node (node (lf 48929945329673) (lf 136348770959432) (lf 936857584479551514) (lf 48929945329673)) (node (lf 105015642841239) (lf 864785692898099244) (lf 1071984269562069086) (lf 105015642841239)) (node (lf 1603345245796859940) (lf 136347495612488) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 3473729) (lf 5534689831825006821388) (lf 3473729) (lf 3473729))) (node (node (lf 12819112095) (lf 1035911484024258584) (lf 7969741127546529169444) (lf 12819112095)) (node (lf 9371810785588751548574) (lf 1116998268757737524) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 8523735087) (lf 1117018059967332442) (lf 8523735087) (lf 8523735087)) (node (lf 3252619) (lf 8191264172823892541452) (lf 3252619) (lf 3252619)))) (node (node (node (lf 684626317392527492) (lf 6442680331) (lf 127557308678164) (lf 684626317392527492)) (node (lf 162730942447652) (lf 1053925882802733080) (lf 909828291207708714) (lf 162730942447652)) (node (lf 5302214727) (lf 1053942375477067830) (lf 5302214727) (lf 5302214727)) (node (lf 1007675) (lf 5682227753418909384712) (lf 1007675) (lf 1007675))) (node (node (lf 14027202705) (lf 1053942377691824182) (lf 1044943975268007958) (lf 14027202705)) (node (lf 4362477613) (lf 128649974611996) (lf 127557845844056) (lf 4362477613)) (node (lf 12765696389844703002698) (lf 105558888218688) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3522845) (lf 7231871349203642138632) (lf 3522845) (lf 3522845))) (node (node (lf 101715094446217) (lf 136348502523990) (lf 8191093047033168429088) (lf 101715094446217)) (node (lf 136352328261784) (lf 1144008871808516140) (lf 136352328261784) (lf 136352328261784)) (node (lf 131407277777123) (lf 1053968763756265544) (lf 131407277777123) (lf 131407277777123)) (node (lf 3490125) (lf 6051225687487578062860) (lf 3490125) (lf 3490125))) (node (node (lf 53330676293661) (lf 83568655499288) (lf 909828290805055524) (lf 53330676293661)) (node (lf 106115624272032) (lf 136347495530548) (lf 106115624272032) (lf 106115624272032)) (node (lf 3014766) (lf 1144050653250650208) (lf 3014766) (lf 3014766)) (node (lf 3539325) (lf 7969669061156398088212) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1204359) (lf 819738704393715736) (lf 7453205263087864905748) (lf 1204359)) (node (lf 3422871587) (lf 837753100017549336) (lf 1044928583178731558) (lf 3422871587)) (node (lf 55530505150469) (lf 1053967664244621364) (lf 55530505150469) (lf 55530505150469)) (node (lf 2023635) (lf 114359276625942) (lf 2023635) (lf 2023635))) (node (node (lf 80999653353768227677749252) (lf 1116987274916986924) (lf 8191075027137100775446) (lf 80999653353768227677749252)) (node (lf 8633913991695816810634) (lf 4832264220) (lf 7969849220534656024624) (lf 8633913991695816810634)) (node (lf 14027440272) (lf 9150639002936354357302) (lf 14027440272) (lf 14027440272)) (node (lf 3449251) (lf 5682272789415183171592) (lf 3449251) (lf 3449251))) (node (node (lf 29139004465157) (lf 1144016568389681163) (lf 7231844337501482516506) (lf 29139004465157)) (node (lf 12550856883) (lf 1144039658134208540) (lf 936857587298123844) (lf 12550856883)) (node (lf 139652943691934) (lf 105559559454784) (lf 139652943691934) (lf 139652943691934)) (node (lf 3457325) (lf 972878683709308936) (lf 3457325) (lf 3457325))) (node (node (lf 85232590831888008332066826) (lf 126452897726560) (lf 127555698163744) (lf 85232590831888008332066826)) (node (lf 35738356211759) (lf 100060658843700) (lf 35738356211759) (lf 35738356211759)) (node (lf 9076870068535266164902) (lf 1144040757645852748) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375461) (lf 936836692818788364) (lf 3375461) (lf 3375461)))) (node (node (node (lf 4630618117) (lf 83569326358539) (lf 8191102047635353419796) (lf 4630618117)) (node (lf 3557072901) (lf 83568924098584) (lf 1071957877524906022) (lf 3557072901)) (node (lf 113263053914246) (lf 864791188845625398) (lf 113263053914246) (lf 113263053914246)) (node (lf 8523800631) (lf 114360350318630) (lf 8523800631) (lf 8523800631))) (node (node (lf 1433745) (lf 9328869428) (lf 828755799991205910) (lf 1433745)) (node (lf 97318390243469) (lf 1116992771199516700) (lf 999913478297468976) (lf 97318390243469)) (node (lf 14564237461) (lf 1144016568389795898) (lf 14564237461) (lf 14564237461)) (node (lf 3211535) (lf 7010456377123196321800) (lf 3211535) (lf 3211535))) (node (node (lf 819738705199775878) (lf 1144019866924613643) (lf 6494019610548032061466) (lf 819738705199775878)) (node (lf 11437512784544503578646) (lf 1144008871808237612) (lf 1071984267951456326) (lf 11437512784544503578646)) (node (lf 15772459235) (lf 9372062987713613070400) (lf 15772459235) (lf 15772459235)) (node (lf 3440955) (lf 7969903241739952013320) (lf 3440955) (lf 3440955))) (node (node (lf 2214846491) (lf 1144042957541720170) (lf 999913477223727136) (lf 2214846491)) (node (lf 140200686117051) (lf 1035930175722176564) (lf 140200686117051) (lf 140200686117051)) (node (lf 130857656139978) (lf 1117019159478976598) (lf 130857656139978) (lf 130857656139978)) (node (lf 3285391) (lf 7453277316283856453644) (lf 3285391) (lf 3285391)))) (node (node (node (lf 581639) (lf 102263909990428) (lf 7453367392674450538516) (lf 581639)) (node (lf 100617059360931) (lf 1035911484024733720) (lf 7969903258232626429990) (lf 100617059360931)) (node (lf 58829979623499) (lf 1144014369366540342) (lf 58829979623499) (lf 58829979623499)) (node (lf 136905775456473) (lf 15570763899) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 2214731785) (lf 100061329932299) (lf 1071957876451164182) (lf 2214731785)) (node (lf 11879702699) (lf 5771952156) (lf 999907981276201030) (lf 11879702699)) (node (lf 66526426882121) (lf 1053944574500405306) (lf 66526426882121) (lf 66526426882121)) (node (lf 3473689) (lf 6493992579054663139336) (lf 3473689) (lf 3473689))) (node (node (lf 10330573015638421454856) (lf 136347495530507) (lf 1044946174559731738) (lf 10330573015638421454856)) (node (lf 9076653869361651925158) (lf 9371810775139363586092) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 128108474179749) (lf 126450683035720) (lf 128108474179749) (lf 128108474179749)) (node (lf 3195205) (lf 7010429357724455305228) (lf 3195205) (lf 3195205))) (node (node (lf 14966579355) (lf 774702702281457688) (lf 7010528450110397169700) (lf 14966579355)) (node (lf 1581121) (lf 6040387636) (lf 1581121) (lf 1581121)) (node (lf 131407411994831) (lf 1144040757645852762) (lf 131407411994831) (lf 131407411994831)) (node (lf 3449251) (lf 1071971069919608844) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1138699) (lf 128649974218763) (lf 8781650059574266019860) (lf 1138699)) (node (lf 1400875) (lf 9150611964845915668504) (lf 936857585553293354) (lf 1400875)) (node (lf 7449731143) (lf 1026920777310224438) (lf 7449731143) (lf 7449731143)) (node (lf 14093884496544902529118) (lf 6493884492663606050824) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1812111379) (lf 1144014370239397942) (lf 1044946174291296278) (lf 1812111379)) (node (lf 532529) (lf 125351037157404) (lf 130857454469230) (lf 532529)) (node (lf 104576584825607806998102042) (lf 1035933474257174592) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3277089) (lf 7969741112153366380552) (lf 3277089) (lf 3277089))) (node (node (lf 119307817394313) (lf 139646433148939) (lf 7453232291282698944544) (lf 119307817394313)) (node (lf 11585104751532957909034) (lf 1053936877918961708) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 131407277777095) (lf 1144042956669141064) (lf 131407277777095) (lf 131407277777095)) (node (lf 3178841) (lf 828747003226963980) (lf 3178841) (lf 3178841))) (node (node (lf 87045020344130017658339344) (lf 1035911484024455192) (lf 1071957877390688292) (lf 87045020344130017658339344)) (node (lf 1597507) (lf 125351037157428) (lf 1597507) (lf 1597507)) (node (lf 3014704) (lf 9150639028225121796196) (lf 3014704) (lf 3014704)) (node (lf 3441023) (lf 6125012668180596998164) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1335435) (lf 864774700399067160) (lf 1044923084412551188) (lf 1335435)) (node (lf 11476967587) (lf 9150422813661565763608) (lf 7453277330577507614758) (lf 11476967587)) (node (lf 125357547602052) (lf 1117019159478976564) (lf 125357547602052) (lf 125357547602052)) (node (lf 1728691) (lf 765699905435287584) (lf 1728691) (lf 1728691))) (node (node (lf 79174300680324) (lf 102263909990452) (lf 6493992586751244533782) (lf 79174300680324)) (node (lf 26941055131685) (lf 6442876956) (lf 7969876242132420296752) (lf 26941055131685)) (node (lf 5839151123) (lf 864793388808405050) (lf 5839151123) (lf 5839151123)) (node (lf 3383707) (lf 6272568599774962565128) (lf 3383707) (lf 3383707))) (node (node (lf 83572884127876) (lf 105558217064459) (lf 7969714100451206758426) (lf 83572884127876)) (node (lf 12550824083) (lf 1144050653250650140) (lf 127557309071428) (lf 12550824083)) (node (lf 193520556818520) (lf 1116998268757950528) (lf 193520556818520) (lf 193520556818520)) (node (lf 3391797) (lf 936853185225015304) (lf 3391797) (lf 3391797))) (node (node (lf 102265185853578) (lf 136347495694347) (lf 7305793446681575456800) (lf 102265185853578)) (node (lf 69823350956063) (lf 1026920777309929524) (lf 69823350956063) (lf 69823350956063)) (node (lf 15638249700) (lf 126450683035734) (lf 15638249700) (lf 15638249700)) (node (lf 3506533) (lf 7010501415318493364236) (lf 3506533) (lf 3506533)))) (node (node (node (lf 11074084997) (lf 1035911486507892760) (lf 7010555462912068419604) (lf 11074084997)) (node (lf 125905692565637) (lf 1053925882802536472) (lf 8191210143922015158310) (lf 125905692565637)) (node (lf 1035941177349128326) (lf 8412580088802280210486) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 17114800375) (lf 101166881873968) (lf 17114800375) (lf 17114800375))) (node (node (lf 1695883) (lf 126450682724363) (lf 7453277321781414592534) (lf 1695883)) (node (lf 95119165653132) (lf 102260621656092) (lf 909831590682116158) (lf 95119165653132)) (node (lf 52232775721031) (lf 102261024538682) (lf 52232775721031) (lf 52232775721031)) (node (lf 3178773) (lf 6125039683181291503624) (lf 3178773) (lf 3178773))) (node (node (lf 18143619768341) (lf 9328869448) (lf 909828290133966874) (lf 18143619768341)) (node (lf 101717107957911) (lf 819749696624312364) (lf 999917878491463768) (lf 101717107957911)) (node (lf 15504007363) (lf 128649974612040) (lf 15504007363) (lf 15504007363)) (node (lf 3211583) (lf 972891877848842248) (lf 3211583) (lf 3211583))) (node (node (lf 2080595991) (lf 819738698689249304) (lf 1044953871543894048) (lf 2080595991)) (node (lf 140200686117023) (lf 105557948629044) (lf 140200686117023) (lf 140200686117023)) (node (lf 1071985919098699946) (lf 1144050653250650198) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3457393) (lf 114361558466572) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1630343) (lf 9328721948) (lf 7969885233938512265236) (lf 1630343)) (node (lf 1035923583015338118) (lf 83569326899224) (lf 999913477626380326) (lf 1035923583015338118)) (node (lf 128656485138570) (lf 1035927976699068470) (lf 128656485138570) (lf 128656485138570)) (node (lf 136905708339416) (lf 118761215402072) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 10805715085) (lf 100064886997046) (lf 7969849206241004863510) (lf 10805715085)) (node (lf 11745452199) (lf 126450682888220) (lf 999910180299456586) (lf 11745452199)) (node (lf 53332287234073) (lf 9150611983537613340730) (lf 53332287234073) (lf 53332287234073)) (node (lf 3195163) (lf 7453223270889304653832) (lf 3195163) (lf 3195163))) (node (node (lf 101715094462613) (lf 9060483158) (lf 8191327230915257237530) (lf 101715094462613)) (node (lf 9076653868811560468630) (lf 94564443029548) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 125909249589412) (lf 125351037239368) (lf 125909249589412) (lf 125909249589412)) (node (lf 3260743) (lf 7969660049559096819724) (lf 3260743) (lf 3260743))) (node (node (lf 8191210140627843104918) (lf 8412490000317058220056) (lf 828759099465662500) (lf 8191210140627843104918)) (node (lf 1441187619047604256) (lf 128649974579252) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 140203773452495) (lf 1035953265466703968) (lf 140203773452495) (lf 140203773452495)) (node (lf 3187075) (lf 6051207677487115059220) (lf 3187075) (lf 3187075)))) (node (node (node (lf 614411) (lf 136348770959388) (lf 828747003898052630) (lf 614411)) (node (lf 90067113590792198824411146) (lf 9371981900930087698456) (lf 1044953872214982698) (lf 90067113590792198824411146)) (node (lf 14966989007) (lf 1144014369366687798) (lf 14966989007) (lf 14966989007)) (node (lf 140204310388959) (lf 5682263782215928414216) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10134659219) (lf 102263641784378) (lf 127557308694550) (lf 10134659219)) (node (lf 864788446912544912) (lf 6443188252) (lf 7969885257028256448574) (lf 864788446912544912)) (node (lf 69825498701915) (lf 105558888251456) (lf 69825498701915) (lf 69825498701915)) (node (lf 3408169) (lf 7010528434717234380808) (lf 3408169) (lf 3408169))) (node (node (lf 7969714099905612644488) (lf 9328918618) (lf 7305676353091263610912) (lf 7969714099905612644488)) (node (lf 105015911276715) (lf 1035922479141093420) (lf 105015911276715) (lf 105015911276715)) (node (lf 128108608413863) (lf 136347495612492) (lf 128108608413863) (lf 128108608413863)) (node (lf 3473755) (lf 7453178237092054122508) (lf 3473755) (lf 3473755))) (node (node (lf 106113677910169) (lf 6863008534118911098904) (lf 7969885242734605287460) (lf 106113677910169)) (node (lf 13624713411) (lf 139646433148980) (lf 13624713411) (lf 13624713411)) (node (lf 958515) (lf 9371999958209550696550) (lf 958515) (lf 958515)) (node (lf 9060286475) (lf 7305604288900155785236) (lf 9060286475) (lf 9060286475)))))) (node (node (node (node (node (lf 286739) (lf 83572212072472) (lf 6125039689778361270292) (lf 286739)) (node (lf 105563922088080) (lf 8412535036313332006936) (lf 999913477492162596) (lf 105563922088080)) (node (lf 15235342531) (lf 136347495645236) (lf 15235342531) (lf 15235342531)) (node (lf 1007715) (lf 114358337101832) (lf 1007715) (lf 1007715))) (node (node (lf 1155085) (lf 837764092583575563) (lf 6125039690877872898070) (lf 1155085)) (node (lf 129204361732267) (lf 94562832187420) (lf 114361558761520) (lf 129204361732267)) (node (lf 14966972615) (lf 1144014369366736950) (lf 14966972615) (lf 14966972615)) (node (lf 140204243140798) (lf 828743704423596040) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 12013723795) (lf 1026922976333217803) (lf 8781650060673777647638) (lf 12013723795)) (node (lf 105564995944592) (lf 139646433181724) (lf 8781560010671462629438) (lf 105564995944592)) (node (lf 69825364451415) (lf 105559156768832) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195179) (lf 936845488643506184) (lf 3195179) (lf 3195179))) (node (node (lf 1269787) (lf 136348502523994) (lf 936845490254118944) (lf 1269787)) (node (lf 104466155454618) (lf 9150620983040286703660) (lf 104466155454618) (lf 104466155454618)) (node (lf 135805726941351) (lf 136347495645260) (lf 135805726941351) (lf 135805726941351)) (node (lf 3375457) (lf 6125039685380314759180) (lf 3375457) (lf 3375457)))) (node (node (node (lf 7158066364012550996100) (lf 83571944112152) (lf 936838892378947604) (lf 7158066364012550996100)) (node (lf 15235080355) (lf 864774697781821464) (lf 882806693175001126) (lf 15235080355)) (node (lf 47834057990211) (lf 837769591081353270) (lf 47834057990211) (lf 47834057990211)) (node (lf 2023543) (lf 792723702625468452) (lf 2023543) (lf 2023543))) (node (node (lf 385041) (lf 5100699659) (lf 6494001593950499291158) (lf 385041)) (node (lf 1351106279510458404) (lf 100060658843676) (lf 1044943977012838448) (lf 1351106279510458404)) (node (lf 14564352197) (lf 9150449853951027707962) (lf 14564352197) (lf 14564352197)) (node (lf 3326217) (lf 7453160220494521352200) (lf 3326217) (lf 3326217))) (node (node (lf 84023517546408279848181766) (lf 105562445135936) (lf 7453223280784909303834) (lf 84023517546408279848181766)) (node (lf 1387172460461588500) (lf 94563100688428) (lf 999913479773864006) (lf 1387172460461588500)) (node (lf 1859683) (lf 1116998268757999680) (lf 1859683) (lf 1859683)) (node (lf 3359031) (lf 936856483759947784) (lf 3359031) (lf 3359031))) (node (node (lf 15944730714125) (lf 1053968765970890854) (lf 1044943975939096608) (lf 15944730714125)) (node (lf 69823216672815) (lf 864793387331960884) (lf 69823216672815) (lf 69823216672815)) (node (lf 61030076604459) (lf 126450683084886) (lf 61030076604459) (lf 61030076604459)) (node (lf 3457383) (lf 8781397853597086302220) (lf 3457383) (lf 3457383)))) (node (node (node (lf 11074183301) (lf 9060122652) (lf 909828289731313684) (lf 11074183301)) (node (lf 1026915284114751620) (lf 83569326784536) (lf 7969876236634862157862) (lf 1026915284114751620)) (node (lf 1477229061188665412) (lf 100061330079798) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 16577781943) (lf 114361021407280) (lf 16577781943) (lf 16577781943))) (node (node (lf 1695903) (lf 837769595309211702) (lf 855785094336987158) (lf 1695903)) (node (lf 4228259887) (lf 105559156588572) (lf 1071961177267748926) (lf 4228259887)) (node (lf 103367511432038939215151174) (lf 102261024571450) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3211543) (lf 7453205256490795139080) (lf 3211543) (lf 3211543))) (node (node (lf 48929945346057) (lf 128651921014856) (lf 8781505947684724785178) (lf 48929945346057)) (node (lf 135802102669479) (lf 864785691287486508) (lf 130857454665838) (lf 135802102669479)) (node (lf 1603345245797105732) (lf 125351037157448) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3375425) (lf 1044953869933281288) (lf 3375425) (lf 3375425))) (node (node (lf 6375858207) (lf 83568923738136) (lf 7305658340891777351716) (lf 6375858207)) (node (lf 140200551833759) (lf 1026926274868150324) (lf 140200551833759) (lf 140200551833759)) (node (lf 7449960495) (lf 139646433230938) (lf 7449960495) (lf 7449960495)) (node (lf 3424627) (lf 936857583540027404) (lf 3424627) (lf 3424627)))) (node (node (node (lf 4899151881) (lf 6040027147) (lf 8191264177221939052564) (lf 4899151881)) (node (lf 2617548809) (lf 1143997876692271128) (lf 1071984265803972646) (lf 2617548809)) (node (lf 1495237412451287052) (lf 100062001283126) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1040507) (lf 130855843307630) (lf 1040507) (lf 1040507))) (node (node (lf 14026940553) (lf 1035927978913873974) (lf 936857584211116054) (lf 14026940553)) (node (lf 16040583343) (lf 6443073564) (lf 15570960568) (lf 16040583343)) (node (lf 16644776088) (lf 9371999934020294885434) (lf 16644776088) (lf 16644776088)) (node (lf 3440925) (lf 6272640657369000624136) (lf 3440925) (lf 3440925))) (node (node (lf 119307280507017) (lf 126450683002891) (lf 7305649331493499338784) (lf 119307280507017)) (node (lf 105565532897432) (lf 1026915279752052780) (lf 105565532897432) (lf 105565532897432)) (node (lf 13208400242012121219142) (lf 1035953265466703944) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3375437) (lf 6493929530858903093260) (lf 3375437) (lf 3375437))) (node (node (lf 53328528777241) (lf 864774695634239512) (lf 7969786163542802956324) (lf 53328528777241)) (node (lf 106115691323553) (lf 6443073588) (lf 106115691323553) (lf 106115691323553)) (node (lf 1144045712696787118) (lf 1144040757645852768) (lf 1144045712696787118) (lf 1144045712696787118)) (node (lf 3441021) (lf 7010438369321756573716) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1204357) (lf 83572212269080) (lf 7010483405318030360596) (lf 1204357)) (node (lf 2617548835) (lf 837753098675372056) (lf 1071984265669754916) (lf 2617548835)) (node (lf 42336097181763) (lf 128649974775860) (lf 42336097181763) (lf 42336097181763)) (node (lf 679987) (lf 114358605537292) (lf 679987) (lf 679987))) (node (node (lf 42333143932933) (lf 94564040146955) (lf 7453205264187376533526) (lf 42333143932933)) (node (lf 129205167022243) (lf 1116987273641295900) (lf 7305766433879904206896) (lf 129205167022243)) (node (lf 14027440272) (lf 9371972910223507357750) (lf 14027440272) (lf 14027440272)) (node (lf 3195139) (lf 7969660047360073564168) (lf 3195139) (lf 3195139))) (node (node (lf 1220629) (lf 1053944576715079738) (lf 6272613645666841002010) (lf 1220629)) (node (lf 3557187619) (lf 136347495694364) (lf 8191327250706466537534) (lf 3557187619)) (node (lf 17047478478) (lf 1053947873035206720) (lf 17047478478) (lf 17047478478)) (node (lf 3375405) (lf 891813890416492552) (lf 3375405) (lf 3375405))) (node (node (lf 50031738740763) (lf 139646433181707) (lf 909828290536620064) (lf 50031738740763)) (node (lf 1564735) (lf 9372062976718496792620) (lf 1564735) (lf 1564735)) (node (lf 9076870068535266394278) (lf 1117018059967332428) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3490145) (lf 7231844329804901122060) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4630585349) (lf 83568923705355) (lf 7453232284685629177876) (lf 4630585349)) (node (lf 1351717) (lf 9371810764144247308312) (lf 972878685722574886) (lf 1351717)) (node (lf 98531217785703672605851654) (lf 8412553067204515938358) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121147447) (lf 792724801734443046) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187979) (lf 9328836660) (lf 8191102048734865047574) (lf 1187979)) (node (lf 97318390292645) (lf 1026920777309929500) (lf 1044946176036126768) (lf 97318390292645)) (node (lf 14161584277) (lf 102261024423994) (lf 14161584277) (lf 14161584277)) (node (lf 3260685) (lf 1044917586049024008) (lf 3260685) (lf 3260685))) (node (node (lf 100615985504407) (lf 1116998268757737483) (lf 7453232287984164061210) (lf 100615985504407)) (node (lf 34638307581975) (lf 1026915279751774252) (lf 1044953874094030918) (lf 34638307581975)) (node (lf 7181459523) (lf 9150620994035402981440) (lf 7181459523) (lf 7181459523)) (node (lf 3522871) (lf 8191246156226359771144) (lf 3522871) (lf 3522871))) (node (node (lf 1279038238836817932) (lf 1117021358502264839) (lf 1044946174962384928) (lf 1279038238836817932)) (node (lf 96114251522628260181950494) (lf 102260621656116) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 13355992207350703931434) (lf 1117018059967332438) (lf 13355992207350703931434) (lf 13355992207350703931434)) (node (lf 3441003) (lf 828759097855049740) (lf 3441003) (lf 3441003)))) (node (node (node (lf 73735) (lf 100059182235659) (lf 127555698065428) (lf 73735)) (node (lf 6912598055) (lf 83568924213272) (lf 8191246172719034187814) (lf 6912598055)) (node (lf 50033081294923) (lf 1035927976699035702) (lf 50033081294923) (lf 50033081294923)) (node (lf 206716307161204) (lf 1071953476190060592) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1140957193) (lf 100064618414134) (lf 972878684648833046) (lf 1140957193)) (node (lf 7449468971) (lf 1116998268757737500) (lf 127556503666756) (lf 7449468971)) (node (lf 53332287348809) (lf 1144016568389943354) (lf 53332287348809) (lf 53332287348809)) (node (lf 3326231) (lf 1044923083607244808) (lf 3326231) (lf 3326231))) (node (node (lf 48930482233353) (lf 139647037456456) (lf 936859783502839834) (lf 48930482233353)) (node (lf 105015642742935) (lf 8412580083304722071596) (lf 105015642742935) (lf 105015642742935)) (node (lf 128108474425541) (lf 139646433149000) (lf 128108474425541) (lf 128108474425541)) (node (lf 3506497) (lf 6051198665889813790732) (lf 3506497) (lf 3506497))) (node (node (lf 14966595743) (lf 1053925882802176024) (lf 1044926384021225508) (lf 14966595743)) (node (lf 9371810785588751483038) (lf 1144019866924613684) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 69826438324327) (lf 1144039658134208602) (lf 69826438324327) (lf 69826438324327)) (node (lf 3375481) (lf 972891878117277708) (lf 3375481) (lf 3375481)))) (node (node (node (lf 79174032212100) (lf 9328918556) (lf 1071971070456479764) (lf 79174032212100)) (node (lf 162730271342600) (lf 1116976278525444120) (lf 999900283755282474) (lf 162730271342600)) (node (lf 6375989323) (lf 1116992771199778870) (lf 6375989323) (lf 6375989323)) (node (lf 25502367860) (lf 5903588682303826657288) (lf 25502367860) (lf 25502367860))) (node (node (lf 7674638256168252833928) (lf 1116992772206690358) (lf 8781541974282720559126) (lf 7674638256168252833928)) (node (lf 401453) (lf 136347495530524) (lf 1071975470918910040) (lf 401453)) (node (lf 12765696389844703002650) (lf 105559156654144) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3178785) (lf 7305658325498614562824) (lf 3178785) (lf 3178785))) (node (node (lf 119307280490633) (lf 136347495612427) (lf 1044925284241145888) (lf 119307280490633)) (node (lf 1531963) (lf 94564443177004) (lf 1531963) (lf 1531963)) (node (lf 128108608643271) (lf 1117019159478976584) (lf 128108608643271) (lf 128108608643271)) (node (lf 3359063) (lf 6125012663782550487052) (lf 3359063) (lf 3359063))) (node (node (lf 35736342700049) (lf 83568923934744) (lf 114361558663204) (lf 35736342700049)) (node (lf 106115624206496) (lf 139646433067060) (lf 106115624206496) (lf 106115624206496)) (node (lf 24696963120) (lf 8634112179761805312100) (lf 24696963120) (lf 24696963120)) (node (lf 3359103) (lf 8191029990041315360788) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1335431) (lf 837753102634795032) (lf 936836693355659284) (lf 1335431)) (node (lf 6644097059) (lf 8412553050711841521688) (lf 8781415882289246978086) (lf 6644097059)) (node (lf 11953940561512800755716) (lf 1117018059967332404) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 2023603) (lf 765696606900404250) (lf 2023603) (lf 2023603))) (node (node (lf 81000834017446539126980612) (lf 100064618266676) (lf 1044923084546768918) (lf 81000834017446539126980612)) (node (lf 8633913990596238000266) (lf 5100699676) (lf 7305793455477668479024) (lf 8633913990596238000266)) (node (lf 1712272) (lf 9371999931821271629878) (lf 1712272) (lf 1712272)) (node (lf 3482023) (lf 5903633718300100444168) (lf 3482023) (lf 3482023))) (node (node (lf 83417800140907063963435012) (lf 1144016569262653498) (lf 7305631313796454940698) (lf 83417800140907063963435012)) (node (lf 12282388643) (lf 1117019159478976540) (lf 936859786321412164) (lf 12282388643)) (node (lf 139652943691934) (lf 1026926274868363328) (lf 139652943691934) (lf 139652943691934)) (node (lf 3506477) (lf 999900281473581064) (lf 3506477) (lf 3506477))) (node (node (lf 85232590957989897477251082) (lf 126450683084811) (lf 7305766425083811184672) (lf 85232590957989897477251082)) (node (lf 35738356211743) (lf 100061329932340) (lf 35738356211743) (lf 35738356211743)) (node (lf 9076870067985174806694) (lf 1144050653250650188) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391845) (lf 7969714092754625363980) (lf 3391845) (lf 3391845)))) (node (node (node (lf 2483200005) (lf 83572212629528) (lf 1044926382947483668) (lf 2483200005)) (node (lf 6778429477) (lf 83569326751768) (lf 7305766428382346068006) (lf 6778429477)) (node (lf 1035941177349128326) (lf 864791189785149494) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7986798679) (lf 114360350367782) (lf 7986798679) (lf 7986798679))) (node (node (lf 1695889) (lf 6442876935) (lf 7453250300183650320406) (lf 1695889)) (node (lf 96768634470564) (lf 1144014369366392860) (lf 127557308907568) (lf 96768634470564)) (node (lf 1613973) (lf 102260621803578) (lf 1613973) (lf 1613973)) (node (lf 3244303) (lf 7453178234893030866952) (lf 3244303) (lf 3244303))) (node (node (lf 819742003801809030) (lf 9060401224) (lf 828755800259641370) (lf 819742003801809030)) (node (lf 11437512780695877238806) (lf 819749695013699628) (lf 972891882278027338) (lf 11437512780695877238806)) (node (lf 15369789635) (lf 5771984968) (lf 15369789635) (lf 15369789635)) (node (lf 3473723) (lf 8191264170624869285896) (lf 3473723) (lf 3473723))) (node (node (lf 2214846487) (lf 1144050653854679160) (lf 127557308776480) (lf 2214846487)) (node (lf 106115691372703) (lf 1053944574500094004) (lf 106115691372703) (lf 106115691372703)) (node (lf 130857656139946) (lf 1144040757645852758) (lf 130857656139946) (lf 130857656139946)) (node (lf 3375473) (lf 7969786150348663422988) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1122439) (lf 105562176487452) (lf 936856484565254164) (lf 1122439)) (node (lf 127005875298467) (lf 1053925882802651160) (lf 8191264187117543702566) (lf 127005875298467)) (node (lf 129206509461699) (lf 100061598548022) (lf 129206509461699) (lf 129206509461699)) (node (lf 136905775456441) (lf 130854232694894) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3288473609) (lf 100064886964278) (lf 7305766419586253045782) (lf 3288473609)) (node (lf 11879702695) (lf 6040387612) (lf 127556637884486) (lf 11879702695)) (node (lf 48934106505241) (lf 1116994970223116346) (lf 48934106505241) (lf 48934106505241)) (node (lf 3490073) (lf 828752500516749320) (lf 3490073) (lf 3490073))) (node (node (lf 10330573015638421438472) (lf 136348770959436) (lf 8781559990880253329434) (lf 10330573015638421438472)) (node (lf 9076653869361651925142) (lf 94563100852268) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 127558718603460) (lf 128649974726728) (lf 127558718603460) (lf 127558718603460)) (node (lf 3162439) (lf 7305577262904345001996) (lf 3162439) (lf 3162439))) (node (node (lf 12819095703) (lf 7084324427007554584600) (lf 7453250307880231714852) (lf 12819095703)) (node (lf 35738356162593) (lf 6443040820) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407411994799) (lf 1117021358502264922) (lf 131407411994799) (lf 131407411994799)) (node (lf 3473785) (lf 1044953870201716748) (lf 3473785) (lf 3473785)))) (node (node (node (lf 106507) (lf 128652189450268) (lf 5903651740395191353366) (lf 106507)) (node (lf 32438747504683) (lf 9371972893730832941080) (lf 936859784576581674) (lf 32438747504683)) (node (lf 7449862223) (lf 1035927976699183158) (lf 7449862223) (lf 7449862223)) (node (lf 14093884496544902529086) (lf 7453115184498247565320) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1812127763) (lf 864793392096739386) (lf 8781559988681230073878) (lf 1812127763)) (node (lf 4362477585) (lf 126450683002908) (lf 936856487383826494) (lf 4362477585)) (node (lf 1826911) (lf 1053947873035092032) (lf 1826911) (lf 1826911)) (node (lf 3227943) (lf 8191102041038283653128) (lf 3227943) (lf 3227943))) (node (node (lf 119309428072601) (lf 139647305891926) (lf 8191102054232423186464) (lf 119309428072601)) (node (lf 11585104751532957909018) (lf 1116987273641672748) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 131407277777063) (lf 1144050653250650184) (lf 131407277777063) (lf 131407277777063)) (node (lf 3359067) (lf 7010456379322219577356) (lf 3359067) (lf 3359067))) (node (node (lf 87046200935750735069642768) (lf 1053925882802372632) (lf 7453340379872779288612) (lf 87046200935750735069642768)) (node (lf 4765294659) (lf 126450683002932) (lf 4765294659) (lf 4765294659)) (node (lf 974965) (lf 9371999957110039068772) (lf 974965) (lf 974965)) (node (lf 3473791) (lf 6272586620770541846548) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1597579) (lf 864774695634010123) (lf 6125057704176870785044) (lf 1597579)) (node (lf 12013838499) (lf 9371783742546483036184) (lf 7969786164642314584102) (lf 12013838499)) (node (lf 1630279) (lf 1144040757645852724) (lf 1630279) (lf 1630279)) (node (lf 135255098540210) (lf 792721503199559712) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 94567664820362) (lf 105562176487476) (lf 7453223278585886048278) (lf 94567664820362)) (node (lf 26941055131661) (lf 125351036878876) (lf 7453376415266868084784) (lf 26941055131661)) (node (lf 6107586627) (lf 864793389076840506) (lf 6107586627) (lf 6107586627)) (node (lf 3178761) (lf 6493929528659879837704) (lf 3178761) (lf 3178761))) (node (node (lf 1237015) (lf 105562176667712) (lf 6125057707475405668378) (lf 1237015)) (node (lf 837769598262853778) (lf 819749693805723692) (lf 1071971073677705284) (lf 837769598262853778)) (node (lf 1585320401457315872) (lf 1144019866924826688) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3424565) (lf 7969849198544423469064) (lf 3424565) (lf 3424565))) (node (node (lf 102264984453258) (lf 139646433230859) (lf 936856485370560544) (lf 102264984453258)) (node (lf 34638576148527) (lf 1035927976698888244) (lf 34638576148527) (lf 34638576148527)) (node (lf 16644907238) (lf 128649974726742) (lf 16644907238) (lf 16644907238)) (node (lf 3539301) (lf 7453223273088327909388) (lf 3539301) (lf 3539301)))) (node (node (node (lf 13221568645) (lf 1116976279532273688) (lf 7305703368091958116372) (lf 13221568645)) (node (lf 94569074278532) (lf 1116976278525247512) (lf 1044939578295173158) (lf 94569074278532)) (node (lf 48933166964805) (lf 8486367065097252634678) (lf 48933166964805) (lf 48933166964805)) (node (lf 16712130791) (lf 101166881923120) (lf 16712130791) (lf 16712130791))) (node (node (lf 1302663) (lf 126453166161972) (lf 936845489583030294) (lf 1302663)) (node (lf 96768634421388) (lf 102261024309276) (lf 114361961480254) (lf 96768634421388)) (node (lf 52232775720983) (lf 1026922976333447226) (lf 52232775720983) (lf 52232775720983)) (node (lf 3195157) (lf 6272613635771236352008) (lf 3195157) (lf 3195157))) (node (node (lf 13745439023113) (lf 9060483144) (lf 114361558581274) (lf 13745439023113)) (node (lf 105015777091751) (lf 8412535047308448284716) (lf 127557846040664) (lf 105015777091751)) (node (lf 15504007331) (lf 136347495530568) (lf 15504007331) (lf 15504007331)) (node (lf 3244351) (lf 999913475613114376) (lf 3244351) (lf 3244351))) (node (node (lf 4228112411) (lf 837753097467166744) (lf 1044957170078826528) (lf 4228112411)) (node (lf 105015911309487) (lf 105558217064500) (lf 105015911309487) (lf 105015911309487)) (node (lf 1957999) (lf 125351037239386) (lf 1957999) (lf 1957999)) (node (lf 3482023) (lf 999900281742016524) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1122313) (lf 5100503051) (lf 8191246162823429537812) (lf 1122313)) (node (lf 1035927981061849222) (lf 1026904284635807768) (lf 127557308825638) (lf 1035927981061849222)) (node (lf 42336231399437) (lf 1053942375476985910) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905708339384) (lf 118761215451224) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 11879456909) (lf 100064618610742) (lf 8191210135125922136086) (lf 11879456909)) (node (lf 12819226795) (lf 136347495497756) (lf 127556906319946) (lf 12819226795)) (node (lf 66526963769369) (lf 9371972912422530613306) (lf 66526963769369) (lf 66526963769369)) (node (lf 3244315) (lf 936838891573641224) (lf 3244315) (lf 3244315))) (node (node (lf 88520954929289) (lf 6443155467) (lf 1044953871141240858) (lf 88520954929289)) (node (lf 106115288719513) (lf 1116987273641525292) (lf 106115288719513) (lf 106115288719513)) (node (lf 127558718357668) (lf 126450683084872) (lf 127558718357668) (lf 127558718357668)) (node (lf 3342663) (lf 5682272791614206427148) (lf 3342663) (lf 3342663))) (node (node (lf 1318945) (lf 8486276976612030644248) (lf 7010555471708161441828) (lf 1318945)) (node (lf 1441187619047604256) (lf 136347495497780) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 140203773452463) (lf 1117018059967332448) (lf 140203773452463) (lf 140203773452463)) (node (lf 3219847) (lf 6124994653782087483412) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1155211) (lf 139647037456412) (lf 7453178242589612261398) (lf 1155211)) (node (lf 90068884478223274941366282) (lf 9150638986443679940632) (lf 855785096081817648) (lf 90068884478223274941366282)) (node (lf 16040730831) (lf 1026920777310273590) (lf 16040730831) (lf 16040730831)) (node (lf 140204310388927) (lf 5903624711100845686792) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10403094675) (lf 102260353220619) (lf 1071971070590697494) (lf 10403094675)) (node (lf 105564995961004) (lf 125351037190172) (lf 8191246185913173721150) (lf 105564995961004)) (node (lf 53332690001999) (lf 105559156686912) (lf 53332690001999) (lf 53332690001999)) (node (lf 3424553) (lf 7453250292487068925960) (lf 3424553) (lf 3424553))) (node (node (lf 7969822190145161576596) (lf 125351037190155) (lf 7453250305681208459296) (lf 7969822190145161576596)) (node (lf 105015911276699) (lf 1116987273641721900) (lf 105015911276699) (lf 105015911276699)) (node (lf 131407143526599) (lf 6443188300) (lf 131407143526599) (lf 131407143526599)) (node (lf 3490139) (lf 936833394283855884) (lf 3490139) (lf 3490139))) (node (node (lf 106113677861009) (lf 819738699897421848) (lf 8191246171619522560036) (lf 106113677861009)) (node (lf 14161584323) (lf 6443188276) (lf 14161584323) (lf 14161584323)) (node (lf 1007735) (lf 9372063008604333998182) (lf 1007735) (lf 1007735)) (node (lf 9328869383) (lf 7453178241490100633620) (lf 9328869383) (lf 9328869383)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 774702707851493400) (lf 6272613642368306118676) (lf 77978150488493595035746308)) (node (lf 864779649745617040) (lf 9150404799263056248856) (lf 127557308809252) (lf 864779649745617040)) (node (lf 14161633475) (lf 139646433181748) (lf 14161633475) (lf 14161633475)) (node (lf 1007667) (lf 792710508083281932) (lf 1007667) (lf 1007667))) (node (node (lf 24740957921293) (lf 837764098019508268) (lf 6272613643467817746454) (lf 24740957921293)) (node (lf 102815948431523) (lf 94564040146972) (lf 972878686393663536) (lf 102815948431523)) (node (lf 16040714439) (lf 8486529194683838267446) (lf 16040714439) (lf 16040714439)) (node (lf 140203706269886) (lf 7010429355525432049672) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 14161207443) (lf 1026922978950807610) (lf 1071984264730230806) (lf 14161207443)) (node (lf 1466419) (lf 125351037239324) (lf 972891881472720958) (lf 1466419)) (node (lf 69825364451407) (lf 105559559422016) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244331) (lf 7969786148149640167432) (lf 3244331) (lf 3244331))) (node (node (lf 32437539397651) (lf 136347495645195) (lf 7969786161343779700768) (lf 32437539397651)) (node (lf 104466155389082) (lf 9371981911925203976236) (lf 104466155389082) (lf 104466155389082)) (node (lf 131407143297191) (lf 139646433181772) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408225) (lf 6272613637970259607564) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1089541) (lf 83568655269899) (lf 7969732111551181389844) (lf 1089541)) (node (lf 12013887651) (lf 8412580072309605793816) (lf 891813892429758502) (lf 12013887651)) (node (lf 56630151012419) (lf 837769592020877366) (lf 56630151012419) (lf 56630151012419)) (node (lf 8523817079) (lf 101166076616740) (lf 8523817079) (lf 8523817079))) (node (node (lf 385055) (lf 5771788295) (lf 7010510428015306260502) (lf 385055)) (node (lf 1351106279510458380) (lf 100061329932316) (lf 936859784979234864) (lf 1351106279510458380)) (node (lf 14564352149) (lf 102259682246714) (lf 14564352149) (lf 14564352149)) (node (lf 3178765) (lf 936831194992132104) (lf 3178765) (lf 3178765))) (node (node (lf 84023517546408279781031942) (lf 105559559241739) (lf 7969732114849716273178) (lf 84023517546408279781031942)) (node (lf 1499191) (lf 94563771777068) (lf 127557309087814) (lf 1499191)) (node (lf 6913040483) (lf 1144019866924875840) (lf 6913040483) (lf 6913040483)) (node (lf 3408183) (lf 7453376393276635529224) (lf 3408183) (lf 3408183))) (node (node (lf 18143888187405) (lf 1117019159478976523) (lf 8781541979780278698016) (lf 18143888187405)) (node (lf 96111964126363120197550110) (lf 102259413696564) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 13355992209000575549514) (lf 136347495694422) (lf 13355992209000575549514) (lf 13355992209000575549514)) (node (lf 3539303) (lf 828755799320117260) (lf 3539303) (lf 3539303)))) (node (node (node (lf 13221666949) (lf 3489890315) (lf 114361558532116) (lf 13221666949)) (node (lf 125355869642884) (lf 1026904284635693080) (lf 7453376409769309945894) (lf 125355869642884)) (node (lf 1477229061188665352) (lf 100061598515254) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 1144050661371723958) (lf 114361021456432) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 1695919) (lf 837769590141796363) (lf 891813891356016662) (lf 1695919)) (node (lf 7449485359) (lf 105559559241756) (lf 891820490707484740) (lf 7449485359)) (node (lf 103367511432038939215151126) (lf 1026922976333479994) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227927) (lf 936836692550352904) (lf 3227927) (lf 3227927))) (node (node (lf 18143619751945) (lf 128652189450312) (lf 7453367395972985421850) (lf 18143619751945)) (node (lf 135802102669463) (lf 864785692227010604) (lf 1044957173836922968) (lf 135802102669463)) (node (lf 1603345245797105700) (lf 126450683002952) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3408193) (lf 8781650052977196253192) (lf 3408193) (lf 3408193))) (node (node (lf 10805829787) (lf 83569326391320) (lf 7453232293481722200100) (lf 10805829787)) (node (lf 7084410014100092207262) (lf 1035933474257109044) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 8523735143) (lf 1035953265466703962) (lf 8523735143) (lf 8523735143)) (node (lf 3473779) (lf 8781541968785162420236) (lf 3473779) (lf 3473779)))) (node (node (node (lf 79791760533807327459983364) (lf 9328869404) (lf 8781559987581718446100) (lf 79791760533807327459983364)) (node (lf 3288653833) (lf 1026904284635856920) (lf 7453277332776530870314) (lf 3288653833)) (node (lf 182524098150412) (lf 1026920777310191670) (lf 182524098150412) (lf 182524098150412)) (node (lf 1007723) (lf 1071978764957499486) (lf 1007723) (lf 1007723))) (node (node (lf 11879587985) (lf 1035927979182309430) (lf 7969885235038023893014) (lf 11879587985)) (node (lf 1450033) (lf 125351037075484) (lf 130855843856494) (lf 1450033)) (node (lf 52232909905947) (lf 9372062984415078187066) (lf 52232909905947) (lf 52232909905947)) (node (lf 3473693) (lf 6494001586253917896712) (lf 3473693) (lf 3473693))) (node (node (lf 88520954912905) (lf 126453166162006) (lf 7453223284083444187168) (lf 88520954912905)) (node (lf 136352328261814) (lf 1035922479141011500) (lf 136352328261814) (lf 136352328261814)) (node (lf 13208400242012121219110) (lf 1117018059967332424) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3391821) (lf 7453160222693544607756) (lf 3391821) (lf 3391821))) (node (node (lf 35736342732817) (lf 83567715975192) (lf 1044931881579446308) (lf 35736342732817)) (node (lf 106115288670369) (lf 126450682921012) (lf 106115288670369) (lf 106115288670369)) (node (lf 1144045712428351662) (lf 1117021358502264928) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 3473789) (lf 7453160227091591118868) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1335429) (lf 819738704125280280) (lf 7231844334202947633172) (lf 1335429)) (node (lf 2885984291) (lf 837753099346460696) (lf 6494019617145101828134) (lf 2885984291)) (node (lf 55530505150531) (lf 136347495694388) (lf 55530505150531) (lf 55530505150531)) (node (lf 111830139851395718072385586) (lf 999876090942701580) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 42334217674757) (lf 94567328858156) (lf 936836693489877014) (lf 42334217674757)) (node (lf 6862972516324592599178) (lf 100059182432284) (lf 7453340386469849055280) (lf 6862972516324592599178)) (node (lf 14027440272) (lf 9150620988537844842550) (lf 14027440272) (lf 14027440272)) (node (lf 3227907) (lf 8191020976244990836744) (lf 3227907) (lf 3227907))) (node (node (lf 29139004465171) (lf 1116994971229945914) (lf 828750302701420570) (lf 29139004465171)) (node (lf 3557187603) (lf 139646433230876) (lf 1044953873557159998) (lf 3557187603)) (node (lf 14966964382) (lf 1116998268757917760) (lf 14966964382) (lf 14966964382)) (node (lf 3391789) (lf 909828288926007304) (lf 3391789) (lf 3391789))) (node (node (lf 50031738707987) (lf 139647305891930) (lf 114361558630432) (lf 50031738707987)) (node (lf 35738356244535) (lf 837769590141796404) (lf 35738356244535) (lf 35738356244535)) (node (lf 8781695141208057757862) (lf 1144039658134208588) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3514795) (lf 7305631306099873546252) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1409392645) (lf 83572212580376) (lf 936839991890591764) (lf 1409392645)) (node (lf 3557138469) (lf 83567984574488) (lf 999900283486847014) (lf 3557138469)) (node (lf 98531217821735768226848774) (lf 8486340043499488362550) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8523800679) (lf 909818392046288934) (lf 8523800679) (lf 8523800679))) (node (node (lf 1187975) (lf 9060433972) (lf 1044926383081701398) (lf 1187975)) (node (lf 97318390292621) (lf 1035927976698888220) (lf 8781560002974881234992) (lf 97318390292621)) (node (lf 1777861) (lf 1035930175722291258) (lf 1777861) (lf 1777861)) (node (lf 3293453) (lf 5903651732698609958920) (lf 3293453) (lf 3293453))) (node (node (lf 6715326495144419672198) (lf 1116998270033264704) (lf 1044926383350136858) (lf 6715326495144419672198)) (node (lf 65425170161687) (lf 1035922479140732972) (lf 8781623065464292442182) (lf 65425170161687)) (node (lf 7181459491) (lf 9371981922920320254016) (lf 7181459491) (lf 7181459491)) (node (lf 3359035) (lf 1044943974328483848) (lf 3359035) (lf 3359035))) (node (node (lf 1279039888305586188) (lf 1117021359509012586) (lf 8781559994178788212768) (lf 1279039888305586188)) (node (lf 106115691405495) (lf 102261024309300) (lf 106115691405495) (lf 106115691405495)) (node (lf 131407411962027) (lf 1144039658134208598) (lf 131407411962027) (lf 131407411962027)) (node (lf 3457387) (lf 7010555458514021908492) (lf 3457387) (lf 3457387)))) (node (node (node (lf 188423) (lf 100064886702108) (lf 7453340371076686266388) (lf 188423)) (node (lf 6912663591) (lf 83569326866456) (lf 1044943976341749798) (lf 6912663591)) (node (lf 50032947060803) (lf 1053942375476953142) (lf 50032947060803) (lf 50032947060803)) (node (lf 1693419988264583256) (lf 13960151157) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 2214731789) (lf 100064886882358) (lf 999900282413105174) (lf 2214731789)) (node (lf 4228243495) (lf 1144019866924613660) (lf 114362498351174) (lf 4228243495)) (node (lf 66526963769431) (lf 1026922976333529146) (lf 66526963769431) (lf 66526963769431)) (node (lf 3408153) (lf 6125057697579801018376) (lf 3408153) (lf 3408153))) (node (node (lf 10330573015638421454868) (lf 126450682920971) (lf 7969903251635556663322) (lf 10330573015638421454868)) (node (lf 135802505322647) (lf 8633941012189639344172) (lf 135802505322647) (lf 135802505322647)) (node (lf 128108474425509) (lf 6443188296) (lf 128108474425509) (lf 128108474425509)) (node (lf 3522881) (lf 6124985642184786214924) (lf 3522881) (lf 3522881))) (node (node (lf 10671579287) (lf 1116976278524887064) (lf 6494019616045590200356) (lf 10671579287)) (node (lf 9371810785588483047582) (lf 5100863540) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 69826438291535) (lf 1053968763756265562) (lf 69826438291535) (lf 69826438291535)) (node (lf 3408249) (lf 999913475881549836) (lf 3408249) (lf 3408249)))) (node (node (node (lf 83572078723204) (lf 125353654517788) (lf 8191327227616722354196) (lf 83572078723204)) (node (lf 162730942447624) (lf 1143997876692320280) (lf 127555698245674) (lf 162730942447624)) (node (lf 7449731147) (lf 1144014369366655030) (lf 7449731147) (lf 7449731147)) (node (lf 2089087) (lf 6051162634893771505672) (lf 2089087) (lf 2089087))) (node (node (lf 1204243) (lf 1116992772475125814) (lf 936859783234404374) (lf 1204243)) (node (lf 4362477613) (lf 6040502300) (lf 127558248497246) (lf 4362477613)) (node (lf 12765696389844702937114) (lf 105559559307328) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3211553) (lf 7453232278088559411208) (lf 3211553) (lf 3211553))) (node (node (lf 119309428007061) (lf 136348770959446) (lf 6494001599448057430048) (lf 119309428007061)) (node (lf 34638576050203) (lf 1026915279752085548) (lf 34638576050203) (lf 34638576050203)) (node (lf 128108608643239) (lf 1144040757645852744) (lf 128108608643239) (lf 128108608643239)) (node (lf 3408215) (lf 6272586616372495335436) (lf 3408215) (lf 3408215))) (node (node (lf 53330676293657) (lf 83569326587928) (lf 999900283352629284) (lf 53330676293657)) (node (lf 869299194036617376) (lf 6040502324) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 24696963120) (lf 9150621013826612281444) (lf 24696963120) (lf 24696963120)) (node (lf 3383707) (lf 1044917586854330388) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1597575) (lf 837753097467133963) (lf 7969714097152671875092) (lf 1597575)) (node (lf 6644129827) (lf 8486340027006813945880) (lf 828759099599880230) (lf 6644129827)) (node (lf 15369543875) (lf 1144039658134208564) (lf 15369543875) (lf 15369543875)) (node (lf 1859795) (lf 101165405528090) (lf 1859795) (lf 1859795))) (node (node (lf 95117487743109) (lf 100064886702132) (lf 6125057705276382412822) (lf 95117487743109)) (node (lf 8633913991695749628042) (lf 5771788316) (lf 7453367408067613327408) (lf 8633913991695749628042)) (node (lf 1728595) (lf 9372062982216054931510) (lf 1728595) (lf 1728595)) (node (lf 3514795) (lf 6051207670890045292552) (lf 3514795) (lf 3514795))) (node (node (lf 10182728842672787832836) (lf 105562176553024) (lf 7453205266386399789082) (lf 10182728842672787832836)) (node (lf 12282388627) (lf 1144040757645852700) (lf 972891881875374148) (lf 12282388627)) (node (lf 139652943691934) (lf 1035933474257322048) (lf 139652943691934) (lf 139652943691934)) (node (lf 3522861) (lf 127555697967112) (lf 3522861) (lf 3522861))) (node (node (lf 85232590957989897410068490) (lf 136347495694343) (lf 7453340377673756033056) (lf 85232590957989897410068490)) (node (lf 69823350956087) (lf 100061598367796) (lf 69823350956087) (lf 69823350956087)) (node (lf 136904835916005) (lf 6443188310) (lf 136904835916005) (lf 136904835916005)) (node (lf 3424613) (lf 6272631652368769122316) (lf 3424613) (lf 3424613)))) (node (node (node (lf 9463472261) (lf 1026904284635267083) (lf 8781397857995132813332) (lf 9463472261)) (node (lf 55528894341157) (lf 1026904284635660312) (lf 7453340380972290916390) (lf 55528894341157)) (node (lf 126457193447558) (lf 864791190053584950) (lf 126457193447558) (lf 126457193447558)) (node (lf 7986798647) (lf 1071947978631921702) (lf 7986798647) (lf 7986798647))) (node (node (lf 1302667) (lf 9328918580) (lf 828759098526138390) (lf 1302667)) (node (lf 792728653582860428) (lf 102259413696540) (lf 8191327243009885143088) (lf 792728653582860428)) (node (lf 118761350267028) (lf 102261024456762) (lf 118761350267028) (lf 118761350267028)) (node (lf 3260687) (lf 936833394015420424) (lf 3260687) (lf 3260687))) (node (node (lf 819742003734659206) (lf 9328836680) (lf 7453250302382673575962) (lf 819742003734659206)) (node (lf 105015777091763) (lf 819749695953223724) (lf 127557309120586) (lf 105015777091763)) (node (lf 15369789603) (lf 6040420424) (lf 15369789603) (lf 15369789603)) (node (lf 3506491) (lf 1044946173351772168) (lf 3506491) (lf 3506491))) (node (node (lf 4228128799) (lf 774702701744455704) (lf 1071971071261786144) (lf 4228128799)) (node (lf 140200686117047) (lf 1116994970222805044) (lf 140200686117047) (lf 140200686117047)) (node (lf 130857655943338) (lf 1117021358502264918) (lf 130857655943338) (lf 130857655943338)) (node (lf 3408241) (lf 1044931879968833548) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1237127) (lf 105557411463179) (lf 7453376399873705295892) (lf 1237127)) (node (lf 127005875364007) (lf 1116976278525362200) (lf 1044946175365038118) (lf 127005875364007)) (node (lf 113263322349706) (lf 100062001201206) (lf 113263322349706) (lf 113263322349706)) (node (lf 136905775325369) (lf 999903578733396030) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3288604689) (lf 100064618561590) (lf 7453340372176197894166) (lf 3288604689)) (node (lf 12819243183) (lf 6443040796) (lf 114362766786634) (lf 12819243183)) (node (lf 66526426882073) (lf 1144016568389992506) (lf 66526426882073) (lf 66526426882073)) (node (lf 3522841) (lf 7231862342004387381256) (lf 3522841) (lf 3522841))) (node (node (lf 88520954929301) (lf 6040502283) (lf 999913476821073946) (lf 88520954929301)) (node (lf 9076626847213796245654) (lf 94563771940908) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 127558718603428) (lf 136347495645256) (lf 127558718603428) (lf 127558718603428)) (node (lf 3211591) (lf 7453151215494289850380) (lf 3211591) (lf 3211591))) (node (node (lf 14966579351) (lf 774702703623634968) (lf 936842191987621924) (lf 14966579351)) (node (lf 175926223028272) (lf 125351037042740) (lf 175926223028272) (lf 175926223028272)) (node (lf 140203773485263) (lf 1144042956669141082) (lf 140203773485263) (lf 140203773485263)) (node (lf 3506553) (lf 5682272796012252938260) (lf 3506553) (lf 3506553)))) (node (node (node (lf 221195) (lf 136348502523932) (lf 6051225692985136201750) (lf 221195)) (node (lf 32438613270563) (lf 8634112137980363456536) (lf 7969903260431649685546) (lf 32438613270563)) (node (lf 14027448523) (lf 1053942375477100598) (lf 14027448523) (lf 14027448523)) (node (lf 14093884496544902398014) (lf 936825697433911304) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 3422740499) (lf 102263641669690) (lf 972891878788366358) (lf 3422740499)) (node (lf 106114751783085) (lf 136347495612444) (lf 7453376422963449479230) (lf 106114751783085)) (node (lf 53332690034775) (lf 1116998268757803072) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260711) (lf 1044926382142177288) (lf 3260711) (lf 3260711))) (node (node (lf 119309428007049) (lf 6443188231) (lf 1044926383752790048) (lf 119309428007049)) (node (lf 11585104751532957843482) (lf 1144008871808548908) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 135805324288199) (lf 6443155532) (lf 135805324288199) (lf 135805324288199)) (node (lf 3391835) (lf 7231817308207136849932) (lf 3391835) (lf 3391835))) (node (node (lf 87046201075363972919820304) (lf 1116976278525083672) (lf 8191237164420267802660) (lf 87046201075363972919820304)) (node (lf 5033746499) (lf 128649974693940) (lf 5033746499) (lf 5033746499)) (node (lf 958563) (lf 9372063007504822370404) (lf 958563) (lf 958563)) (node (lf 3506559) (lf 7010456383720266088468) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1335443) (lf 83571943997464) (lf 6493992585651732906004) (lf 1335443)) (node (lf 15235063971) (lf 864774696171208728) (lf 8191147093527231856678) (lf 15235063971)) (node (lf 43435608825923) (lf 1117021358502264884) (lf 43435608825923) (lf 43435608825923)) (node (lf 991349) (lf 792721503602212896) (lf 991349) (lf 991349))) (node (node (lf 94567463469188) (lf 105557411659787) (lf 7969732112650693017622) (lf 94567463469188)) (node (lf 24741897609229) (lf 136347495333916) (lf 936857585955946544) (lf 24741897609229)) (node (lf 1728707) (lf 864793389479493690) (lf 1728707) (lf 1728707)) (node (lf 3211529) (lf 828744803935240200) (lf 3211529) (lf 3211529))) (node (node (lf 47832447000599) (lf 105558888153099) (lf 6272631660065350516762) (lf 47832447000599)) (node (lf 1387172460461703204) (lf 837764092583641132) (lf 1044953873959813188) (lf 1387172460461703204)) (node (lf 193520556818464) (lf 1026926274868412480) (lf 193520556818464) (lf 193520556818464)) (node (lf 3473717) (lf 8191210127429340741640) (lf 3473717) (lf 3473717))) (node (node (lf 837756402512576650) (lf 139647305891936) (lf 936857584882204704) (lf 837756402512576650)) (node (lf 34638576148511) (lf 1053942375476805684) (lf 34638576148511) (lf 34638576148511)) (node (lf 16644907236) (lf 136347495645270) (lf 16644907236) (lf 16644907236)) (node (lf 3359079) (lf 936838891842076684) (lf 3359079) (lf 3359079)))) (node (node (node (lf 10000375941) (lf 1143997877296545816) (lf 7453277320681902964756) (lf 10000375941)) (node (lf 125355869642914) (lf 1143997876692123672) (lf 8781505954281794551846) (lf 125355869642914)) (node (lf 40136939708425) (lf 8633941017687197483062) (lf 40136939708425) (lf 40136939708425)) (node (lf 16712130743) (lf 891809491094913072) (lf 16712130743) (lf 16712130743))) (node (node (lf 1433735) (lf 136348502523956) (lf 7969786155846221561878) (lf 1433735)) (node (lf 1433647) (lf 1026922976333217820) (lf 972881985465417790) (lf 1433647)) (node (lf 48934106488855) (lf 1035930175722405946) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227925) (lf 6493974564656153624584) (lf 3227925) (lf 3227925))) (node (node (lf 48929945346069) (lf 9328918600) (lf 999900282681540634) (lf 48929945346069)) (node (lf 105015777091735) (lf 9150404810258172526636) (lf 1071975472529522776) (lf 105015777091735)) (node (lf 15772442819) (lf 139646433067080) (lf 15772442819) (lf 15772442819)) (node (lf 3277119) (lf 127557308579848) (lf 3277119) (lf 3277119))) (node (node (lf 6375596059) (lf 83567715778584) (lf 6272640672762163413028) (lf 6375596059)) (node (lf 105015911309471) (lf 105558888153140) (lf 105015911309471) (lf 105015911309471)) (node (lf 7449960551) (lf 126450683084890) (lf 7449960551) (lf 7449960551)) (node (lf 3506545) (lf 127555697999884) (lf 3506545) (lf 3506545)))) (node (node (node (lf 4899020805) (lf 9328754716) (lf 1044943975133790228) (lf 4899020805)) (node (lf 1035927981531652230) (lf 1035911484024766488) (lf 8191327237512327004198) (lf 1035927981531652230)) (node (lf 182524098199620) (lf 1116992771199696950) (lf 182524098199620) (lf 182524098199620)) (node (lf 136905708208312) (lf 122059750285406) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 14026940557) (lf 100062001020939) (lf 7453367393773962166294) (lf 14026940557)) (node (lf 16040452267) (lf 139646433034268) (lf 1071967774337515594) (lf 16040452267)) (node (lf 66526426767385) (lf 9150620990736868098106) (lf 66526426767385) (lf 66526426767385)) (node (lf 3277083) (lf 7969732104954111623176) (lf 3277083) (lf 3277083))) (node (node (lf 101715631349911) (lf 9328918614) (lf 6125057710773940551712) (lf 101715631349911)) (node (lf 136902151184567) (lf 1144008871808401452) (lf 136902151184567) (lf 136902151184567)) (node (lf 1892455) (lf 128649974775880) (lf 1892455) (lf 1892455)) (node (lf 3424585) (lf 5903633720499123699724) (lf 3424585) (lf 3424585))) (node (node (lf 35736342749213) (lf 9150359763266782461976) (lf 7305703376888051138596) (lf 35736342749213)) (node (lf 175926222913568) (lf 139646433034292) (lf 175926222913568) (lf 175926222913568)) (node (lf 1144045712696983758) (lf 1144039658134208608) (lf 1144045712696983758) (lf 1144045712696983758)) (node (lf 3375485) (lf 6272568606372032331796) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1269899) (lf 139646432673803) (lf 936833394954944534) (lf 1269899)) (node (lf 90068884532267570048622602) (lf 9372062965723380514840) (lf 882806693846089776) (lf 90068884532267570048622602)) (node (lf 13893198023) (lf 1035927976699232310) (lf 13893198023) (lf 13893198023)) (node (lf 140203773386943) (lf 6051198663690790535176) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12013707411) (lf 102263910219834) (lf 8191327228716233981974) (lf 12013707411)) (node (lf 97318457409680) (lf 126450683035676) (lf 1044943977952362558) (lf 97318457409680)) (node (lf 69825498701911) (lf 105559559340096) (lf 69825498701911) (lf 69825498701911)) (node (lf 3457321) (lf 828759097586614280) (lf 3457321) (lf 3457321))) (node (node (lf 7969822186296669536392) (lf 126450683035659) (lf 7010555469509138186272) (lf 7969822186296669536392)) (node (lf 105015911211163) (lf 9150611975841031946284) (lf 105015911211163) (lf 105015911211163)) (node (lf 131407143526567) (lf 125351037190220) (lf 131407143526567) (lf 131407143526567)) (node (lf 3539291) (lf 7969687071156861091852) (lf 3539291) (lf 3539291))) (node (node (lf 864779649745617040) (lf 819738700836945944) (lf 1044943976207532068) (lf 864779649745617040)) (node (lf 15235326147) (lf 125351037190196) (lf 15235326147) (lf 15235326147)) (node (lf 974947) (lf 9372063010803357253738) (lf 974947) (lf 974947)) (node (lf 136348770959367) (lf 936833394820726804) (lf 136348770959367) (lf 136348770959367)))))) (node (node (node (node (node (lf 1106053) (lf 83566373568519) (lf 6493974571253223391252) (lf 1106053)) (node (lf 105563922038928) (lf 7084387477402337886232) (lf 8191327236412815376420) (lf 105563922038928)) (node (lf 15235375299) (lf 125351037239348) (lf 15235375299) (lf 15235375299)) (node (lf 811091) (lf 792710508485935116) (lf 811091) (lf 811091))) (node (node (lf 42334217707533) (lf 864785690750451723) (lf 828750302432985110) (lf 42334217707533)) (node (lf 129204227498147) (lf 94564442800156) (lf 127555698294832) (lf 129204227498147)) (node (lf 16040845519) (lf 8634103147273783115830) (lf 16040845519) (lf 16040845519)) (node (lf 1148553160883421374) (lf 7453151213295266594824) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 12013756563) (lf 1035930175722176523) (lf 6051252716781923729434) (lf 12013756563)) (node (lf 3691421747) (lf 126450683084828) (lf 999913479236993086) (lf 3691421747)) (node (lf 69825364418639) (lf 1026926274868330560) (lf 69825364418639) (lf 69825364418639)) (node (lf 3260715) (lf 1044931879700398088) (lf 3260715) (lf 3260715))) (node (node (lf 50029725442067) (lf 136348770959450) (lf 1044931881311010848) (lf 50029725442067)) (node (lf 102816283967642) (lf 9150638997438796218412) (lf 102816283967642) (lf 102816283967642)) (node (lf 135805189808295) (lf 136347495694412) (lf 135805189808295) (lf 135805189808295)) (node (lf 3440993) (lf 828750301761896460) (lf 3440993) (lf 3440993)))) (node (node (node (lf 872488965) (lf 83572212547608) (lf 6494001592850987663380) (lf 872488965)) (node (lf 15235113123) (lf 8633941001194523066392) (lf 909828290939273254) (lf 15235113123)) (node (lf 56630687948871) (lf 837769592289312822) (lf 56630687948871) (lf 56630687948871)) (node (lf 8121147495) (lf 114360216150052) (lf 8121147495) (lf 8121147495))) (node (node (lf 647215) (lf 9060401204) (lf 7453232285785140805654) (lf 647215)) (node (lf 1351104630041640972) (lf 100061598367772) (lf 7969903263730184568880) (lf 1351104630041640972)) (node (lf 1728709) (lf 102260353335354) (lf 1728709) (lf 1728709)) (node (lf 3195149) (lf 7969669054559328321544) (lf 3195149) (lf 3195149))) (node (node (lf 87421443301523) (lf 1035933474257109003) (lf 828753601236353050) (lf 87421443301523)) (node (lf 34638307680279) (lf 94564040212524) (lf 1071971073811923014) (lf 34638307680279)) (node (lf 7181475939) (lf 9150611986836148224064) (lf 7181475939) (lf 7181475939)) (node (lf 3424567) (lf 936857583271591944) (lf 3424567) (lf 3424567))) (node (node (lf 1279039888305635348) (lf 1117019160754192486) (lf 936859783905493024) (lf 1279039888305635348)) (node (lf 96114251527134608856825886) (lf 102259682132020) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 13355992209000575549482) (lf 139646433230934) (lf 13355992209000575549482) (lf 13355992209000575549482)) (node (lf 3359083) (lf 7453250294686092181516) (lf 3359083) (lf 3359083)))) (node (node (node (lf 13221798021) (lf 9328558108) (lf 972878684514615316) (lf 13221798021)) (node (lf 1368103) (lf 1035911484024651800) (lf 936857585284857894) (lf 1368103)) (node (lf 1477229061188648968) (lf 100062001168438) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 2039929) (lf 972874284387729456) (lf 2039929) (lf 2039929))) (node (node (lf 7600842271574581133446) (lf 837769595577647158) (lf 909828289865531414) (lf 7600842271574581133446)) (node (lf 3154468903) (lf 1026926274868150300) (lf 114362364133444) (lf 3154468903)) (node (lf 103367511432038939215052822) (lf 1053944574500356154) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3277079) (lf 7969714090555602108424) (lf 3277079) (lf 3277079))) (node (node (lf 48930482233365) (lf 136348502523976) (lf 7453376403172240179226) (lf 48930482233365)) (node (lf 105015642841255) (lf 864785692495446060) (lf 8781650096957661364312) (lf 105015642841255)) (node (lf 13134604253569890156580) (lf 128649974693960) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3440961) (lf 1071984263790706696) (lf 3440961) (lf 3440961))) (node (node (lf 10805829783) (lf 1026904284635299864) (lf 936839992964333604) (lf 10805829783)) (node (lf 9371810785588751548590) (lf 1053947873035026484) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 8523735119) (lf 1053967664244621402) (lf 8523735119) (lf 8523735119)) (node (lf 3539315) (lf 936859782563315724) (lf 3539315) (lf 3539315)))) (node (node (node (lf 684626317392527492) (lf 9060483100) (lf 972891878654148628) (lf 684626317392527492)) (node (lf 3288637449) (lf 1035911484024815640) (lf 7969786166841337839658) (lf 3288637449)) (node (lf 1695823) (lf 1035927976699150390) (lf 1695823) (lf 1695823)) (node (lf 1007707) (lf 5460866824533992112136) (lf 1007707) (lf 1007707))) (node (node (lf 14027071633) (lf 1053942377423388726) (lf 8191246163922941165590) (lf 14027071633)) (node (lf 4362477615) (lf 126450682920988) (lf 999917876880851032) (lf 4362477615)) (node (lf 52232909840411) (lf 105558217130048) (lf 52232909840411) (lf 52232909840411)) (node (lf 3490077) (lf 828753600028393480) (lf 3490077) (lf 3490077))) (node (node (lf 101715631349909) (lf 128652189450326) (lf 7969732118148251156512) (lf 101715631349909)) (node (lf 136351858475160) (lf 1116987273641639980) (lf 136351858475160) (lf 136351858475160)) (node (lf 13208400242012120989734) (lf 1144039658134208584) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3457357) (lf 936831195260567564) (lf 3457357) (lf 3457357))) (node (node (lf 53328528777233) (lf 83567984410648) (lf 891813892295540772) (lf 53328528777233)) (node (lf 106115624272048) (lf 128649974612020) (lf 106115624272048) (lf 106115624272048)) (node (lf 9372022478413690945710) (lf 1144042956669141088) (lf 9372022478413690945710) (lf 9372022478413690945710)) (node (lf 3506557) (lf 936831195797438484) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1597573) (lf 819738698689216523) (lf 7305631310497920057364) (lf 1597573)) (node (lf 2886000675) (lf 837753099614896152) (lf 7453250308979743342630) (lf 2886000675)) (node (lf 55530505183301) (lf 139646433230900) (lf 55530505183301) (lf 55530505183301)) (node (lf 2023651) (lf 101165137092630) (lf 2023651) (lf 2023651))) (node (node (lf 42334217805837) (lf 94564442800139) (lf 7969714098252183502870) (lf 42334217805837)) (node (lf 8633859947400709554314) (lf 105557411659804) (lf 936853187909369904) (lf 8633859947400709554314)) (node (lf 14027440272) (lf 9371981917422762115126) (lf 14027440272) (lf 14027440272)) (node (lf 3318163) (lf 1044916486537379848) (lf 3318163) (lf 3318163))) (node (node (lf 29139004497941) (lf 1116994971498381370) (lf 7010483408616565243930) (lf 29139004497941)) (node (lf 3959873587) (lf 1117018059967332380) (lf 1071984267414585406) (lf 3959873587)) (node (lf 17047478430) (lf 1144019866924793920) (lf 17047478430) (lf 17047478430)) (node (lf 3440941) (lf 114361558433800) (lf 3440941) (lf 3440941))) (node (node (lf 85231410240267290920763402) (lf 125353386082400) (lf 972878685319921696) (lf 85231410240267290920763402)) (node (lf 69823350956091) (lf 100060390408244) (lf 69823350956091) (lf 69823350956091)) (node (lf 9076843046387410583718) (lf 1117019159478976588) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3539297) (lf 7453205258689818394636) (lf 3539297) (lf 3539297)))) (node (node (node (lf 2483134469) (lf 83571944194072) (lf 7969741118750436147220) (lf 2483134469)) (node (lf 6778363941) (lf 83568655663128) (lf 127555698212902) (lf 6778363941)) (node (lf 127007486173379) (lf 9150422830154240180278) (lf 127007486173379) (lf 127007486173379)) (node (lf 8523800663) (lf 909818392448942118) (lf 8523800663) (lf 8523800663))) (node (node (lf 1302673) (lf 6040223755) (lf 6494019608349008805910) (lf 1302673)) (node (lf 95119232770189) (lf 1053942375476805660) (lf 972891880533196848) (lf 95119232770189)) (node (lf 1777813) (lf 1116994970222919738) (lf 1777813) (lf 1777813)) (node (lf 3162383) (lf 6125012661583527231496) (lf 3162383) (lf 3162383))) (node (node (lf 711652314142883974) (lf 1144019867529101376) (lf 8781397861293667696666) (lf 711652314142883974)) (node (lf 11437512784544503578662) (lf 1116987273641361452) (lf 1044957172628963398) (lf 11437512784544503578662)) (node (lf 15504023779) (lf 9150639008433912496192) (lf 15504023779) (lf 15504023779)) (node (lf 3391803) (lf 936859782294880264) (lf 3391803) (lf 3391803))) (node (node (lf 1302559) (lf 1117021359777448042) (lf 972891879459455008) (lf 1302559)) (node (lf 106115691405487) (lf 1026922976333217844) (lf 106115691405487) (lf 106115691405487)) (node (lf 131407411765419) (lf 1053968763756265558) (lf 131407411765419) (lf 131407411765419)) (node (lf 3539307) (lf 7305703363693911605260) (lf 3539307) (lf 3539307)))) (node (node (node (lf 319495) (lf 102258473926667) (lf 7969849205141493235732) (lf 319495)) (node (lf 88859811120685952352403462) (lf 1026904284635775000) (lf 936859784308146214) (lf 88859811120685952352403462)) (node (lf 58829040083011) (lf 1116992771199664182) (lf 58829040083011) (lf 58829040083011)) (node (lf 206716307144792) (lf 13960151163) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 3288473613) (lf 100064618528822) (lf 127555698081814) (lf 3288473613)) (node (lf 7449600047) (lf 5100863516) (lf 972886383511928902) (lf 7449600047)) (node (lf 53332287348761) (lf 1035930175722487866) (lf 53332287348761) (lf 53332287348761)) (node (lf 3424537) (lf 6272631650169745866760) (lf 3424537) (lf 3424537))) (node (node (lf 10330573011789929414664) (lf 128649974611979) (lf 8191264180520473935898) (lf 10330573011789929414664)) (node (lf 7010591510958326464662) (lf 9150449846254446313516) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 125909316706469) (lf 125351037190216) (lf 125909316706469) (lf 125909316706469)) (node (lf 3547567) (lf 6272559594774731063308) (lf 3547567) (lf 3547567))) (node (node (lf 12819095707) (lf 1143997876691763224) (lf 828755800930730020) (lf 12819095707)) (node (lf 9371806279240076607646) (lf 5771952180) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 140203773485287) (lf 1117019159478976602) (lf 140203773485287) (lf 140203773485287)) (node (lf 3424633) (lf 127557308612620) (lf 3424633) (lf 3424633)))) (node (node (node (lf 83572548509830) (lf 126450682527755) (lf 1044953870738587668) (lf 83572548509830)) (node (lf 162730942431240) (lf 8634103130781108699160) (lf 7453340383171314171946) (lf 162730942431240)) (node (lf 6375989319) (lf 100062001315894) (lf 6375989319) (lf 6375989319)) (node (lf 69826438225983) (lf 6272523563778688778248) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1543675923) (lf 1144014369970962486) (lf 7969903249436533407766) (lf 1543675923)) (node (lf 4362477585) (lf 6443155484) (lf 1071978769453793374) (lf 4362477585)) (node (lf 12765696388194831515674) (lf 1026926274868215872) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3244321) (lf 936839991085285384) (lf 3244321) (lf 3244321))) (node (node (lf 101715631349897) (lf 139647037456470) (lf 7305658338692754096160) (lf 101715631349897)) (node (lf 32439015923739) (lf 1035922479141044268) (lf 32439015923739) (lf 32439015923739)) (node (lf 135805726957799) (lf 1117021358502264904) (lf 135805726957799) (lf 135805726957799)) (node (lf 3424599) (lf 6493947545257412608012) (lf 3424599) (lf 3424599))) (node (node (lf 53330676293649) (lf 1026904284635496472) (lf 127555698196516) (lf 53330676293649)) (node (lf 106115221553312) (lf 6443155508) (lf 106115221553312) (lf 106115221553312)) (node (lf 24696963120) (lf 9371981942711529554020) (lf 24696963120) (lf 24696963120)) (node (lf 3408255) (lf 6051225691885624573972) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1204363) (lf 837753102903230488) (lf 8191075026037589147668) (lf 1204363)) (node (lf 11208532131) (lf 8633913979596758794264) (lf 7305703377987562766374) (lf 11208532131)) (node (lf 15369543813) (lf 1053968763756265524) (lf 15369543813) (lf 15369543813)) (node (lf 1859763) (lf 999883787524096026) (lf 1859763) (lf 1859763))) (node (node (lf 774698310208405636) (lf 102263641554996) (lf 6272631657866327261206) (lf 774698310208405636)) (node (lf 1417261) (lf 6040223772) (lf 936856486444302384) (lf 1417261)) (node (lf 6107619411) (lf 864793387868880954) (lf 6107619411) (lf 6107619411)) (node (lf 3547567) (lf 6124994647185017716744) (lf 3547567) (lf 3547567))) (node (node (lf 10268876947) (lf 105562444988480) (lf 936836693758312474) (lf 10268876947)) (node (lf 12550824099) (lf 1117021358502264860) (lf 999913479639646276) (lf 12550824099)) (node (lf 53332690018337) (lf 1053947873035239488) (lf 53332690018337) (lf 53332690018337)) (node (lf 3375413) (lf 7453340364479616499720) (lf 3375413) (lf 3375413))) (node (node (lf 86871821664394) (lf 136348502524000) (lf 936853186835628064) (lf 86871821664394)) (node (lf 69823350956079) (lf 100062001020980) (lf 69823350956079) (lf 69823350956079)) (node (lf 136355080093924) (lf 125351037190230) (lf 136355080093924) (lf 136355080093924)) (node (lf 3457381) (lf 828752500785184780) (lf 3457381) (lf 3457381)))) (node (node (node (lf 10000343173) (lf 1035911486239457304) (lf 7453250299084138692628) (lf 10000343173)) (node (lf 125905692565667) (lf 1035911484024619032) (lf 7969849215037097885734) (lf 125905692565667)) (node (lf 126457663250566) (lf 864791190456238134) (lf 126457663250566) (lf 126457663250566)) (node (lf 7986667575) (lf 101166479269930) (lf 7986667575) (lf 7986667575))) (node (node (lf 1433739) (lf 125351036878859) (lf 7305703369191469744150) (lf 1433739)) (node (lf 96768634470540) (lf 102259682131996) (lf 1071984266475061296) (lf 96768634470540)) (node (lf 48934106587159) (lf 1026922976333365306) (lf 48934106587159) (lf 48934106587159)) (node (lf 3293455) (lf 6051252706886319079432) (lf 3293455) (lf 3293455))) (node (node (lf 1253401) (lf 9060433992) (lf 7453277323980437848090) (lf 1253401)) (node (lf 101717107957927) (lf 819749696221659180) (lf 8781650089261079969866) (lf 101717107957927)) (node (lf 15772475619) (lf 126450682921032) (lf 15772475619) (lf 15772475619)) (node (lf 3522875) (lf 8781559980984648679432) (lf 3522875) (lf 3522875))) (node (node (lf 6375612447) (lf 83566373601304) (lf 8191327234213792120864) (lf 6375612447)) (node (lf 140200686117039) (lf 1144016568389681204) (lf 140200686117039) (lf 140200686117039)) (node (lf 129207784521898) (lf 1144042956669141078) (lf 129207784521898) (lf 129207784521898)) (node (lf 3441009) (lf 909828289194442764) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1368199) (lf 9060286492) (lf 936857584076898324) (lf 1368199)) (node (lf 819750800901554310) (lf 1143997876692238360) (lf 972891879862108198) (lf 819750800901554310)) (node (lf 128656686538890) (lf 1026920777310109750) (lf 128656686538890) (lf 128656686538890)) (node (lf 136904835801273) (lf 114362497802310) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 9731940489) (lf 100061598367755) (lf 936853186164539414) (lf 9731940489)) (node (lf 16040468655) (lf 125351037042716) (lf 972888582535184458) (lf 16040468655)) (node (lf 66526963769417) (lf 8634103149472806371386) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162395) (lf 7305649318299359805448) (lf 3162395) (lf 3162395))) (node (node (lf 84122774184073) (lf 9328869462) (lf 127557308727322) (lf 84122774184073)) (node (lf 9076653869361651826838) (lf 94564040376364) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1044961022799544484) (lf 139646433181768) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3227975) (lf 936830095748923404) (lf 3227975) (lf 3227975))) (node (node (lf 14966841503) (lf 774702705234247704) (lf 7969759141945038684196) (lf 14966841503)) (node (lf 175926223028256) (lf 126450682888244) (lf 175926223028256) (lf 175926223028256)) (node (lf 140203773485231) (lf 1144050653250650202) (lf 140203773485231) (lf 140203773485231)) (node (lf 3539321) (lf 5903633724897170210836) (lf 3539321) (lf 3539321)))) (node (node (node (lf 352267) (lf 136347495137291) (lf 6125012669280108625942) (lf 352267)) (node (lf 58827831877675) (lf 9150620972045170425880) (lf 8191264189316566958122) (lf 58827831877675)) (node (lf 14027448519) (lf 1116992771199811638) (lf 14027448519) (lf 14027448519)) (node (lf 14093884496544365527102) (lf 5534689829625983565832) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 5570256915) (lf 102263910105146) (lf 999913476552638486) (lf 5570256915)) (node (lf 106114751766673) (lf 139646433148956) (lf 936857586895470654) (lf 106114751766673)) (node (lf 53332690034767) (lf 1144019866924679232) (lf 53332690034767) (lf 53332690034767)) (node (lf 3309863) (lf 6494019600652427411464) (lf 3309863) (lf 3309863))) (node (node (lf 6789122479188201341064) (lf 6443188235) (lf 8781397864592202580000) (lf 6789122479188201341064)) (node (lf 11585104749883086422042) (lf 1026915279752134700) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 135805324288167) (lf 126450683002956) (lf 135805324288167) (lf 135805324288167)) (node (lf 3440987) (lf 7305604284502109274124) (lf 3440987) (lf 3440987))) (node (node (lf 87046201075363972919787536) (lf 1143997876691959832) (lf 936857585150640164) (lf 87046201075363972919787536)) (node (lf 13356277955) (lf 136347495612468) (lf 13356277955) (lf 13356277955)) (node (lf 958547) (lf 9150639029324633423974) (lf 958547) (lf 958547)) (node (lf 3539327) (lf 7231817312605183361044) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1597587) (lf 83572212432920) (lf 7305649324896429572116) (lf 1597587)) (node (lf 11476983971) (lf 864774697110732824) (lf 1044931881713664038) (lf 11476983971)) (node (lf 47834058006599) (lf 1144042956669141044) (lf 47834058006599) (lf 47834058006599)) (node (lf 958565) (lf 999887086058979360) (lf 958565) (lf 958565))) (node (node (lf 139275) (lf 9060286516) (lf 8191093041535610290198) (lf 139275)) (node (lf 26941055082509) (lf 139646432870428) (lf 7969885249331675054128) (lf 26941055082509)) (node (lf 1728659) (lf 8412580091001303466042) (lf 1728659) (lf 1728659)) (node (lf 3227913) (lf 7010438362724686807048) (lf 3227913) (lf 3227913))) (node (node (lf 84022336846697872777953286) (lf 105562445103168) (lf 6493992588950267789338) (lf 84022336846697872777953286)) (node (lf 1387172460461703188) (lf 864785690750517292) (lf 936859786455629894) (lf 1387172460461703188)) (node (lf 1585320401457315872) (lf 1035933474257371200) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3506485) (lf 1044939576281907208) (lf 3506485) (lf 3506485))) (node (node (lf 18143888236565) (lf 1035953267949748324) (lf 7969885240535582031904) (lf 18143888236565)) (node (lf 69823216705591) (lf 1116992771199516724) (lf 69823216705591) (lf 69823216705591)) (node (lf 1925227) (lf 139646433181782) (lf 1925227) (lf 1925227)) (node (lf 3408231) (lf 7969732107153134878732) (lf 3408231) (lf 3408231)))) (node (node (node (lf 11074117765) (lf 94560953008139) (lf 7969786154746709934100) (lf 11074117765)) (node (lf 1026915284114751620) (lf 83568655695896) (lf 7305793449980110340134) (lf 1026915284114751620)) (node (lf 48933166964745) (lf 9150449851752004452406) (lf 48933166964745) (lf 48933166964745)) (node (lf 17114783975) (lf 909823889604427824) (lf 17114783975) (lf 17114783975))) (node (node (lf 1695879) (lf 136348770959412) (lf 8191147084731138834454) (lf 1695879)) (node (lf 3288719403) (lf 1116994970222805020) (lf 999903583229689918) (lf 3288719403)) (node (lf 47834326425623) (lf 1116994970223034426) (lf 47834326425623) (lf 47834326425623)) (node (lf 3277077) (lf 828750301493461000) (lf 3277077) (lf 3277077))) (node (node (lf 18143619768329) (lf 125353386082376) (lf 127555698114586) (lf 18143619768329)) (node (lf 135802505339063) (lf 8412553061706957799468) (lf 127558248693854) (lf 135802505339063)) (node (lf 15772442787) (lf 6040502344) (lf 15772442787) (lf 15772442787)) (node (lf 3309887) (lf 1071971069651173384) (lf 3309887) (lf 3309887))) (node (node (lf 4228112407) (lf 83567984214040) (lf 6494001601647080685604) (lf 4228112407)) (node (lf 140200551866551) (lf 105559156588596) (lf 140200551866551) (lf 140200551866551)) (node (lf 8523735147) (lf 128649974775898) (lf 8523735147) (lf 8523735147)) (node (lf 3539313) (lf 7453340366678639755276) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1677860873) (lf 5771591691) (lf 8781541973183208931348) (lf 1677860873)) (node (lf 8486322024707295297670) (lf 1053925882802683928) (lf 1044953871946547238) (lf 8486322024707295297670)) (node (lf 1495237412451287052) (lf 1144014369366573110) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1121531562716496056) (lf 15570960501) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10805715081) (lf 100064887046198) (lf 936856484699471894) (lf 10805715081)) (node (lf 12819226791) (lf 5771984924) (lf 118761215950936) (lf 12819226791)) (node (lf 12691792317210438467608) (lf 9371981919621785370682) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3293467) (lf 8191093033839028895752) (lf 3293467) (lf 3293467))) (node (node (lf 119307817394327) (lf 125353654517846) (lf 6272631663363885400096) (lf 119307817394327)) (node (lf 136901614297241) (lf 94563771973676) (lf 136901614297241) (lf 136901614297241)) (node (lf 61029808365639) (lf 136347495694408) (lf 61029808365639) (lf 61029808365639)) (node (lf 3457353) (lf 6051207673089068548108) (lf 3457353) (lf 3457353))) (node (node (lf 53328528793629) (lf 819738698689445912) (lf 7453277329477995986980) (lf 53328528793629)) (node (lf 106115691389105) (lf 5771984948) (lf 106115691389105) (lf 106115691389105)) (node (lf 1144045712696983726) (lf 1053968763756265568) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3391869) (lf 6493929535256949604372) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1400971) (lf 139647305891868) (lf 1044919786011836438) (lf 1400971)) (node (lf 90068884532267569981440010) (lf 94561490010140) (lf 891813893100847152) (lf 90068884532267569981440010)) (node (lf 14966972619) (lf 1053942375477149750) (lf 14966972619) (lf 14966972619)) (node (lf 140204243271902) (lf 6124985639985762959368) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 14161191059) (lf 102260621656075) (lf 1044953870872805398) (lf 14161191059)) (node (lf 864788446912544912) (lf 128649974726684) (lf 936859785918758974) (lf 864788446912544912)) (node (lf 69825498701903) (lf 1053947873035124800) (lf 69825498701903) (lf 69825498701903)) (node (lf 3522857) (lf 7305703361494888349704) (lf 3522857) (lf 3522857))) (node (node (lf 7969822190145161576584) (lf 128652189450330) (lf 7305703374689027883040) (lf 7969822190145161576584)) (node (lf 102816351084699) (lf 9371972904725949218860) (lf 102816351084699) (lf 102816351084699)) (node (lf 127008828350631) (lf 126450683035724) (lf 127008828350631) (lf 127008828350631)) (node (lf 3277151) (lf 8191048000041778364428) (lf 3277151) (lf 3277151))) (node (node (lf 88521290481808) (lf 819738701105381400) (lf 936859784173928484) (lf 88521290481808)) (node (lf 13624729795) (lf 126450683035700) (lf 13624729795) (lf 13624729795)) (node (lf 974931) (lf 909801899371872264) (lf 974931) (lf 974931)) (node (lf 83571943637016) (lf 7969687075554907602964) (lf 83571943637016) (lf 83571943637016)))))))
set_option maxRecDepth 524288 in
private def p37002 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc02a70c29705f1537e1588302a9bb03cc0dc807706da0cac0c794c128a61b6aa1bc005015250dc34554db8f021c22a1ec07f2879536602a8130a9af031424854d580aa075409754cd837601d4a66475b80aa03e43ad54d384320adaa68c0f928f51d6e0e3812e8e831d043ad54cf87be0c02a66c3a5031e532e39f87810dbd532610c823aa98f1ac4054543986da02a4a1c818ea98b528c1ee5447842e511aa61c16706d15306079811ea97f125c27a84eaa97b13d46ee54bb85aa0f2aa57c0c1295d09e603b8278a9231874a4854b985d20f72a5bc38f07a91cbe3f0872e8d831b043ec94b58d720452a59d4530ddd52c63d88706a95f02bc18054a181b65282a56c0e5060110c602c847707ee10c2a55c09129531c243c086aca94f036c15882f8a94b01ec06d82b128c1528e3e78746a9430ac417e549f85a6095aa4ec64b293719ac3e687e10fbd526638e86fd8f761bf2a2bc0af0176515aa4bc055292b03e409854938926146aa48c6250c95523e3f787758fc21dd2a46c5950aa9522ea2987048e5b1cb43f6874329130bc41ea47cf8fa21f3a35bc6b70151521e3108309063d19d631784fd0ce95096184831ca82b0364a1247eb8fda1faca0a548581be056c033548388f6031aa3ed47d079d517606b945ca903085c11d54698c4251a2a3fc0b30bc551ee02a81d328f551f606185e2a8f70cf4096547982de0f84a3bc0df03f94dae0b7936aa8d30c24a34547584f651ce05494370e051c063ec8700a8e3035c033546f80724f3aa36c7c90de51a7e3e4869ea8d701340549451024951a618e93f906e5519e3f6872ca8cb188418e94130c951a9e3ed86a6a6f71834335937b0f81518e34c8674a8c300fc04b545f8fb61c0aa2ec07b006a025a359c6b3015110ae054842b0d661d5e3e48756a8b703cca27545980724e4aa2bc03700cd5156a2880a8a89f513c05454538f921b12a28c6c50f921acaa27c6b52772047aa26c03f0475509603d9424a8971f643605449826e019aa13c0a9284e1a6aa23c2df00ae0cec12b54458f621b72a21c1b9023d51060298066a87f1f6c36c543d84320a52a1dc47f0a291d4e3ec8752a8731b64a1bc7db0d6150d61e8846703e202a4a19d4270dd5066603e8198a86302bc17c542f81f204b2a16c16900cd1bd636387b10de91bde36087d90d351aee3ed86ba848b01fc122468f8d1e1bdaa15c03500cd50a63f787a98fc21ea2122c2db052108f611e800d0489067603e81010339509e3ec86aea84b00f404b5423815e02c41e747b98bd61a4e34987b8a6d34da4324542180b20fdc21a541f801e008411d541d80764e22a0dc6730d331fac34c87dd8fba19aa9b5c0df00cd1cae03e819c879318949b543c7879203041e346978d2e1caa9fcd3f90e59088e11082230c3550660f1851aa82f06240d354158c4a4ff2a09c7cd0e331f8438c46918f9e1a443a383d4a8230b941ea540f81ce080aa06c6330842130aa00c66b0a3a50043ef540b8c7a0d7432e46958f161a543a583d6a81318c433a540783da0f5aa02c7430e471fb4391540385e24e0aa00c7e10f094ffe0f483d6a7fb198c33a471b8e360f5c3488746a7f71fac9fcc7ed0e2d4fde18f93b38cd64ecc38d53f5823a0cc29f9c307049a0cba3e1c7c30c191dce3b987ed0dc14fc631c86808da71a5436953ef8ef61e3439a53ed8fda1dca3b5c7ed0ed54fae1c18385062e0a3a9f4c6e327cf1f4438d53e5844e0b7414753e38c6e133c08e84c4a7c30b6414753df8cc619c42f487eb0fda1eca9eec64927b71464249c7cf0fa21e1a244c4890166124a9ecc631072a0cba9ebc21b04320e1a9eac383070e01fc10c82db051d4f4e1d88382a7a3014c0708066a79f014c03653cd840207fc0e483e6a79703f408c538d87fe4e329e4c15501f204629e3c119003a09029e2c0af016614329e1c4832783075428653bf8166030c0ff53bd80b210c29ddc75927731ec436345758ad615d430d53b78c3e15249dac66b0f2a4ece3e887e2a763086c10e861aa75f18e428553ad82ce04629d5c0df038e056c0fe53a988f24e929d3d06d1fd612f482d53a5839614329d1c0df038e056c0ff53a181be014c0b78066840f02b405d82028403081c0578200a73f18e432e539d88f212429cdc3010182080a9ccc59d272f16649cac63b0cb901ae02980e100d54e4e029806aa72303941f28300a71f0b5c2f2538d810211f422a538b839607fa23ac08107f211d2287c477086701641fb84328a17143c061850aa713014c071806aa70f072c23c851080d3014c071806888eb11d422a538588ee10c29c1c66b07aa1f7c3f087448c9b18ac26d864ca703199c228937f89d24df6335877326f71fb43ee537985ba0a429bbc21f051916a633384510b514dd630e864b0a8a1f343c9c7e10f254dce15193718cd61c443dd87e4a6df186430881cd039e0d4a9b6c66708a213ba9b5c64b0ce64da63e593678fda1faa9b2c61d0c52135432653638212065a9b0c61d09ae193a9afc61d0c5619329aec49d093e008a9adc2ed0be14d66334830f071a0dc29abc21f05b2097a9aac66709ea125c27453538996110a682cd05099a13446764d0599d2135c6825351a6a2310c26b8c62a6a313342688c46a69f343469184cb19e94d3617682a2a697093413446498c3a1922221c4210885) (ReplayFast.packedGroup 6 0xb0c907912b00ee06ec1b693a322e20354a7b8fa10536068413e87090f021ab436f94c0a9ef52ac91346d980ee1bc437687b10fb61c1c36c94f6a95700d402a950e8d8b52ac13e4195832a1b1491a928d228249bc1608075041e50b48ca80d509ca3efc14d81a104f61c243c086ad0122009401694e9a09a4ae4a30c05302d201b2a16c261255347cc01c86f3a7424ae2362c6f3226e486493290b900ea06ec1b680f3009e0b34107832b04fe0c9c38287030e121f243ed87810d8a1ce436f86dd024a53a41d5818f026e0f440f0850323024aa406f81cb03f91bce27294610de644d48598fa7019e09848e98039285a45ec1e981a12a5b5134a59c137279d51360dd86dd296607c2a16c03928991bce1618077041e1bcc83d8f6503760db4067829b04fe1c243c086ad0dbe431ca16908b034253060488001031d50b6a86826121351bce1078077009e0b0c0df832b26d653047bc9115019e0a6c1e9827b0e0a1c0c3e487db0d8a1bcc35887392a3e093c05483a91ff6157423385cd0cda00dc89c9153285a02c42f254c1865606fc107807705860db413f87050e061f243ed86c50e721b74a74813707a20f4c1b1918aa6d7109c1308439a6d600e4891442781be0cac0df820f00ee013c161805306da03cc13f83270e0a1c0c3e487db0d8a1bcc35887390dba049412794e9075604dc130855d07a20bbc281806703fa02a400780390186072c213843923f551861618053241e44ac8538fa100ee06ec1b680f3053609f438487810dbe063c0d081a322e240ac06f803702ca019aa26d3a124d1512601a80d700a65122a16c04f00a61b14a8f942d1ff54e1e01a936b80a64dac89c46dd8376013c19594c089cb00d406b809980f602620cac1952a85109603d80d901310cb62a88418864f01d4a9f4195884a4e1c90c920f1dda44ac85382c300ee0db402580d3037603cc363832d064e1b740ca818f289a45c409f83d3033e40ac272925328c21c0c3ed873929cb0e9c336850aa8c300f403b82c304fe09f4104820d052e08ec8e244e581e601dc7168e2f09ca1cec13f821526f55136069804b00ee0b0c06c94150e061f6c358944d0152494c23393a4a89b1c0c3ed87390d62034c02582c30e7604dcaa6541580ee01ec13f827d041a0a5ca3091c48e771c1438187c90fb61b14358954502411b761b6807705861b743d8870704fe09f4104820d052e51348e246c781e606ec069804b06da01dc1619415032a51ac92986c7027e45c406c94e48d8f06ec025836d00ee0b0ca6086c70d8a1ec43e487070e7609f417494e8a9cb04dc9c5546ba9ca51ac09285050d921cfc1d554e58a061404a7283aaa82b012c03b86db0dba1f243d886c50e0e530413e813f02760a5c8b8941520554e1ea969386aa5f19b42885387aa620b34027807503764e1c1b6820f04fe1c1438187090f921f6c3c086c50d621ce436f94e90756549c1e894cb2a5e42e4a60813706c554be33681bb00ea0b34027826505de0f4caa554cb837601d40ca952f01e642e29c3d54724c91096aa194cb084a548ca969219241e3bb48958fa1058601dc1b680d30376009c14d827d0e061c243ed87810d621ce435680910342068c8b8902b02ce5534929953305860e9c3369387249d5536069804b058602a428283a72a670f441004425aa66550ca6580750376109490c920f1dda429c7d082c306da012c14d827d0e0a1c0c3e487db0d8a1ce4a6094e9026e04fc1e8820122e110960dd8075009e0b34aa68f0124ca42e47d8836d041e03cc065802704fe1c1438187c90fb61a3437986b1000a093c05483f1084a1574233929b2a9f016421c554d859a013c0dd80752a8e0db4107827f0e061f6c358873929d20eac13282ef07a619b4aa5cea301523b0ca7c84672a9354ec799554784ca3beaaa2c501015153e616685050a0653e2aa1d235251a55061328f16a997532ca99d12b2a633acc1329136a99754cc03a81bb2a6206ec03a82cd2996499485c836d041e03cca9fc1952a6b52c413f54cb859a54d41e88265299554f632b84e2aa77072c2895539a77e144aa65c1bb00ea3bec751836d29d203cca658194aa6f04dc100552f859a06ec03a826505d23bec751836d01e654baa9acc3505da0adc59b5533aa6644ac195907aaa6701d40dd952d2a63486490790a71f420b0c1b680f3053654be0ca827d296352c436e552d865642e41328ea2aa57039c246473f8f021cfaa94c6f30f921ceaa93d2812a4b09947865523a44e548619590c6a7a300e49e85505806e541236bc7d90dad547e0778139023d547615c951b81b60c02a8cc23326e9545e0e380c68a2b02bc0598514a8e751cc13f537980fe4de2034c03b00d1545616e85e6aa27120c2c954eb818653aaa88c03527411ad635a80a8aa1f0584a38550d80724e82a6ec04f29b9542e074950988f2031aa83c12d00165212a82c15700cd1afe3d886beaa071efca80c74f0e9a0f7222bc08108ad53fe07281fea9fb062440154518152514409054f9837601d4a7c54fb8166031417e54f981e60caca3554f784fe000c0c754f5a9ce0e9a049c027012553ce0598300a9e30a5c17e54ef809604fc09054ed815e030417e46af8d5e02a2a72d4e5015153ae06085e2a9d30db41d254e787a20c02a72c6b50e7b1ec439e5433815250cc0fb54e38182)) (q (ReplayFast.packedGroup 6 0xdb4a55873984fe517c39c46c784c2099476c8425807e10921abc0f10fcd0d3e1a7861306ad034e0338325225648d4907921906da0b240dd80d31f42555414d827d0e0e1cf4a5583d107a645c491381670401034e89592350376483c164836d2432019c19284e51dda034c363917107a60e943f687392056517c01e827d052e0272363d12b0d8e429c9d1912b0d8e429c0e381bb06da036416481fd282a0f44383873d0749070e0e1946a8fdb06c4a9a473b83821cea000c2c900011fa633194628fcf0b24a6043c98cc60f223f2c043278d1f86072939a8fbf34149a747db8366547a3ecc0e128551f460d994ee812701cc04947c98cd251a23e1c04304751eee331940880cb012c03245ab8cca16aa2d3c6650b4d169633285a489e3199c27844ed8cce13b2274c66709d1151e30f8546831f01d40c7427b80ee09ea0c8c07503210246039809088530144214442d80a210b20c9c0750325093e027824e824b01340924121809a0482091c04d0245047e026811e86431884190431f8c420c7a191c62106450c76310831c84ff01dc13f464b8c3a192a338c6630ce10dc6334837089df199c27744eb8cce13aa1bbc66906ed0dd6334837486e719a41b9464f8c3a193a339c6630ce519de331867684fb01dc13e45498c3e15222a1c61f0a85151630f85448f630154a8247a18fa21f0a3cac7d10f411dbe3e8876e8ebb1f443ae47278fa21c9a37dc7d10df51b3e3e886ce8f1b1f443ca47658fc21f7a3a7c7e10ec91c363f0870c800b1f2400246bd8f921af2357c7d90d5d1a263ec86888e9b1d3c3a647378e9e1cda390c74f0e411c563a787148dff1d3c37f46e98e9e1ba236ac74f0da91e2e3c6878a8ef71e343bd47698f1a1da23b0c78d0ec11b9e3c686e68f5b1eec3d647a38f761e8a3b3c7bb0ecd1d7e3dd875e8f2f1eec3cb468d8fda1a323d3c7ed0f4d1e763f6879c8eff1ec43bf46f18f621bc2345c7db0d151d463ed87508cd71fa433547e38fce19aa3efc7df0cd51f1e3f2866a8f8b1f8c335460d8f8e18323e0c7c50c191a363e0860c800b1a34002468b8d160012344c689000952ae1b681bb05920e92a21c0f3009a510a9d6c0432759527e0d89556a92b035c01a9440a90b015ca4f54258c425092a3cc667297d19d63318674a8e3014ca4253e5839251e29f0c07f27c94f2e03f93e0a70b010c9e5537780b24e1222ac08108a9027603d809c84af015c12b44598102116212fc05704bd096e02b825a84b3015c12c425d80ae097214ac07f05290a3603f828c851f01fc147429180fe0a429b1c07f26ed0a4e03f8292825b0154096413580aa04d2037c05300dd025e03d8096813701ec04d412f80aa04ba9abc07d26c5065e03e8196833701f40cd443580b210d221bc059086d1e060ac94d08e1300e403546c581c651620cac05726ad019e0ca8067246a4a348a0926f058201d410786c5232a0354a388fbf0536068413d87090f021ab40488025004e00b4a748f16a8e34a34aa0947102c24ae2a38c03500aa51c2362c13302ba4ae2098c055006a5212033c19500ce52540989137243249947d8807503760b341b6820f04fe1c243c086df29564a043629558aa4b0564a4b46c580aa071c0ae812c82635494aae86c52a8e0b0c02a820f2a8a1ac4098470385863b0c3818e728d8b01d4161920f1dda45c47d0836d01a60684013829b0d895496a92953eaabf0a5c11d5525aa4a5576aa6912aaa4b50bc0e382c300aa06ec1b695552aba5494096555d8586083c07694c104ca556e74381a31ce5555603b8fa120560a6c07881a304fa52c40c7542f838e01540aa942ea92b0654a4a91372432499403a81bb06da0b34107827f0e121e0436f92812aaa55668c09557207a0564aab94972079555e03a80f1033e063aaaac055038e0574096955380161092a4ac067292a5546aa3920eaa9714f4011553f8266057493455318e3a1c463dd8710a92b019c0ca9531292a54fcaa69545aa9655140ac9526aa7f0b0c776912b22e2034c0dd836d07a654d48158159244d5256a9f94952a9b0994759549580aa552ca4a9544aa970b0c10780f12982067c1328ec2aa8b0994743553f85860154776912b22e2034c0dd836d07a654d4a4a902aaa6b05140cf95338db207c2a98c067032a54c4099952582ba5492a98c19502664e8e0ae92268267071c054c0550265019e0ca805500ce44dc90c926500ea06ec1b682cd041e09fc38487810dbe4e8c7d894ab2a6246040d094c101e240f40ab80a8aa6301540e3815b025952ae03a80ed01f2063c0d1903ca74752ac9404067832a4e8c033950728ae49a2a83c03904c2474aa2bc16100aa01b2054d4570259019e02a95070152019c13091392246058401c806c80cf083c16180671f6e462c381c0cf0536068400040678586083c358805502c2098409680af28ae019c0fa8039298203c481046b181da03e4a6081f583ea06840cf8f5483eb3e3c0d19010800301dc1b6827f0e121e0435694c100020242054c0a9295644e2054c20f00ee013c16181bb06da09fc38187090fb61e0435886ed0dbe54c4a60819301da03c4a5582c300aa410c8c5815701aa0f4c0fa812d0152075427b92d8aa63035c02a94ab2a0a543e8c5819f2085541e02a81c702b6541aa7bc29b05323e6aa60c07703760db4a9a818ea747) (q (ReplayFast.packedGroup 6 0x39cc751802d0f023a1a33ec0f300ea0354739829b034219f413d554781aa0684956c29b28d11fb606b80670fda44549f2954c8fdb035c03382bf22f64f94aa340d7a256035c90744b780ce0e2c03d84e52962486489b92651e02013c10782c700ea1fb48c081b101a254f495280dd04c6477c9559549096e42e402a81d30f0240f4078819f24aa0dbcaa286af0d12119c1f880c705c64ab423894f6aa9300fc01592950aa24a6e20c8021048112de079953d01a206c403a84b700ca1a6ca2586af0d120484211c46707e2108ca7b44b780ea06c4079953d23be00fc068838b096e4a9ca9f903d033e49541b795450d5e1a241f89377083a4a6aaa2c6b90dd6044c0f89543863a550638c874507a912de220843f252a12dc94d553f82da4e1225bc03f096d54f60a2813f207a1e0485c54f7a77a4a6a37ac6f5049d52c627294b12aa153460ae9462a9631394a5894f704c20994a688ed8aa6b519c3ee552d87ee4ef2a93c0210831547e01f809ca9ef52c427282651e5d52c606b912a824b1304092528d85c617928d5c16928813cd6a3586b28cfb06c4383945f288a1bc4a63819103e6119c27b8f330c1b075c28642bf81ae083c15f806704c20994946867d1f1e3b0c8b2918b23560a6c067803904f6536c356860d02d24e1233ec26504c2083c33e93a31db2549c79a804302ce4e1233ec2bf0cfa3edc821829b019e068c01694688cfb0afca7b827b29b61ab433e80cf296239cc3628f9a8cfb4f9433e54f7853653dca868e72a9633cbca8691fea51b099494684e51d854a3694694b0aa0f04dc0fe54b181b238b4a93542d82ce07f2946c0d904ca0984946816f24a23b629a7c013047549560c794b104fd494601f80988867121421950e180725102717c3e1040938b601a80988c1b3e3c0fa860d202119f6739955b1d0e183601680908a1f19f428943fd803a090a10ad0dd21da143c87040d780ce0ff48b880d71dda489c10a81450c19085606b8eed24aa489c06a8e2f1c5a0afc1c5934f1f4250b414d81a1004e1e0404890a70d4a0854928950582da54f29a7c0d71dda099c9a754f9a8d61bba9a7d34f238952d607894b4a9df0cf4a74c1d301514d3ea68924e842b512c10a934ea9a300fca65c0dd01314e163f293850232153407f861b067e194c1b340d7a44e035415f80d71f420a6c0d0802f238a00e4a5982bf01aa035c7d0829b034200bc8e2803928c250b2a5fc0f303621aa435286ab28a61b5c378811f031e07c4192836b07a20f12a16c0d51f420a6c0d0902b01e200b4a5f47d1a7da13dc27440d781ae50b4a4a460da05604fc3c090a6896f15441fb8418842b03cca2587010fa209f413d8637096e0dbc10a832f0d2e1832a60c03d013900be017820d28d30244a54827aa85b04dc0b08169214e40ac079819f285a51648e2542d857e0a64106803304f651ac38243fd857e019c1fe8fa10536033ca168eed004e489ca34813702ba059c853902b01e6068ca5fc0910d5251ae35e8114a8d30f840e481fd01ce493aa16d3a32056068c01680910d4a1c0413d820d285a4712a31c33d015150b6a869226a85719ac9e4c74d07ad0ff69e48267244e544477643fb87fa0fec30d53c9884a4712946c3e101b21b1e0e481fc81a70cbc391871680db5444913406780ce0c94069804f0d8e01b4946913724ca38fc7208fb105920db40dd8075041e09fc382870728be51b4a22873d049e0eac31693c9230206840668193298e14142e694158d3219c29e4d28d041e0bbc81e82c906da0c940dd827f0e0e1cf41d283d12746549c780816704c6477ca6193ad8c7a010c9c293c906b14e8e06f8165075300dca2042ef83460d5a036c6c701a60bbc1d4926f00da49a28a9c7e31a0b1e2c28c406d80da551a381c043023101b67d3917b226a014ca8387032166058403647038342033c1e995072a590ea617780d305821b1c0278067064a01dc1078d050e0a1c1ca6d946d0e7a093c13082650aba1c0c8a091151ef2448c75983d3019a06d41d486b70cda171c23391530bca02c4a2c470381a6019c192820f05821b1c682826504c21c1c39e82ef28561c0c9d6918b27464ae2381c7031e2d4eb69d68161282a51bc8f9542b81a6019c192820f05821b1c682870504ca0984383873d28a60bbc1a7942b0e06550aa15d3ad282a43548f99443026e51baa0ac0cf053600040fa940982d24f1e01b93cea75b3e3c7df93a387a652aa682c27b1a0a0a6c7bc42ef81a60bbc130826523a649a4a868efaa6d71da43f1442781f204ba177c0d30d8e019c192842705de098413291232272543475942ef841e0b0468287070e7a098413282ef1e2e47cc01c947085df0994130820f29560f4417482ef275639cc76c95270002556c07c93ac884f034c3638067064a0d3c213914120f64dacaa64427841e0b04682870728be511439e8265084e50b478b442784ca098403b82c1009e0db40dd94ab07560bbc33694c708ce109c75194cb29f25522213d50d084e426a682c27f04f60db414d8fbe8d8f034c033832509ca1b1c946913724ca3c04164836d041e09fc382870728a65114131928123be00fc6829181293e40f49a790b9273703e40ac8118a69f04fca214d059e021fb6131842523bd1b1e27280d32a8e034c27280670d8e550410782c1064a09947618eb307a6) (ReplayFast.packedGroup 6 0x1c14a2986dd0f62422a879c2c7041e01dc027924f21e63c5c1b681bb05de0004a6e827f1d0e0a5c75187050e0e517ca17946d0e7a531c192824f270a0eac2e68f3705ae0be2879c2c7005e43cc95453c385ae0bf2879c20f05de5374879815b27a24e8c810524f81060b1c10781a30de63c5caad836d04fe1c1438394530e7a1b749c28ea302ab071c0aa81fc8de7493c82680370de5493e163820f06da09fc382870728a61cf436e90f327560f949c29042a1e74e8c7f244f784120b1c1078077009e0094879924f27f2515c78b8e731d860db4a6e807b0db209fc75181f30e0e517c02a9445298e064c23384f71e6607549e180c71e4a0b5c2388f36a8af08241078e2d28ad51a606280c10a19518e02981610fb1493e8798209058e083c012924f1e2e0db43f394dd04fe03c475187071d0e071c0aa873d270a07f2a2bcfbf0fce53740788f650f623d52927d24f28c54e4695c820f0fce03c482150f3804a0824a2b946921e639cc761819f252a3a1a879c2c7041e4e449fc82c7041e01dc027945d052e09eca2f94c721e60c0296ec05302d21f62879c20f058e517414b827b0e0e1cf4382945327f20f44a4a90f3232a067c8268169257143ce23382c706da1b741d3866d2172171c879816125b951a6a2b8209058e083c03b804f28c63c5c739836d037601ec13f870528be514ca6386dd08ce3a8c02a9516a8c70824163820f00ee013c02994631f7e0db40dd827f0e0a517ca2994c70dba119c7b281c702b6031c1c28816a8c70b1c1078077009e517401a829704f61c14a2f945328c64eac9d092b90dba431aa31c03500f6014ca4a947103f2031c23394c728c306ec0dc90d4a8af0824163820f004a0b5c92794571e2e3b0c1b6819f04fe3a1c38283850b6a514c50b86dd1d4605647865457858e083c7169391a7223efa9fcc1bb036246529c8c1f506da1ec413f8f650e0a4ab6a2986dca54b517404b8ec3007a067c743524f804a030410182f507ca3edca2e8f0c8413009410480e9249d082601292ad041144de074848c8413082477692a51f42032c013920f2256009491a82c906da4e4489b86a501220a5c92793f901d245c47d883d129ae0be29fcc2091dda483c91a82c9254a3e840659391004e44ac89b86a501220a5c9fc902b249e06ec0258075004a0394a2b80c508ce0be435a873d2709515e072848ca7f344dca5a5391a2564a947d080250342068c8b8902b01ca489c1f2816703fa03049c8538587a20f94a558325285e548a952c02501b64a94956c2d5299e489a952d12b241e4a048b8923505924a941048eed01a20db47d883d10362009406d8075255a537c8e252ad8096083413f945f298e119c248924ea55748d4953c2d507c60c02952c02501b644ac9409171033e40ac94ac03d01314a06012922707ca1f82932c1d7078944de1b682c90dae1c0413e800304fd09f61b681bb031d08268958025226e09f48b88209244d477e1e6918186220e1a104cfa1019a0684070920f041248d436fc3df230108261648209005e40ac8e2816927a109f68ef92268413068c07882c906da06ec177818f0412083436f91c529b600e4aaf827ca3bf4e8c8158fa101c2483c1f2950d238a0834177923523030b541805137819e009286ec2d503ae542a85cc5e50bc640f629b85b69f6306c4a9940cf81c238b2012c025019e4a02790c0f902693c062ae954e9c8304bc00f93bc8ddb1a9c37640cf804a033c9344e3f8906553a344c483086d0afe29885b681af14dc2c740cf804a44e406b820f05821a2414d827b29b6033c03b804f004a0afc0d881a10d6e1fb42338f0d25aa038c2454689804a52c47db44b783a6109a211c3f706df120c9de40678f62431a012c067071612dc0129219226e499471f8e411f620b1c1078f21230206c40d080cd005e477c2118f012a7a009c3f6829706de40f4021823d25561544a9f9295254e110485c806486df0b1c10781a1004e54f4066802f036201d40278e411c7e0e2c078925506de551434486af07e2119c85c8065083a53da85cc0cd0d421bc49c181f088473ec490c82c7226e46040d080cd005e477c01c94611f624864163913723020684066802f23be00e481e802d2966486416381b1041e03c492a836f00ea013c1c5954528961a2435790dd0846048485c81d302c202a286ec325067a047c85c402f853a00ba790d265226e3ec49f28f011e4240f40b3826323be4aac798c04327093c860e48f21026e04ec86e4f21858e068c0788027019601d40278f3102ba42e40dc8f209e63072479890dda8c642e2798c1a301e201d40dc802701963c86a3586b308ce54ac95247ed804e032ca344025896e019c06b87ed004a553416091351ef2083c79094091ff53c8606a81a5005a4ab2012c265004919f61848370804b009477d826123a61b149394069a84a4fe41b8402580d219f40128f2129665522790c67d0272050486e8e731d0e3cc401884b11e41437601294b28cfb04dc10782c12a8e39cc33e94ef1ec919f6160820f2a8e04dc09c93c71ea901a610782c104c25554012867d2a92515c01680312aa21e040b490dd00d243b2aa8d38920c1515e01294568cfb013c160820f04c206c406a867d2aa20a6c0d0827b0e0e1bc417881f0aaab551c7399551aaa23e6aa2bd4571ec955463628fc6aa93)))) (q (q (ReplayFast.packedGroup 6 0x33e0189135004a3bec0aa926905aa03841ef90f324ca033c17c90b3206e3e9c9538297037203cc01681a322f6024435486a50d5652fca2986d70de2075c090819103e613d493b4155804a00c477d820924de49a489a81bb01c20b9493280cf206e3e9c078802d0346085435386bb287e05540488113031e5094a9882a2842b1b0c36e90b302c201ba0aac02d0d4e1aec048822d022500c610480250062055416a821522720f7c8a5827d81d20c0210ac2c7041e085413e8fb7082603a496a441385aa0c0416a83e323160684a7887ec84fb1b7c07483df05aa3f1c13e81a10fda0a5c17d427d81d203948d3421585aa098ca8d83df02bb52948f44155804a05548a08215035e06d40df911520f603940ae9138842b00c40aa802504121f448a0821504fa03a48a5427da22a454413191231ef2009c163820f04fa019434d869d0d421c043a886f104f60a5ca17808f047a15042a88413228909f689c915104c6448c13e8043058e083c877907b0656107413d82970f8608f400e8551023245140b6844122991076163820f00ee013c382945f28a651b4a638123049e119c20f855d086e451a13ed1151ef20b1c1078077009e3fec0d287ed052e50bc37586af08ce12348a54215a28244e413191231ef2009c163820f01ca0f9420e827d00ca1a6c380821504f510761f28f9a84fb44e40728f79004e3fec13e82c7041e01dc027832b01de047c36186c927721a2c34786b507e2107412784671e02451a3e8c263294a448a13ed44320f505560188209004a055406d80e501d24bfc163820f06da09fc382870728a6511413186dd0d3e09f4078906123fe43b487792d48d3f07d43e88f650342422a0aac02502aa06ec9fc946128864ae20aac0310412098c163820f00ee013c0128fb102aa47cc95c8fbf0d3e46540d087ed052e50bc37586af08ce123497f469f87ca1a7c8268f9b82ce530c9d683628d3f068c3f68215852e0c0a0aac025041200c41318fb1058e083c03b804f06da09fc382870728be514ca2294c70dba119c0aa82150d3e51c4877848b25a91f467cd90ef0fa23eda877c04327353e6e7cd81a122c91a7e233848b21d908560fa827d01e2122c830415584120b1c107836d04fe1c14a2986dd0e0e1cf4a36869f004a00c41318fb1286a4e140aa90f1218e3d940b3802729860d8c0328657064a43bc127843f0882157410a5435a86a510c07bc0f71f6d510e0e3815ca0433e6c1779020a86b3d941778fe49f633ec4a0ed4a523e53ec6163820f00ee013c1b6827f0e0a1c1ca2f9453288a1bc439e94c70dba50d4a21945704fa064c07680f1283a3ec41e894df28e3119c24891fe9f630db47d883a72956462c282832502b246a40ea812ca83b404481081f105625072a2bd4a522ca067c94a9020a887071ca5291e902bb0f940ae81fca86b529484d542f83e250761e88302887350141ea40f785de410a018c209004a03dc0188eb301c20b5421c8300a7cb4a9c88a52d9a272499607091aa88730f7c89c4031887200c219ecea31e1a1e0419e8e8706d603c492a40318062499296bcea31e1a4a960e98781067a3a1c1b5827f0e0e5114a4f94d11d85499636f8f0c9bff0f7c0e48e01285a556a359cdff05f100c601886b2a1e70584a3d905180165102018d2a7058e083c01887d1005e1c248f44fc98a62154a3e8c1a1231500c604182d507be46ac17c81f5052e09eca6d86ad012200b40189051283a418239dc1a303fa059482146b3858e083c87986b30e763e3c0d887b103ea3d54078925506d63edc19ec1d305aa0f7c19e83c48e77074c16a82c7041e013ca31918b03621f42359c2c7041e013c9f286b31eca3edc07982d500ee0f7c17c829704f61c14a299443064a46ac0fa92550e760dac9328fc8a35700dc8d546b3a7ca1b7c95290c700f6014c16a82c7041e01dc02780f324aa0dac35981d725b21ceca78827a8d670b1c03b804f018e119c359945328860c94a17918aa54b525436f93e505aa0b1c107804f254a1f4414b81d704f61c14a2992d7218d50be063943507894b5e079812123164b6425d819f25ae05ac821473b8e0e5114079873b03214f960d881b9211543ce87981311f6e056c9d0800b28f538060e483e305aa0b1c10781b901e649541b583c5064a3804a2150f383920b549f290c7058e083c02781b90fa23eda700c6c305f2517c6ffc29704f51f46029807700f65174063829708ce51d207bc02501ee10e607080e91e5d03de10482c7004a03dc8a08eb3087244543e88f791bfe41ec700802f22464f440b091389c0306943d88ffa9bff1f447bc8439222a013c1958dff1ff600b40d287db01de1b026ffc03727251f4621c84f789ee445236cc2c7041e013c3ed803301de1b0c35d945f022608b413d44f7858e083ca2e829704f61c14a2984f720f6518c89c44f7809e0cac3ed8ffb25ba44e221cd3871ef210e483d93ab07ca44e221cc32b037e10e49d18ffa88730b1c10780ef023e1b0ca2f827b053a10e207bc209058e083c03b804f004a13dc87993f9255250bc6ff8e011e2e3b0c1b687e70db209fc07b81f30e0e517ca2294c70fba1f440c9542f858e00bca17870923e550be163802f041e0bbca6e942f0f62410c810816127a150be7f2909b27a205a486352a981060b1c10781a103ea3b0c8ca836d04fe) (ReplayFast.packedGroup 6 0x36c06382f5012d028e051908b028a3f92051c13b027e4042017c031026e009401780a281ef030c24840cf858e083c027836d037601b413f87050e0e51b4a22873d049e064c1d585050b9a4cda017c0250062019c000802f01ca04dc34d80e5019e538ca8340cf858e083c1f286b3257100be0728137019e00bc0e380f707c607f207bc0cf005e071c0728137257207f410781af01ed0cf6826906320aa06ec237806c836341348329063037611cc036402f805e431a0d7c20f058e0db413f87070e7a06ec1e883a5064a54840e39553025900be09d90428003019c163820f006200940d7802f1d663b0c04f8f0d1d663cbc07480010dbe3c5a000cf2f01d20b1c0d8820f009e04dc1b6806d042a09fc75187050e0e03e4a36873d067a0d5c73981a129e200021abc20f058e03e419e805508ce03a403d80c703aa3ccc2398f37217219b4a7a433d81820b5c0968f37064a093c2e683aa842b083c163836d04fe1c1c39e80f306561f9c0f094aa813f3b0c0d88e87042a04e419e8356805f019c1638031004a027c96c802e813f04dc07083a9026e4f44163820f0d3a04dc9e880e100a61f640fa809f0dbe104a353c137075100be09b93d1222a3fec891813920f644e4a318f79034a00ba34ed44903ea1a9a0d7c067058e083c0188137004a039434e93a31d661aec0fe82c7041e013c03b81af0392071c0e58f171d463ccc1b680f30656070c193469d8d3a033c786469d8d3a04dc051c0a322711aee1f18f170d670db439c93848d4f3edc01791e88d3f009401880cf1e1a009401880cf2272009401880670d3b033c09b80e528921a7434dc3e30d8d104e7df802f23e5027e3f3902101e200bc7aa4067806204dc012912b00ce3bb4025928122e203440a2813f244e40ac85380f90f02535491a9253013e119c237924529b24ef4201c339068a100620182098802186a04fd171036201b4001820d013e4714a52869e8263009401880cf87ca54da051c3e50401027e03b82c92871019e012806724ca489a036c07705920db4a394067804a00c409b93d1238a0834070912b205603c403391710272067c91390a70fce43cc91a4067804a00c409b93d1238a40ac895820d01c201b47d082ef255500c601282090062019c04f8efb01963e9c13194a523a5027e03380310192027c8bd80cd1c5a3e9a04fc06700620324098926880cf00c4104802500ce032c04f87d11ef1027e01880670196034405180c90412009404f8f8f1f8e033c2098fbf1f6e07241f1942c8827083c1b6827f0e0a514c36e8f6508263eda067c0cf1f7e0f8c16a827c819f083c1b6827f0e0a514c36e9434813f00c40338025013e034406791a709ef462c0f9c2d502bb0f7c13e40cf81924a9a04fc03100ce03441048025013e52941319164813f019c104803101460324012826302ba5074107836d04fe1c14a2986dd294a510c84d406780620324104802500ce3acc04f91410d4e3de406693e4813f032404f8f79019a44540989138813f4e1c27b406780620324104802500ce027c06781f31ce603347618f0d0f0237fc75141f3a4ca4e8c1f840cf813e033c78682d507be09f479740cfa5ba4b5401e94ca813f083c05180c9013e033caad8e73019a3b0c70092d6819f033c0f983f0883b469c0668fc687e33edc066918a83e7033c1f193ab03920f8c0648fb70e763804863409f81921a9c74392a7042a3c3406480a30142027c9538ec301e2083c92a836b05aa013c1ef92a5294e3a8c76c86d900660c941e280c303ae3ccc0f99453000a04841f884c1277a3c920f9c0a301921c1435941598f421ddc27440cf85aa0324a6740678062082401280cf03e610740ac86bb00ce39cc0668ec280cf4994033415983e6033c1048031014600943608f2f1e1a083c78b836d04fe1c1c39e869b01f2056437894ab07a209f416b85b5070a285a378c32529b11b0696e92b900cf0324a6e8066883b033c012820900621074347d3a31e19107605180c924ca510c34d41f3819e042c10480310146032401281f32552107473992651f6d107601282090062033c3478f0d0146032408581f325521ec420e468f807a4994a658f2e83e7493c379868f1e19033e104820f0062028c0648025019e0d5c0f986a70d571aac07887e70d773efc06691948d5740440668f548d4f032471641f38412009401880c90146033c0f993908d3b4ae410780f683e7082410780250062032405180cf06ae07cc9d0816f038e002c09743579e2e0d5c74341f38146032434d813182de01ba067c20f026207d4067836d04fe1c14a2986dd03e60854a31950e8263493c347841d1f6e04c4786441d841e107434d468f841e510c34d95111f7e1a3c7b2469b841e3c5c751868f86da1b74a45827e883b3edca2e829704f61c1495c92ad218d0856743819f1d8507ce845819f1fc9033e826819f232900c60128031019e49a416a83df04fa49ca067c03124d200c489a926f0376082416680cf00ea013c012826323a607cc10a86dd21de42ca209c1590eb508569dc86b508ce44dc93941f3a3a652947d3913503760b34027903701e2068c0f986dd216608540749272842b44d48e994a51f4e40dc0d18075288645ec10a8297285e068c078802729f1085601380910d4a1abc233849124e507ce01386c082ab03941f281c703f9)) (q (ReplayFast.packedGroup 6 0x180c2a24f9b8fae192a7b9cff5034a3dca7a8c19f03423d427c9c1a31f253e3e16c821f04b13de61698f369ecb09dc3ee946706e1089e11282270c353d5627a87750f0a146a79bc21704b1123e28980af091d3cce07283e505f13c9607989269e2f145c79d4f0d839e0df43954f018c5a19ca77dc0e51ddb072c0634ed9890a10da761c2d105563ace10c828c9d47072416a83e307891fae3f587ca9d0f103c739c4512625390617693829c5b08542d34e018bd637fe34987d29353523c27549a586c619724c9c20f012252a413c418f837203cc0c7497d8f161f8a4b1c2df04ad2536083872a924f0134a284907808e22e62a8824090df011c01147ed8a721f9e321861a8fb303140598259001a4e4a3e8c1cd020204d21ffc47d07fd1f0e0d9945502451f062d387b187161e06138838086071dec3fa87790f5a16fc2d285fd0ce10bee18180b105f51d6e9f387468ea30eb439dc31107011ce621093248e0314942a246f38aca1bc63ce87908d671e2c3fa43a98b7e19ca0f5c3a9132601d43bd81eb0d6626a21d4c1eb1352198c1d446ed86c219721ffc3ff2a9d1b7e3c687aa8dbb18843e346d98f8e1b1e34985f08d83196430785548d770c1c390831c89e3140c2784375871e0dd2359c0790d3a25f2358c7c70f5a16aa355c289070d1a9e29885b08d4b1b9c3f1469f8f0a146234ec4f909d91a6e31286488d1f07b429045cd8a6a14cc01141eb83d6264a2bdd4a307ad13de17682a4896f076c0d444678f5a1f1a20ec2890b65104e33585fb0c910fc63ee830928ce0dda1d4c7e30c4222e21abc289070107ae43781eb124e01d403c81fd0dc21ba49f6897d0cce13bc2fb866a83d707ac1ab890707621a0c279897d00ea01e427687790ece0bbc4a643a78ece1de21abc66903d601d403c807706ae0dd41bb838b0bf21a0c3ee84f327da13b44be435780ea01e439a87370ef619ac2fb84ef12f90d161848376867b086414742ef80f201cc230427f80f201dc0d742158f9e1eaa104d49b0c9107f603a807303eb07a40d441eb92c618e44d284cd0c4601d44be81d9a8f2070e3bb81bb8f9e19220d7c5270b55067603d80d9018d064e005823a82bb15943d187c082ab07c437680908263010404c40cf80860902051c2c5059e3eb2050c1cb01ce542204fc02d009a033404b87db28961a9204bc1a5012101b629b85b080cf017c94f84412525017e21e843f2531013e0e6819c806b0384018c03b272500960df832b023d000601280310002483c01a8efb009e45ec0a2813f24d240dc859826321de474a027d26901ca013ca2190b2809f00d477d804f028612bc93a404f806a3bec09b9037027605548594035826e00be070806e800300c4000805f000200c409b8025009e00bc759911500a603343ec8f78805f013c000806700620094017803500da3c3400080c90d4e00c2036c0a1058e083c09b92651d8607ac0368ea30f0203e478b836d04fe1c1c39e94ab074e0c94336812d0182030c0ea8f330cde42e479b406da4ca08540f98f16806b0b1c107809f00da032409b9441006a0fc2036c13700a603243ec81f50dbe1aaa027c69f02621a3a017c001006204dc012802f03b610740278f2e805f00040188137004a01b40008031004a4b5406483e529c600ba036cec3083a013e02987d8805f032409b83e503f9000603382c7041e013c03b8031026e0094000802f00da44540a2813f22723fec83d80f90f0253548a0914f036a452c21380c1012e451c23781ba812f5364201937680db00bc0008067006204dc0128097032601b425b82d509ee04fc0ae90c680db00940188067000200bc0c98097058e083c0278077026e4fe40d7806d0182030c0ec80f901464ae498080cf03771adca6d827b052e03a417e40cf88e611bc98192f529b210dc9bb8345067215ec10440a3826e064c04b806d0182030c0ec80f9019e4fe437880a2819f03a4163820f232a0db413f87070e7a1bc4a7394aa80db04dc213806c81470b1c107836d04fe1c14383946d0e7a093ca5583ab0aba078433680ce80db4fe4074820f009e028c0368467092106be01793f9004a00c40338001032606bc0ea80a3041e0b1c060827d06da09fc383873d037506c629f954a835f11e42864193832606c40e981ae8363025c09b8427035f06bc8d34193812e4fe40c981c301f2075497f81370de206c20e1c09703264fe4163820f014607641b6827f0e0e1cf4a5781bb87a253920c9c137084e064a0d8c2c7041e013c1b6806d04fe119c382870728da1cf412794ab0756157433691a703c2033e9c780ce83274fe4163820f009e01dc051836d032643b4079813f06560c9c0e191a88327083c05193f9009e01b40c981af827e43b20c9c20f058e0db413f87070e7a119c845832b2a5e0eaa051d195027e435204bc2c7041e013c09b80a30376025c0d794ef041e013c0c980c104f9064e9fc819300da119c07480a300aa06c40a282ef1f1e143403d91a9018e11cc16b91ac83634fe40c9806d08ce028c09b850d1c820cf20d7d061028a469a04bc1bb014604dc1e883df27f2064c1b6806d012e09fc06081d50e0e1cf41d381af0cda119c85c81b08377410c0a2918a835f03c40a283270a0a46a20c9d04d028a465204bc3d100aa0db4036827f08ce1c1c39e94ab064a04b400b800b0d62) (q (ReplayFast.packedGroup 6 0x20403d807100fe06240c2888d0ff625e427d81e3210a3d74845908904e609d4042808907ea50da419c82d09ea20ca436c07d227a21b4a7e882c90db0474866485d831244f2426c0b70032095a420c8d910822132428c97d0a3521060c488df0cd202e405a807d0a1a234ca3c84f50ef6385c3f1439b8e6221041cd884d11b2062403d807d1ee2023c466439ba0861cc41cd886b12f2187405b801900fa0624187866920f219ac39b83730656095c8934847a6ce19ca41cc27708a249a21cdc84107361874334866b0e4220e44368847046a509241cc8650c3a19a43ee93ed010201fc15f887310ba2184228935487371874334839b0fba4fb446c818928f2234a1cdc61d0cd21d943e6866b0e6e0c3c1cd837303124d7c26689568737187433487650f9a18ac1cd818910710e6e30e86690eca1f34315839b1073255c266864887370e7c1c590430e6221041cd861d0cd21f749f680b9016a020403f947912e61434341860f0b6d19362f285b887371874334839b0fba4fb4326897f107251e44b3464d8cd21f743d3830f017202d413b85271eca384c2d3838b031216ec7fd839d8a1a1a121cdc62b0c3a19a4040807b00e201fc03e87e30eca1e2c3e6864d0c9213341cd8967057e257a1cdc30f04ee3d9489990b11f4a49a41ce839b010a0684792846b0a3921064408731208602dc00c8257111a0c3c30e866900fa21040c49079224e19ac1958fbe8f9307fc0f1910c8e631f24826873110a223c477188809e930c7c799c7210fae1922478cebb05ca0f7c77186690c3a22843b286230c4a1ed447885eb1df316ec3404ee38c5622aa75dc07b00fe0ada74cc54511331e5c38e48518e62221444c90430f92413446388510c5602dc03d807f003201f412b864b0fa61bf482a822b056e0b941ef83e504d23d447ad832b1e92067c0d18f5c92030c1c087831e91331f2482688c71202042c74c87cd0e322264748c307063d1cc63e4904d0e623a444634e99a6be133447e4e918c562264458c22d10230c1ca32444da00206847a5444b88961134a1b4731a0861cc400c8297001208ec7488297116201f403f911d016e006412b83df1e662042748c0b70032095c14b80ab00fe08b47b68e911d323b8c13382fd24193a6605b807b00fe098c7ef8e991cde0f7c7998ef91d760cac0d0884c9d2302ac00493a123563a444234f6d852e02dc055807b00fe01f47c48f6c9edf18741cf83c88e6302dc14b80ab05fa1cc27adc07b00fa3d6c7a8473184ee1f2482680b700320a5c05a8081001201fc7c283eb07160f3c7d68f6f20c608fc15f88e90c560c3c39883729f5b09dc040807f107216d42e788ab1f2b18ac31388e49f0b0a5c03d800900320f847ca836d1f5a08ec7c24f95852e002400c8f949fbf098c1308ef69f5b0a7414c8fac9fbb4ecca1248b180fe0bac8e64811902222c44264fd58f9a3e6638c94249f2b3dbc11d90629f130a7c17e91309edf01ec03e829d05323dba7c2cf990536476a7a7c62b11411cc63988eb18f9e192a757c5270a893a4603f8ff31d2206840d190049d233fcc03d807f1e9e067c7c248b180f601fc7ca81a122bd22ae33488a18c3a527241ccf8910e5205e22885a49023474484b832b2379200e22884e88f9302dc00c825706c2410c7ea88030f92204408788948f93005c1b08009023202aca2080b51142202c40b882d031220e445587c903fe40da41cc0ab0012510400c807d20ee3a441268263107241d483f859504811f2619582630f9122ae03d807d1d5e39a419581a51d620f8475648a1821e226445881891142047445548a180fa3a4403188a0900700240559441109a3f744014fd5802e0d840048119208601fc03e8fd5109a21444018847061e0c7c38b872310c20c3c8034fdd90ca02e405a885910c214344358063023a13d47544fd5802e0d840048119016e006412b904320163f5483988169fab402c00b83610012046405b801904ae02aca20904300f601f47ea88fd023a3f6c73b8f4904ca0f947ef4fd5a016005c1b08009023202dc00c82570156510482180b500f601fc03e8fdd023a07fc7ea81e312b9402e1b088c710222254184831f0e3e1b9c80581e311bd402e0d3818911b13f767ee8f4907c23f8a803c637023a3f741984fd5a00639ec7eb832b04ca402c1ef90069e933f547a481a11fad3f767ee836d1fa941ee31b93f4a0e70c3c03e880b105a0c7c0c487171faa3fc4a33832b06e54136821890f209a21e40c48986a0c701ec03f807d1ed2447414d911ea09b413483188bf045a1f22826d06311da02dc00c807d20e6095c826822d117d41ce14b90658012006411d506391da0c3c3348891117e188482a822b27660c7282ac07b00fe0ae2826d11b065641d27add03706563f5483981a51eb5410e05a8017026915a62b4861aa06f01ec03e91091fe206947b5502b8f8e408634985e89c2719a403f807d06ee384ca9a50118f8e1e5c2a14ff380f601fc03e8f6d221606947f949b191d20e7c4d84ffb931a0e7c46c4ff5856e02dc05583009fcb002400c824088cf119c2d34fc78f721f1a7c4c18912fd3dce33487649ecb19a47b24f5180f601f47b98f512016068c7c44f739ee6443a7cdc7211f353efe39b83729f6f0c249fb4f7b834a067c7bd4fb1816e02ac17e4fa78d261f1a7d0c7930eca) (ReplayFast.packedGroup 6 0x2fc05e80bb10320f341ca8513257d20de31e865a900b20bc4ae883d0992001c0098655100a3d2c406835d1032090470a8945106e18b47a8cf0727f93d2e41e8631000e004c1208945106e14643c193671dc71714338480592ba20f4417865509922014771881906ba20343188f4b1e0e19c27a5c05900ae16ec2c885c5106d3c1e68287f49dc70f444ce4e1580ae015470a4e37872a1eec71ac3d51c271d343fb4805905e2024709881906ba2034183863100a620143dd87ef0fe21c64393831d065e098c70bc2611e0d201618380ad000e0e2c1f581db0a3e1e1438c831d045a201404c82ba9c27015c02a83d106c6384c70ac38b071e0d6418888129c27016402b82f107aa1d0c9b393fd0cee18b42dd8591106d383e48293e2936324ec40e81ed1229268e09f81451fcd267e18f93e70f0d25764ae84e10cae267c1ae8639017e02b44d1849112bf014c003801312be09044a28f3d00ae018c4658941049a496a4d1c63900ae001c009880d11ee257c120894524b6093441b499f933e268c4d8882f03d21ffa4d8c05303da24ec03189af91ee3cf24d1c0bf015a245440c8063092226860298f3c933f02ec0568205017e12448d9499d817a02b4180497f87620faa4b9c50d0d05259e02b8055077e0c441ac495f80ae014c79e925b04c648124aec0bf017602b4248850d25c1255e132826323b1254e465824d1281251602c8057122714bc2c74909800e004c12049058ed61e0a47ed2e111ef02fc056849091e3015c02a83b5069d23b6006825691d30c441c148e587e610ec21448e180764f3a46fc00f002a006c010935d09692366242954e91a714dc2dc48cd8ba214dc2c448c787f2115245dc6410d01225611182569123101c30d488d820a04d22bdc57b0c9d16a62d488858f5a1de2440d01f204a12f47ec487f89d61dce3b981a890e718fc33f486d8c4e1922435c63d0b321962430c609064121762938542909b19041da8682908313e442086070bfe1694a148670908313e418188269073023c419c7c70ece1192413c4f909d11ff69b5845c8f9316f429485a48c9b0e541eb45a380820272043c08100fe40f200bc017010d0e6e31c85a2864f0f9c13ac2e50bd5021e00088e50736021c334807b00fe0adc44a82e50c423f1a00bc001010e19a403d807f002e0ae445d822b02bb18847ee4017810e0c3c398800104ea02dc00c82570cd202e4055808100f6006c00b807f0c6a093419382bf0bc2193415c831b0cb61544a2c854d2a9e186c24a87c90b7a14a471a815c8f9325147739223087a4892193c24d0e62000413a83270b46193605c80b70bc21cc404382750032095c82180b5003601fc31c954f079e193432887fd13621f242de92128ffb429491e9233246e16f425e89668f9301f41cf836d245625cc83b84bd2251193603f807d242244b41b6923a8b47166432d4327849a18d4040807b00fe16dc15b82b90b6a148c172822b0b7615943d286ff04d109d605b808700021cc405c808100f601fc13a8597057e178415b82b905ca08ac05b801904ae0c9c4d388ed135e09342de9230864f3e5432587cd0fa61c6437e9425112a4d2c45d4275864e3e540008731017202dc040807f04ea49b496d864b0f9a1e4c32685e11346168c978464d810201ec03f82bf0b6e267c15c85230456151213ac0b70032095c0008731017209d43e4864d0bc11f2605b801904ae09d41cd92f08c9b0e6c040807b00fe0afc47082b705720b9411585eb0e0213ee3c687b68737020403f85bb0b7a16d44744327816e006412b8731134e23b413ac24d245d09ce31d865a810f000403d807f0572231c040807f04e6241415f890b0cca021c7a7890e810f1cc41398905017202ac00d88fd010e165447b8491277a242421092cc810f021c32d4273801200642a08240847f4f9c18e408989c21972000c0010112243c39888c70c56410c11f838b0c9618ac30e807f00fa1f343e587230eca199c30286651c6e383c70a832f058e083c0dc80f3064d08fe0008731118e221482180b701560064175825705fa42d490a832b24f5062e279851c811300044638731109a021c32d80891212221405c80b70156020403f82fd03160bac1269219057e483448585e10b4648820c5c905110a02dc055800900320bf411f82eb045e09348df4089910a02e405b80ab001200642ca82fd0922241411f82eb045e4782043c0b9016e18ec31c8087275e23f448489130112242c2f385cb25dd02363b584c4810f02e405b808100fe183c31d86390c9900061cd8731010201fc0008891130e254c0438839135d021e1cd80010e62254c4c388910ffa020403d8071001201fc00c807d057e268445f8243046a44847cb91e9239e062c0c6808d010e09cc13a844a810b08bc2a44001800202143988861017202d403e89570a1a2172000c0850e6213ec4198957109a1974040807d00fe000427380b5015601f4270895d10c21f24413483392ae222403f807d04ee21840c491328ff7149430f937a89f718e44ab895d09f225ca0c2cf6708b6437a042c8410e6202e405b80b500fa14340428639079e022489e92bf073e3fec0c4887e811302244bc84fd1319022627a85031339021605c80b50a1a210439890430156006c03e865d09c24ef40ff886d1066047483c808510d613d44324085837a))))) (q (q (q (ReplayFast.packedGroup 6 0x208c260848d21bd418e7508e89087a418c0b68e89209b02fc05680592099418e05f80ad091a414a744cea1017e02b425890751d42005400384b1083202fc05680530aa2122c744805720c640b2858c74d07a9429e1ef899ca12b17142b150858b8a0e5478050438e420c8a784cf091e1611049624f09887e10ec7844f178c521922750c8f7100a01647469043210a3c5c750932100b2110425993109e2f014c78b843f087612cc7914f179eda015c0098f17087a4252842c0bb015a059c0ff50778c96504c18f504380b2401c82b843f20cd401e0298e889d1b016474692cd087e4b7a7b6c0531e7a3cce21f933a9e2f014c79c4ea189e6016402a80531d823ca478b8ea109762562797c8990a913c963f594909d1b014c78749978c7219620fbc141036607da4c8c0bd015a0bf24c7cf2f08b639d24b3c64112cd20be7999486900b401c402898f105e02fc05680532162263c1948f25100920be258882e931f3a348038329132e02fc05d805900ae410c21f9085214e264483b89590c5219243e687d30f261a4c4c78f6d0a2618fc2c990b38b7617a2821d0432149429e2108958a10b10f405f80ad09224c52746d0a7100a42147469007105f02fc0568059105e05b482650a7900a4214194805900a63c947855085817e02b402c904321093a368038329132e3a34402508b8c020c7a821d0070652410c4cb4e8d9d1a410e26889589d1b02fc056848b0962242402c805300263ca4992908b04c647da484c05900ae491a402c059100a23dc82b4805817e02b483a880511ee10f44849052905f018c41749099d1a24248114e8d80ae098c816421384260844346480580a62014746498f8812148c2a58543131d401e05f80ad00a6410c80384911d11401e1949007214e0ca482180bf015a014c24884e31e71429e82180bf015a014c85390b189223c3a853c16d2086429602980bf015a124479c509b8a5e155270bce171de941e643a81e9125141ce2ce859b0a5e1562821d07320f20ca47929042a0ff14942a15079a0fe10fc21e907920e602fc05680570026124484ad257262a422c1319200a1171544067507f8652401c83f5077817e02b421f9076a0ff02fc0568059210941e6839904320f241fa842c491264141fe194900700b20ca4792932aa0f341cc8218329087a10fc83c8f25263941e621f9073017e02b4258907789224cea839c0bf015a41cc83ac49120d1164638c83228b1b1644307858ca0e702fc056805920e6124482b5073887a23dc829907306521672839c057205a1544831c2632045410e05f80ad208612448225043a08602fc05690630652401a821c059096223dc821506389224b7a826c49120874b3481ec43d258d24262a889089eef3ddc88981a31f193dde0d2819f1eed40de02c8055211204ec807501f86f60c6a805c6250ce1402619582cd0f85401e26b84cb12d13c960b684e29d5b06e47924e798f9a39ae38c831c9cd308cca124e679cd239ec73381a11cf139a67348e6b03463ab2734c1a5033e39a2802c71b290d3fee31c865a9fe708ac119855b127d3f7e31e835d0cb53f661af865c9f7f0c1caa14fad8e8a3e9617883dc9f2b12f484a4961a386099c90b495384663e5246dc95311b616547d248db91b6132c4b0495392a63e960038013048202f405683011f4a098c13288f723c1254e2ca89529f4b02b405e830100a6001c00982411f4a23dc76d4fa580a6098447b8f029f2f09841318f049f2b1c047c4c89906393e161c583589ecb09940a4901c9ebb3a6c09e8e809eb73d6c7ae895909b224ca7aec4cf09a624ea7adc82f103a132c41143298652201605f80bb0a190ca640283291eda385246dc8db049a264270ac05900aa014c7a08ea9097a3caa194c8051eba02f405d805312b23d6c7b283291e823e1448d8f8910460d7c1e68e15119d3e2605d80ad00a604dc0f682051d913e1602a80531d520d841ae8823119e050470a83e11d910ca67ae832906c2208c0318932865301547ad896f12b23d7405e80bb12360ca47c2882306be0f34467839521b53e1605d80ad00aa04dc0f6820521210ca6402891b1eba3d6c7b28959017602b41948205104607b40a191b686530d7c46788a704ca098c19583292a853d9602a896f017a02ec02b805324ba3bcc855814310460d841af891b079a233c1ca92389eb701544028f5d00ae014c31c86831eb6497492c8ef3215607cc0a1921d10460d84178891a9eb720147ae86390d063d6c7b280bd015a099418088f725613d9602a836107be208c13292b5028642fa7adc0531eb53d764028f5d1ec93db602a8059017e02b4248933921ee4c8c21f84bd12653d9602a805900ae4b9c96890cd245a12f432e863b0c7a25864b0824d119d3d7605f80bb0cba18e4289495d9e22050474e4805817e02ec4ae851310093d2e09c8e9c92bf257c09f81451fc1257e804813b210d23f675281391d1120164028137017602b447e86570caa3d2c102835d11ee257a7a5c80511fa195c0298f4b1eb723dc79d4f4b9e9604fc8dd4f1d80aa014c7548f1d1d913d2e02a91009e3b04e47464e1580aa014c754832b1e3920de930932f0ac24d22402c8050cae257405f80bb0a2623f2402c4e112ba1324417883d100a20dc4068e151e960e2c78387ba9e9702ec05681ff07d13856406895d107a) (ReplayFast.packedGroup 6 0x462c6f251959d22464e3ad83dca31713e46e9517b801e09028bcc1c507d545c64c8817ea2df14848b1c4930c9d1fae3f58648a2bf10842b15151871e33628a7c62917f1453611c8558a28f1f3ca4851458b8a3c028a0c22b06451f0e02687c28d631994358513d86b60d3a89cc015113d44d633191338c4a2282898c1e31449215e00a8856a25b07a40d3512b83da26da894c21f05b20a52893c6850d0618fc2d751238c721a0a890c60b063d0fc633483f0a23f526c327511d8c4a18ac5d0511b8c4a18ac3118359174144663348665176544563318665183d444e2668208a21f07a4160409181aa024284ac62d2129123e23c848ea217185c1c14e75838a065a420c5bf1081025e016809689e3125c27843c98c3a0f22110c2211ce944060b886d6a1e70744a1d50f183a2065a044c361011143be1ca87ba8fb701343ed46f383a21bca86ac1d126ad16b62d693e0a14f0b649b150a58c0e13ba83ac07500ee0d12826c487206f0b7406350098cc6199c4c550078c423f0633487c69f27184c1c04f8d846a0a9a7bec5950cb6162c2c482df0676120ca9685571edb085c12b4f3fa6e20a9279ac31106a13cce11985449e4318bc33841c383864d52786c3b10d013c0e1da88ba9d8708bc3804ea185a60972746c01d0016090273ac33704b538be10b825a9ad3115415f49af8a6215524d0c5f11bfe193a4cec61906a91bde37b8064932700e4a40499181523c840c040dd81ba026a2d7c48105ba16bc2f0450f890e075c28746ad8d5a3e4c88c497d8c6618a43178dfa92c325846b685bd1ae125862e285bf1ad12566321852f0b112426070830091ef0e1c15593d491b73cf4799932490eb13ec2f548678a76008a20fc625083d20161c383ce8fff15c446c473f843e4f2a379c1090e551b6e4b0826521e51b5e06f806e8bbf177c53f82331511177e116822f153517762ee80c50bbd1b2614482b28d7b171433987f10e4e1e5419786090ac9123629287010b8a1bca205c03b28810ac603793cf0166003c9de4113860e4dea00ac055002a044c158840b087e23dc87a440b80aa014c47b8ea48563044c00a88f7095a0ac2048c1a501210ac602a9075087a437a089c2b1091a044c09d86bc82270ac4205811309c6014c32b89ae8d7b005435e82b109c6102a35ec8050651107e9b486708563102c25682b0858325f429042b191ee1af402982b121de39d2158c0150d7a1b2402982b11e060b04205811302e6401c06a81b3026e1234077804900e600b40d2841f03e20f4c78c8f3500a602fc05d847108de3cfc2878f3a883f1bbc37594530d5e107c09042b18d7a102c0898173026e123402988f7200e26840d9865713222674839829707a20ac473a802d02ab069406681548d93015c0298eee8d7b23dc00a8113081610f40b981370d7a12b48cd46bd881612b42058113002a10f498c865700ae490406884c9091a02b4024800701323f0403981a510ce21d432787d50f16146423784c12012099497990a7252d1ab60d2819f1ef9102e246840b02760054089810b017602b402a80530d5a1af4260882312d205e41b082028d7b0054356840b087e123409d8113021601540298329107605e447b820700ae495c1f28265255d1ab605f80ad09220054205843f017e02ec35684c10a1a4ce2356c48d081604ec00a843f0216015402989591046193c0bc87d503b6122e3c585208817005402b8053214a12f447b8f6d1dde256426b81131eb625a41b0835f11b50e961ee8521065b1e2c3a5418f8c2218641ac411380a6044c47b8f0e8227413447b84ad1d1900960e084c10241005600a805911ee4b3200ac015017e02b402c80250226122c94e41139d4223dc1328908812702ec0568e2e81230a7c048402587ca267200acea1091a01640899189031e45fc877805900ae45bc0148f8d0196005401286a901220a5c878826322c5009600a805900aa4224077810b206e00a4a35401580b23e3402a908901de015c8b7810b206e00a405e80bb015a00447bb872b06d6024c8c981bf059a0cac01286c904c61cfc8b183a507a20be414b82ab002a45e2049c01101761cac1b580bd015a01641ef8f0d22f2538400ac05700b245bc10782c7019601cc0248015000e09e438294db000a1ab4131809322c6102c8d1832d2331063e02c811300ae45bc1328ea0822723dc0898ea100b2015c92382652539044e17290d511ee3a84246814501a2042c02c805700aa014c02487ff02ee264c92390e32292044c0c7836b0d7a0f441ef944d25ed1af60a2802900aa01648718057248e034405e80bb015a098c8fb82f905623b0c14b8fc324e20244a6e94bf25ed044e0d980ef028a034401486db0dae1af4a298263022600943ed83072a89264e750848d002202ec395836b00b2015c9238993059a0b1c97b8f0d24e1264e02c8057248e034401480070026098c8fb823b052e0ac41558fc3132649c286ac48d21aa0164056800701323dda879c26323b943c6003934ea1df02b40038098a1ab02ec0088196a18f045435e86da9d4302fc056849100a60164793448d817e02b4248848d00a63c3c2468ea11341401e0298ec49d43401ca828ea0a0eb01540298ea4a0c737fc2f4448d91ee12347508059095e415a744c52f0aa520162608822891b10f47448805017e02b402a906300c6)) (q (ReplayFast.packedGroup 6 0x13ec2f8546b8eca0e2c3da946b27e156e633386651b8d122e0f6848aab6f501cadac75b063d56ce38c86ccab6314a431a85bd2b5f09342b255ada7e2121c8915385a70a1312ad5c47f0a1956a644285a4ab4f114422e55a58f321d8422355a38802553a938c61f24e156862a980470475567e349874883b318a40ec559da26e03a406282fe9efb14bc7be559b8b7613cc97a5599818a0b741ce559785e22682acac4870a19564e08294d8ab2355e428c4e0f9c1e1462ac7c5bb07164fc2ac6c2f11685562e3a294b8ab134e149aa41bb8376561e3db85e89bff37fc2f855818bd61ed4ac087b2ab0b0bac2f55583881241caa55c5bf295556063d493670f8155fe1768fc6aafb4fb42754d818cce19946c0557b89fa3b8aabcc78b0f7955de2798328aaeb0e2c8915573892e13d49f1557188a24db4276860709e616942dd92f4aadf16fc909465f86be197a956c305255955b639f833b86760e02ab5c62d1a8955a617685eaaacf1594ab2c79d0f65558e2de8de2aac3177494453eb87624faaaafc6630cca37f2aaec5bb0cfd556e1708256841b0c1c9fb4005841a00143828278aab30864147555789e61a0aaaac1ed07b9548e274952309dd522e33386651b7d1f9e29787e688271994a45420988261c8418e86050c020822aa9c605063938b6716864aaaa30bac15146bd8c621af2aa6c247060e18ac197554b802a2072aa4c4cd179d1a7ea3c84f50d3d115e22b954788fe120497a55238306548aaa2c5290b7a169aaa1c6670cca3002a9fc62b0c522e4aa9ed53513ca133c5e7553589b2132c4f45533aa66301427a8bf8aa6713f427c8becaa5f187488f552389e64aa2a90c07d00fe0e12a8bc4872749544626d84cd09ae28baa87d50f09aa13746a0550f946613445265307a60e145c8cb5509862e0c6401153eb870a0e0c03f861327d54fde31093f6a5534aa4a72550787620fa2a82c6670cca374aa7ec6670cca345aa7cc451299d53de333866518e9104e3eb8412a9eb0bb41ea428f85a20a3a9f5c3b127d60e14a78c2dd0d01539e314862b18c516b61c085ad0c3553961d88682a9c71f749f6936ca9c30c5c29a861aa9bf114442054dd89c20d8433054d784564882a68c4cd09ae352aa67c4f50d3e4d52a2dc04d28b5532e27e862f0b7e19c2981c4d92605448689084ea8f8314a42e587c11e01531e2ca865ea98b17149ef54c389fa340aa5fc305063952d630884a30cb152ce71a8672a96308b418e4f218a063c82a55ce01292152a62c7858b294f12149de54a58a0619c292ac49724a9528e2df85a50bfa19caa45c6630cce3752a40c18328f70c441df8382a8e70c441df8380a8e308b496d546d8eca1d141ee546b8b7617aaa31c08f08c151860878322a8af13f4a0c545583c62142a28c7190ed94e163b78776a24f449c9c2544da6ea1f343048e6aa89318047c454438e1a1f32a1fc38b0d2150ee0f181a6a87322643805435899a135c6a3542f892e13a2922c4f9248921869f38860a85b190c29d861aa853140c27c8da4a83b4d546d5415380c6054aa09c73f07014fe630a861127f1504691482651e1d4ffe31386291b654fe61298592a7eb187410453e58c2e0e029f0c04508314f6e2688da0a7ab0c441dd83808d77188435d53d1872a4e0a9e5c3110c7a186a9e4d3e725b54ed631087648d231a4432553ada7b61a6a9d5c31107114e8e1ca8fbea73708cc7df485da76a21729c3c721270d4e462818da0a70f180418e51df832e477c1c2538587623e4a9bdc2710ea14dae27e8670a6d318f41ae8350a6c71e743e5534f860e18d434653498c4e2e6a99bc5290b96457a997c38b28214c7644c8322a62738d4909530383da0b02980c7470d9e054a73cce7926bd4bfe0f481e113d94bd631c867ea5bb189c32552db860e0c72448c4051121410e821866aa5b308d404782a68d771aec33552d786220eb41c152c5a6e20a9a95fc01511954ae618392aca56307a4a1552af872a50aa190c89906410f66374874d03d20e1c1c08183071607d41ec808305ca0ada956c22b06394aae1198700a553184c9e952a781060aea952c3bf0c821a0a94cc3110fd9474e8e98c1ea5274f243fb51df832e477a7c9cf930d054a060e281c9070949de18883bd070149d61c392738702073c0cb52718cca149c937d3b50a8939e61838e78a4d318ec2c9526583d20784532526183d246da6cdc4cd1b3516462c88648a4ab140c27452538c5e140c3f4524f83c60b02898d131158d272e0f489ca8927146c2498648a48b13f46cb52398c3a187c6095237802a252a91ac015128d245600a8914a46700544a15231a0e6156a913c61d0c4222f2912d3ef06ed444e3149112a4470b4414a432d865a0f7234fc7750d3d48861838320a43b531432452198f4e1eca909c631072a19ca908c3bf0c821a1a907c63f0a5e164a906c6690c423eda852d0a50bea17dc2d5888509dd42963ee86b127da42928ffc63f0b25101e20383f90aa547ce2ca8912a28f451c3f851e986a6476e0e68101032d474e1ca8b9ca3a339e4327519585e24652893c3b1224d473e1c593fea1171d943e287cd27ce422c32551cd8b2a14bc8d64e898b2a3a228e2c7a923871ed42f451bd8cae3afa771c62d1dc546ee2938f32a35b18ec2c451a98e2e0c722c8c5910f9946662818da2a317) (q (ReplayFast.packedGroup 6 0x16462c888cf0c4a042c7cd8e908b231894085805700aa1644792838b06b20c4447c882f071e136c48d835b1045164602b8055069e0e2c792408dad0a0ca491380bf0176144c0468591130602fc05d85131c2a0ca424680ad00ae015442185a11076133c92e90fd027e46dc10283e52c85168605f80bb0a26210c24b848d0c5e0ca4331810b112e23ac1838e910e2e4d9c9f6868d0ce24d5429185a10b7611242d889ac9087016402a88432199225e19480bf0176144c246816706b641e4b3f91b690874b9c25e92d08b23023470a862f091a042c02b84cd24ba098c2c8408d8c5e0ca42468057117a22b4266849724ba02344498843115a123405d8011032e45640c4889725ae081c930889aacff25a424680bf0176016402a967f0a26424425e91a0ad43384cb11569f865248d2262c05900aa4b3c26090ca83df1f543c581ef0a3d1266077849909895a6e22485b0ad2f015c02a925d065643f289ec05700aa44f2b41d683091a5a64b4b969aad3b0624a3c569b8c464f72795c05900a63cac2b08f44ad3312342669694ad2f1234b4a893789ea005449b5695802a24cab49c4f5023a20a2b48c30906e55a3e187832ead1b16ec20f568b8ac2107a046c7eb0656023478b568980aa0cac8665687887a4c62b42c48d002a5a02b41c48d002a48d419486392d0324cc27e894aacff26cc27e8968acfb233c27e88eeacf704ec09c8ecaacf3015c02a86170c1e0d52b3bc30f071a0cbab3ad5c72ce708ac13882b2ace3190c2c7861706b1585e297805900ae585ab37c2e507cd24ee20e828927c9123600a893a812318b4246402d805a024204bc0cd012d499e331926699c7198c67152398c4248e2089c6210225112e03c844aacdb187c428544f809a513a7b2c2631ec93df631d8f7c9d5b01d47565193a326521a7d0c61f1f4159ae17b82f5018d59a61c59488accf18e433f82e3224559960879486acc718fc2ed8680acc30bc46ffcdff0c95597e24b818909d559760739482a82f505c9f49486acb71a0416e936d070a041c0cb565987ce3bee16b8efaacaf0ee41db80c6ab6b56d4b11565583d2146ab29c2bb05720bd414a565189f21eeaa3fc0b128fd593e29984150aa559361c78ba48b07160c30d458f8c86163ab02c535046e15527c2cf850d2125f64be96049e9713f48a942a384ee0a8a4afc95f1d7e3d2c741564b8612592ab20c4211b71338e334866519c53f763348fdca4cf199c3348ccaa3af09c433e50f380fa01fc1c34fb381025902288c51121e63ea60eb83829f3f3e7c9338fb3053a478a7cfcf9f05320a7c7d44f9f9f3e0a6c8eb564b871e0dcab24c2d10521591e16882d70b6503de05780f6839b0734097562d8a621554b169645808e154aa18c0c12861568630b821b2b41064e00e8192ac87099495a564187f2008a7f4d63d202a3a2c09f8fe8ac7f03bc090563dac763a9c0a2908eac7704e409d8ec6ac730b6c14a5637880a1152b1ad4291b3a13f46e0471b8e360c72915cf11250a0994915563385be0962b11c38f07ad54468db930b07a64ad295ed2bd25ce19bc975504fac46413a8e0c6432c3a186a773c38f1845255e7738ed312ae4702a87d5112a1d58c61168268ac5f08b4a12562d8a6216dca648554ac3b0c4cb16560780ae02f4b034ee79dce5872b16c315004558ae1708258ac5349e4986836d22b53b9e13382611dcd0fc631083f0ac4f0e3c1ca8c24ac47588c86c5625871e0dc2b11c13b1e355726ae48a590a062932b10ca632c3f13d452b561da42a255c77e561b86360feab0cc7270fe103fe07e80ff0c3557ce31295f2ac2f165431d858e86a30c541a8561586be0d42b09c309060e30a2b08cfd529214fee9fd9212ac1f09349ec560d85e238dab05c38f228958261268de09c87390c36c560780aa02ec1e5834ea7ff192ca4893feac0b189c6d94b8d849a2e32b01c2f11f8d451e1788bc8a017451c80556018b7e4f7a6dbcd7109a236daaffc629126557f6797831cabf702c405783ccabf3149c2d242d585aa0f32afbc5bd22bd470e3c991c2abeb08bcaf0557daafa1f72ae1d5c3055157ce317863118d557c67098672a70b125c9c249a98c5e140c24b89a90ce153c61ca8699228902162078084a6db0f04a78838089ab299426a8da0910b22149b655ef899a136c52751138c3a444aaf6c4cd18c1538e18293f6a8931994a714867a892151229cc53910cd57ae2798684abd3182c27547eb8c4a1faa046c08d0f955576279955c83b313340ec55e789e616ec34355e583da3b1c09d908ea70b18dc9c255e3aafa1c5a9c2c11d270951462708362a70b4e1427543a7874e1172423c8470f654c4e1ca85bf26251dfe18f94510989142635a877f0a11504e18894131e69578617888751d5d563e3cd87930e9a1ed41ea958f0bd5577e31784970a0626a49fe55dd98de0e546e155dba24656b428655d986c63feaaebc78d0e01558e2df95628edb1db426255d5846a4f22ae9c3070c6e1e823b0c7610f3157461198b30ab9f0d7c32d558b8eca562aae6d0ef27f74fec96d55cb8c5e18c45c955c989f213f452554c389f2530aae3c5270b4d57162df85a6ab8308ccae0485d8cca2172ae1c7150f353cfe1768f3eab834b6c44c8eae96e3199c3328b709f133e247575503aa0617c2adfc6d50f1d56f6acf83d4ab77) (ReplayFast.packedGroup 6 0x85c1a58962925317742f084870d05246e16e8294921b199448687ad0b4a528c2fa8698921b1fcc3e385f30ce523e631a824d2ced11de23b843691e7595c34148f1881e150a326ce130c99239e47381a3033e3e2a473cf75034a4442471c8e71ea5178e4718f4c81af178c06b85e491df3d647ff81a1202923ae7fb81a12019239e80781a11ff1238e7f881a1200523567c3819f1ee1233e0d1910c918708b41178c12918323045cc822d16752306119822f163522f64ae814b027e432a456c8ad029604fc85e48ad917a3a6a019c8ad029600ca45ec1411e0922b676e81411d290d0e12e82590686088a453c01d0231006e00d8418912714c4449489b81fe046244bd3b1019d224eb23950a851b089c146487b88fe231a433c6470b39214e2b6861a804f009c03248498c5618a46214843811e2772417c00b105d20f61878372907707540544243808e008c20a8242905f007c20c48298042007cb0d482381c601ba40ec0390aa6090240cd30726090b66297948c843f087c16c825690273db401c80b1288104b6194825d020a0304096480d8c76097406080a8839b04040e648098152536405790508fb745141788e348eb31d640f681e913811d6650f81e315811bde37b8d251456078c56646f78dee2c340f08a6c8def07b40f489ce8d7f0b5ca79938e89ff171c27f86708d730b8412e46a18d4217f443346a1a89a192a121c04704851a3623f84548b4316fc8e18eae864f0e2c3da832689f7103c2f484fb0a8516461d4838b2cdd157e3d187f28a3f149c3cb87ad2cea1512262d1c50b4912fe0238fb2893313ccaba83d688d319a4927441f8ac24b4a194c22304b5084e110954f2b4600841a1825a840b070425d963e83e711bc47241ef88d20fd42144125838204920b6c5310b65047e1ad88f0822b13849cf409383b60f8caab851a811b09342b3401180225a52019c13f213900460149683091a016402a8011011a00cc194939f09e61a0c0498823002a045408e881c822b015c02a80531d4e42a487a81f304ca42f2019c48d0022047c08a811d006620ea08fc4cd099e20ea08ac08d00220c9402a8367219502362718329126e1232019c011091a3c5c3ea878b2d261462008c0bf01761434014848d006613d4008884d11a90046046848d0022078c0f68852802300cc05680bb040a023402c80530022001c08a84c11d8204ec08c900e822b00cc05680bb040a00a4046811500aa421c1b486572125045624684cf017602b40b681151126213444d820503da047a0b6d68302da539442688c282db123426780bb015a01540298011000e081408c8fe8823f016402a81ee822b123426784c52d0602ec056805900aa014c08a811f040a58f40b6892903da07be84784c1233d05b6314882e823f0154029884d0d0623ac1f086292c7a20ba08ac01522460e2c08a89152816232a08ac309091a02ec056805500a60f44adb82052bc90236246803309ea20a2019c0150052123405d80ad00aa014c194808d1076202440684cd0c523c5c42689670f9a1f2c3ea82051032204c38c876b0f1607bc41794252caa126401981150d721afca2586a100ca3b243ed8ea8811b0ca4014848d017602b402b8053011a05b4475884d12ce24a4102811f121a07b408591931d9209948b9416d811a12342678f170c521f543c5941910921f3438c848d017602b4029884d12ce0814109810b105e23cc0f68323243a099c764408d891a133c19488bd11263c5c42687d511361e2c0f6851e805344e4b41808d0b225a5424680150052252c264801509fa107c2dd8758805312fcb41808d0b225a5432384e30b42132405f80bb0a26123409b816d02e648dc27e968d002a015c02a805309fa107c2af90ab22e63bcc01490308abf016402a85611e564684873905b005303443ed80290ded12feb41808d0b225a54264848d1e2e1f2c9b380150c52187405f80bb0a26016402a8307246e198c27e8675083e16ec3ac84bf0656158487344bf80b2015c02a924b2156157c25f868c8eb318a402c80571282164c29785232a3224fa2d0c4c9091a3c5c3e59367002a02fc05d85130eb216844a547598992123400a80bf0176144c4a58f170f964d9c02c805700aa13f433a841f25a248b41c585bb2d160d3c47185930a6e16fc47345a180ae13f42d086748deb14dc20e421380aa3c741099017027e3faa109c13b028a424208fc137091a02ec0568055040a24a478e81ed202e04ec848408d811a02fc05d8513091a016402b8055246e198c2c8861d0c4a20f434d87cb26ce1d6427e86751c2a4ca492e90fd274e5a5c16684bf2d1603bc0df813b023e084c37a47598b2248dc41e808d017e02ec2899685002a016402b805500a64ca492e90fd1e8241b420f87eb2d1611c421680ef037e04ec3ac93b9024120f6b4c8591891a48dc2c884fd2d3d16464b4968506510236b418011000e02344608591023225bc41e810b091a015c02a887b108626cc3148f491e2e0c1418387d711de1d341ad8359239e24ba421c48d065202241af892f2cfa07a48ca483d891a016402a84cd099e26cc41e832902ce208e25d84b90a2e42222c8c08d12de5a0c246805500a6164426684cf136620f4044820702fd1646046896f017e02ec28984c510850236b41848d2d0a0ca404688a70b2225a22d0d6892459)))) (q (q (ReplayFast.packedGroup 6 0x15cc35c55e987d20f9c7548680a15f1fbc39787752bd20dca84bc083053a425c14f90aeabe310049de475381b2026a26fc5bf2b8d10a62378517097210a43a984deabcb18fc34155cf871a0e7c67b55c984ee55122a1c7c50c06150a93ac289215249d23b8cca10ee23ea2ae1c0fb032d0536087814d2b663a42adec401086945b6b138c32a2c316dc24088c6a2bb58d46f44ebda2ba458475e826322d9458613382611d7145768b08eb704ca4572addc37d0de521d62e288751d8556deae18544ab6b0a2415c53838c424e0aad7d2632416098c7a355ab876256b2ad4d2d70ea20eb40808f8f06b14b063019374a32707840879192a4db18a46ca513fa58249b41b6913eab4356f42f55597821e4fdaabac73f1fd555ae00f800f02313bb6040847f1dd9555e864904502763c3aaa7cd9909fa36f2aa0c1d12b5541c6b1585b28acf10842b34f45a2063d1409d90709d7f18f40e68352874f11441d3880281d303a49ce48bd917a3afa962c08f2589549e1509531063954662dd816ca9474ecca3850b185e242c2a41c5bb04e951461338446a89b0a242db544b8bba179424085b6a85b02c412b53f9842e241a7abc4891ead4fbe111825885fb0b4417e47d98af21f6421b53b98a621562983c0e7260d4ca6074930788f61242968c0e925a115fe08381090afd214e0b094408aef15dc429458787060a522bfc57f0b0e186a2c1c57d0b054b9e18993f928594b4616b948280cb03440a58064a4c3003ca20522d844e0a52216c6cb0e8210b2913d3bb0245487e260842c85fb0aac17e41d383a604d28fbc2171171473e9ae861aa31f0b8424285e081db03b4395486f87f621ba2b7c1cb0906144a2b4c56f0ad1454698a843d1e71331e3328cc69faf4544693492f925e337c1c68c8e993f322c694838d19b530ae6158c39073e327a615c395071e30aa616c92f072a0e3c6164ebfa31e3afc0a190869ec730dc1cf8c9c9ebf050c0a4814b1fad0a767af829d05323d8a7afcf5f053642628e2c66927ed331e3338669198d4186830845b1ead470e077944ea34308cc5ed5195a3de48bc1318f14a3030e1c0e78380a2e7568411e499f821e267a820c38f072a30a2819d0411d1e09948194ee7872a3b9a660ccc118da0e3468751598c5e55aa8a6c63d2b9d0cb60f6832d0a3544461af834e94870e3c521490b8cd2199448548ef8fc61b9c0d346ad8d5a23ba877c61d28d9193632690eea21b13cc42650f189ea454a873c4512b5213a286ec63b0cb142e69f784ee91a7020403f88d2a00308ac15a4fefa17216d27c1c3092b6911362268fee9f033e0488381a320013ddea288996816b02e405a850c9da319a4738c1e928d939be0d18f8291c73ddc4714e6d9cde3b4473682991ce13b4614d829d1da1000605b80b500020f1203ec07f00fa0efc9d54ef780fe01f48c04ecf873e1fa2737ce6f1d9e0a7c77b50cb86020ad2855c021003e0c6a7c3c52f1f0d42a6298801f0512107415f909189021152847c07f01020afa844c417229941e614486c920b70ae406d8098a0a30dfc30d43db8c7213cc341838b0a2e0f6a818c38f2be2588a80bc30d021a0c7a80ac15f06a5084610582110639403e1198b10902318ac408500d980e08bc5944b77846608b45bb47a58c120c723b8c6970f491d4e3a98770a00715243cd87212aa64eda7ffc2890ea13fe629290109fef27d411a8a709fe35724b108a6c9fd7190c1ac4fdd8a6e16ca7d4c6352b5d38b629485bd1c593e2e0e294fe9ee35264b184f2b839607149544e87876256b48918e8727e13b261bf90d50b593b061838635049a52c42b2879d0e2d3a1eb2c9506946716f42f44a238a6e173c2d9445788ae173c5348a2314023b0453295c113d9115e31f86811446115c5198362948719a49c14a339d82299430f83b113da28441198fdc8a3f0b9428f4a239d82299479589ed08ae290c53485cf1e06288c1b482f127e20e2caa08a3294873b0453284570a4e3abc3c8879b0f4e1c84a128a11077e51cc13885a70b764fc4781836894670efc7644069861201a222bcf7114d6115c53485cf1c6a4fc470a860c88af167c7b88a6b146618fc32e8ec114ca12b4521848914b2115c7434f87843e164a7bec22f1d5d3dd607f80229ee327b47608f2514c93dae1d883e69eb308d43504f498c36164c1118f489ea73b6c21f91f69e9b0034a934f4985be0d1c12b4f2b846627b2792c2330d413c762e78f029d9350945084ec19d82122472f8e611f4e122476085e90b763bcc7644efb81be07fa779d3f11efa4bd2764ca6b2a1e138c99d4ec18c7e1654535950f0c9e1f343e987750d263b0424a8a430bd216ec33f84f314b213a4224845100da29a2760c52f0c7e186c182859514d6543c32787cb0e461f4c349875f14662684acb85e9144616ec781868114020e2c1db862b112a0cbc907826508361112754c4871df538d62e792f49c2f56ec2a44e15890e11fc0364d2d83a23ea2650c24d2d1d30ee61d8e171dc130ee61d826504c6479261dd1cb04ce487a566c30b063d28ae1308ef493674bd486e93f0935b18a427a93dc93072cfc1198b1c92df0e7c18783709007125c401495d8c56192a46ac289070a0e0408390f0919f257446788d492d3171431693de92bb069446a4937834a067c7b5492f9a5a32841cf8c3a8697) (q (ReplayFast.packedGroup 6 0x4a3a860c70921f643044099288a1f70b0c87d834b10264b0a87dc0392726038c87d5227a6de3d22216c42d024534160e084c1244e34128cbcfc3263e116c98841bf836606fc8cb4f7580ea516a202c0810c3610147ba56cf88fe58dab65c5b12d954dbe9b795c2abbf0624aef490d8b7e24328a8c62922a15b361788d0ea6170fcc0ab52a1897a12ec95052fba5f6130425d92f8a5f74bec25e930a8857185425a415780a211c4215412980a6055c09488df00455b2e89482b6903b00e4120852f10394a7631488a0830b0614876503b813e40ea4acc21712b2090286bd0d7097a0f4c94e50d7a1ae12f497b442d88e210b2b64c29713255b1e01c8240902705841a0881284fb09f40629136ad8b199c7fc56c38cca1d92716c6271c595afea26848108395af601f8240ad3f198c3348ce4ad33083c163827a850f14fc14385b2a09b0a2415b488980f60ad4444494d80fe41321bdc1cf06f625328eacc4718fa1084631429ba3aa3e7414d91e08a8f14941198546acb7303c2818beea7234e446ee55d189f213d46a54fd59faa1922436c3b10701085643682152a89424e33186ba836f06dc0e09092a5e34bc48d9542da85a4e4a7bac053006e3dd2978c517267548be11795d0883f4bc420f922e9d531a047548682ac77543c6af84cf1475588eb51969ea9335264137512d851205b2352c6a5225956de174822f2b6d4a4e9499144ac43543c52a8d4909b23692869c4b90976434aa1cc6130c2e162a734c233287239a2af1c22b2849574e29288f0ab6757c42c955a98cce19a45d548f98c3e3dca21cc38d087223e242ec61f10b956660e88198a833078c087948727df56cc0a9c4d902a54e6e178939aa003020c800508b8c3a422a9f1cee719614dae06f94588037002400d4fe3956a043c5044e859d0a050c7f14e77828239da981c5bf20554abe0c495e3290d48b63238364a243069c37186e127ce4fb48904a9b821e2a6a90fc38d107940662e285e89f1306944194f83a03259ec8494d218c2e4fba584c30904663e2254dc1e11f0529a66038a9b03d22f0a4e5c9cb1a422c240f08a68993f067cb114c2b9856327a8e9c6130c3248b28c7c10303a5458e1cf87baa2a318ac3128c6ca14b57cc31b8c94a06f13d41d34fd9ac6a375a7a8c62d2d310c5618a95a89a0b11bc90f4c118c5e4daa406c63d101928ae1338a2a8b0b030460840cb8b0a463a013c0cb004d081609e820483e712e40f9497d8c8e25f260fc663255d0f061e0965a983b199c852451188fe1442104c6210411305e31095d298230edcacc4c0b827a58ea4bec62512f9300669f8d5709fa35325fac5b10b6e121481b4be7847a534c1204bd981b204c25e3c61d0c42300a35bc04d037e1ada4cec61113392ece5d99151087e10ec7914bb3a6424c442208f26973b183c30b95bc95933c4436292de944f0b7c12e49cb9396078c0f68ac89397272c51349f389b6458ca0c46ed9ec20dda1d2c1e90749131e26386ec8ec31d849a9478389fa3d42263d54309122f645fa8c0b0f062e742638e592c423002263cc0b098e2f1c270865713e639349814b9d89122f6460584c7178e2e7427089f31cbe4c0a5cec48917ea1e0c72c86590c46302c2638bc70c7218f460f84fd23a50cb6178832c8f1313847ec478397ea302c2658bd8898f302c5fa84c7099a133c60e878913e5131e26386edad7a3072263cbf50dda307c60584fd0a16131c5ce835d0c0f122497044c78dda307c5fa8c0b09fa2f9c28c878326ce55ec60b862f26d616ec3c3876f0f0a1e4c3c489f3023a4f8c263860708364734608478997ea1bb460f8c0b09fa34145ec46ed97ea302c37684f518011bb6b5e8c1d2d7e302c37685190f121a4c3c3876f0f0a5af460e863917ea17a42dd8f030d022e741d893e3176617dc7b946edad7a307431c8bf51816132426786ed13e55b063b287852056557428c56bfad1627cab5ecc0b17ea13344d68c00a92717148154ca18c6a32827bcc2591ef214d42aa4ecf89fa3b3a608cc1111e22f6278bd4931e2d5696478840f2b495aee31d91cd1226426c1708f6cad7346cc32b918caa73072ca9c4d05981634143fa957b182e1384b564d059816132c68256b783d21932114c2530451023631b842101195ad6187907aad670bb4709c62f071e52dc70993fca3a7307c8e987e8ad630d4c8ed8382ad5f0624abe4e019c02192ab56c63b0dd95aae2928fa8ad5316547ef40cf843a1534067568997ae2ee4b448b8ead4f4b74b52cf730f995a8e2df85c51bed5a7e6fd85bd1bf95a6629485cb0ac94dc60479371055121d61758874ad2f173c03650958a6e14ec14a455f8a4a3b8c2af9094a8eb16dc2d882dd0bc9425e42385e89ec301dca3a429da12e0a747b0414d823a0532145c28b04515a4e1d885cf27e15a3e1af8114a63b08cc98e8f32a7df0d4c1aa82df27dd54061789500910b114444285a4ad1b043c106568b8c720222af4d5e90d05088e111962aad130e543ed5685876257a4a72567f84564d2aa81c1e92a05485612692149cd70c1c73586f904d159f611987a4831716ec0c58686a9e3198ca7856758f6e59be3ca8fa88f4b18843e3866b0f2e1c843d25659846a59563c987190f4b1e942a25643899a3c5ab1fc38f0ce958f600a92350792252aafec3092bf9588626590f0ac37) (ReplayFast.packedGroup 6 0xc3608e83070efd0c2e74b82611d290a7675e88ad0296050401982611d2d081e13190a2824b39b47cf8143053902f62de9568815b178433f4007800e004202cc62710ad004e2de84c6800f081c056835f002a245402c8057246a44e40038233127e004c321852f0b260bc42dd95ff1c0101263dc87488027081c056835f246a44e4003859b002a08cc49f822b122a015c02a80531456155484d86170c1e25041ac8627287d001e10380ad22720d7c91a8015064a001c009871b0f12250496e86270f9a1f4c3c987190f460c74a128609060a0c2c18688f512ce252c02480bd0476179c2b181250ac9179e2dd85cb225a250a092c01512ce252c4a09235017e01542b086f32c7a0e2c1c08933051254542609104817b02fc05e805900ae014c8fe91cb135e15842f395ae8093005489c87f900b2015c02a80530092001c009893f0482151c8fe8ee12396428401583f30de61a2c36181248f13005402c80570c86163c4a28537127e49c4919471b922a081c056913906be48d400a859b05e2190c38d831d0e421f5caff864a8e37015c02a83050c023e12056c0150e36251c46580bd015a015c0298789113e0c0461d489f802a232c89c8307122a001c009822b04824b6cb0b871712821c8c31a824d2c1e0cbc4a5838b2aee448a3c4d139002a2454003801312661e24115824125b6585c38e89410dfa0bc49a54789840e195c00a8915017a02b402c805700aa0c04178889f046624fcb0b87891281227e02b805521323efc19591be90af16f4700481d8cce1f12409d2fb21b51f0e2668f168f1309348519217097a486a38dd22d040d1bce2b0900a8af704dc0084207922a44e4103871b246a0054246878913623d6c2bd86f311951e2600a805900aa014c0bf84c910ae24cc0f48f17210e13048c4457b80ae01541a7838b0af51bce9af87d70e9a39e41ee822b05ca1bca38dc71b0f12015402b899d2cf24f2cb03939f09c2552a38dc0150e36227a375c6eb23cd1c6e48a87890c7a015402b8355060a0d3c1c580bd015a014c18086f305e208ac77e90b5027e1c6a3c4d2bf017a02ec3e183cd122a02b41808789246d1f0e9cf84e100211e261ca82f124f51bce02b805312ad1bae2b091f08dbf099c77846cba5f64362357c3b12a425a122becf3d2d0e4c9216ec5b10b6e0b74146447185b6474a226c30f06122e5a216ce450db110168ec865723c50d2e2e78ef2868f4e3435342cf8c7a1e22162d5b1058755942f541f78a6a085c2aa41c18dbe57e20dfcb77201904a6094844c836706cc0d181a1202506ce7ab819f1f2105ae57c8aef0a062c32094cf81034a067c7b44123aa66596c5fd409fa3663f3c04f906881933ef40d29190814f1c5415140a58cfe0f3a051c039042e4e4c05880b31e6e028c3ec952d1039028e0298039042e50b49c980ab01623cdc32180a30afa15cc12091cf2c9e5872051c217007250b49c980b11e6e51bc071936b09ca014c4ac856d014647dc05381230252190c2ae8137064a03240b5908d23363e448da84bd07e610ec03984711a0a055c75691b1037e445c7a480a50de505ae09b8325019202cc05781b30a1a05ac25c846f1a82256c21d87c321bd06ce19285170a1a05ae87b93411f9a12f423880730f8504a601c9393014e038c05980af26d64674094851702d504a601c939301c64c9c05980af025211cc0b5c50d264504a601c939301623cdca378217285a2564053812301c6438c9b5919d036613947e18073009a028c2b68643026e0c9406487090f861abca278f750dd603bc8a481f720ae435c0b492268247132401c8217285a51bc9c991f7015604a2053c0a7024600e49c9946f042e50b419280e326d613947e19321233a05ac82b96c9013d029e091803909ca085ca16946f27260c94071936b058a029c0ba91af1f96419c11d8297013d029e01c939309ca038c7dc8039272602c479b946f042e50b44ac936b0192038c19286430ada028c09182c5026e01cc0539013236a03bc238944f037207040df9117058646c2053c07328de4dac09b8217007250b4192939301c6032427282cf08e25b2405342cf8366513c0779044858b016c0b4816b15910b0e7a495bb0de651cc28a412380724e4ca3782c302ea048c07190c88587048c01c939301c643d2091d46f00b6204c0b18ac8814700e4a378217285a0c94384936b09ca028c4c9829702460b141a3834b02c64be4161929e858b0b3c1628fc5265a469404f816b20bd0b3e94f917f1f5e05ac81d41238e12028c01c939301623cdc0298217285a25642b689930c86038c27284c9014a5b2c0919327059e0b149454347a1d60b1485b4123842e00e4a16939301623cdc321936b28de0d2ca238347080a05ea052c0ab0622473a051c99300724e4c0588f3728de085ca168959064a038c9b584e5052e430405180a5014f4cf48da8fd102d6027c83540a5814e029409b8325097a048c365874111ca22e498d40a3a18200e49c980b11e6e51bc10b942d12b202942ae8137064a038c38482c5014612f4216843b27f24a5a051d0c1007251bc10b942d052e0c94384936b09ca028c01c93930156085c02980b11e6e50b44ac856d0c8643ea051c2c5059e028c8be9291013e05ac81c50fba6ba3d22860d0c1058a00e49c980e30e1242ec16282cf00724e4c07187090696))) (q (ReplayFast.packedGroup 6 0x55a7d9c1cd06b13e7e2ed85d9018d3e16331941a9f03198c3328df299af199466b4f699282186a7adc2e51bfd3b0605a8ec10f9a18747a4c0550ec93cde1b392e89e4716fc2f44f1b80aa3d3a78bc39f2ca213e40c490ae9ddb300427c85031a813b9e27c87e88c9b13e43264ec18c9652443158c509d6f17442e980c69d5b3ab46188ead2b9e325a466c5d1119a11f40364eada7c60e347738c509aa7227c0364ab5856e4ec4b5e4a2b844e0a4a45cc31103a20e0a42cd1db06b1214692880d907d51dfe2288497031248942774773899a22e238dc61d2d4d0c3e3b984ee829b078c267814c816b02d4515871b2d16015442888590c3e0c3c4f283070cd61c84119831c861f28ac38d968b016a21447568859156a0c3c30f863900aa3b041c593f1224613cc6a9893d0efe26726a9c61f1d6d1dfe5e9877f0b9e354a760c0550fba19ac39187212d6a24045e74ead94561c6cb4580b510a2216431c94e509e6187cb4580551d5a3ade0f1866b2cda1c84480953c9d5b18e43578bd30efe0c1cb498d52956b01547568ba490b3015451a968d17a9214656b8a9104eb0154b3e40b594561c6c31c8eb70c3e09d4428835d076a213405a899c90a35a2c02a89fb188e2e3c0f1810f0cd61ba40d3818310a2308ca7193d290a3043c02a8fb684eb015442c8a9115aa2a841ae940b076a213478189ad099213cc2dd8ab510a2401c0ed869304ea0fb275bca2b0e365a2c02a8ad7146a31246ac8bd503c6502c4268621099213cc428494984ee131a3c4c38b2a991c6e51587890e36015430f866b0e423adc4a48c4f17b60c1c8d0831c929325244dec3b513793ade51587890e36015430f87c70d263b041ad8eec937b19041ad899c8f131c6c30f8a2b00aa26f433587210f1228ec5ed810f04660c8a3c4c0550c3e19ac39087dd27da22842ff86230c5618a478b8789194e53942798ec1290213aa3c4c0550f123ada78bc05517a228c4087908a9ddb0ed4781948307cd3aa64948680937b1c6c30f805515b626f43b287cd26ca2b42753c7910f4e571a743c63f0d5d28ae5158cef00aa3a1a515ca2b00aa3aa430f8ea69d5301545ea86211d4f0bc46a8d46b280528ae38d8ea700aa3aa451580552cfa3542760c0551092228238dcd6500aa1c6c4504ea795b63a9c56b4eb793f659945c74ead9fc60832753cad515a213347534ea98c3e015488f910f1abd3a9e30f8055223e2b6a743d67d17713a061789192806700cc740916702864202740c0331d6d26ce1f189b281d703ac4a3430d892e0c324c7c98f1e45116e7dc92d508b64b1a000c3b50002251a736c6832a2e1a0270ec4f52801357613b85bd2a8a4864ab44d5392a6356a186c63706190d564a083549aa355245e94d05aa3a0aca5fad0ab2be12b2630a86192b6528aeb3e8bda929b0ec4a7295950d0116b686a8197063216b206dc0db0135001e003894c8d5f001c35749b3800e3aa24d8c00717e926b60038e86933b001caf44993800e3bb229cc0070a7121be003886e897f001c25f4973800e4b424b3c0072381173600385cc91e7001c4794959800e26ca449c0071125090e00382429297001cb354947800e595a4a2c0072cb9250e0038fb29283001cb0e493f800e54220cec0070339028600380a09267001ca8540c7800e031a011c00700452456003935c8d4b060c35248f58f521e7a1edc3db0a3923960f48fa491970bc42f848b989ea3c5a456c22b24e1227e9c6859290af078408790048eff0d743bf8c468ff30154a9747eb84661494183934f23511e2688696ae85b70a5448d82db0d011dfe5e995c11ab9029e0538eae8e3718a46a1451f8d26147c2f540a7814e1e6a2d1c28927ca513202ac66300aa199c6ab409d813a168c01f93b88af7166c2aa42ff8362186a161c1e90a4106c600381b0823f173c37a40bb840645c202ac667023e33ac05d82c325ea0bfc33386651aa601541768b57051210742da853d0d190bfe1618667023e33ac05d93f107160f5436387488587199c6aa85fb0cce047cb308cea8177199c08f8ceb0cca354c02a85bb0b9e354417f8d5501760efc1618c4485ff16ec2bd40bb8176199c3328d530bae353408f8ceb00aa576c05781cb03a21c6c1448b5705fe0bb470e81e915a51c6e1c280548d2b52e4acf95688587180c17882c31f5115ee2fd8667023e33ac1788e00823f199c3328d53023e01542bd86130c1e19e49e995410b6115ee333857b1aaa047c02a83b10bf61a042dd84871c020b949d283ea8af7001c33386651aa6047c02a83b12a42180c743969327e20d745e88d510b76311476088d516ad1236b1d9620837709c4a8c411f80aa0ec434280bb8b76448c2fd86671a9a34fc6aa84cd0375015e2e7887280ab199c3348ca8802b1a5429040118cce4dfa003c011000e0054b41808880a710f492040298a5257da00ad2350af65a54003848d099a552c00a8029119644f408f838b12965a043f54029891a590c3ea878b0f9a1c6400a84cd22725a0c01480531d2239e4085822b017612b48398ff280a7015c02980551cf208ac8ca84ad20e5024e28c955d0bd10156003805700aa014c0bf809324551bce26689ac817f481c7a0826324b902ee00380bf01760154029817907c225ca35ec24d0d791b0e8138e8104c64072345c62b1bfd179e753832b1e35) (q (ReplayFast.packedGroup 6 0x4d3e6ed8b0f03d2349a9a4c59b135d4d061758e0081d703ac1f5533d89ea0042759c5851d654cb628c95790bdd4c9e3338669141d0e1e1448386a63f59046b9531babae1f12234c4d908d14c46b3385e09faf3f5c6fa4c1d88a230727abc6670cd2326a4d1c64106a6535434148eba15e0fe415f48e791ce23ac7ab48fd934623f2122d379048a1a02346c68d0cfd4bfe41d8682839f06640e781d10d05114e22992fb8baa16c297cc5fb0db149f622a887b24f948ce9198382815b143405652f38f3a1f72543c1ed150d4bbe31486271b514b262fe926e950f07845434f63a59241047b15297abba3442829d29720a607b45854387870e4604ae1505394524a5c565498f9ade34ec2288d54879b0e048c083cc830b414c4c7813b030910ce1ff84330b6116e65ce85b884bf031412f52918a4e13ea91ad291139904fe09f92351d1d4b4698292f308764bda2b1c5250ac61bc42a252c999aa34941c68c82a2db02c405985e4998333048b6839f2c4e3262921c66328294576921915ca587198c3338c78817702cc06180baa583558c6f3505ba0b60aca95fcf4f19154a5e0f181e11a454a4653581e914514a3e6fd8de109fa36c2937c61f24dd4a2e2658a00a4fb1754342527b8cce19a46644cc58cce19a46625265ac464bba924d4bd1b95440e08e9102a04f16f481352458cd2336a921d0fb1ba213d46d9515da1f6378a7ecd63522ba3f6427a8db8a44f11fc33f511fa9f644da1e7c0af079d41be91392569e8741bc88f8f429fdb023c15449cf873e273a7c1c5e31ccd04fe7c18145027e3fb2920c3ff11b21a9a830c8c728e9414e83090529cfb39f41308e7e86874cec98c84411e790b7e16f8342a46f121433f5235acf63aaa2f1c12904c6178a195ceab06563bd2919c1cd069d48b62858ff12671474e8e992de8b734e342dc522ba71a3b6435351e7843e586c0b64f11808e1062246c48d2a1e479a784cf091e213ba6775843b1dd116e676c85b8a44f3bbc2209240a44b003c21a51c9a89616ca7cbd38d0ae21a9a4b1d48512c60faa36fc6df1f2e3b7413291e28dbf486c36f91c89e83481c95a82671e81488e2a8903ca4330334a1951fd9dde10fc9234efda3fa3bc21f1d27f24fa10f477e405380a63bba0bfc3e302fd47f6921843d249147de05880c103fd47c615595589ddb4ef45d942e385c651f2600ceed180257446b041c183823aba029c053248d47a66d58dc90a0637d284bc5bf212d40f6966903d1e1d479e8f384d9099629528f3ca6b09a636928e9cf0f087e4b328e7c489176547063448ed925e93c4678892c8a37b047464051b5ab2217c28d4c2d70bc1241648295729e233c4421e92cea34b47ac78782632451468621e91489d9756fc0a94c9facea17a263fcecb237a3b1a634d6b9235d14e63f6853912cd30f631386291a1130ce05a8bdc97b3592c64f9486955f30cc5ec8c3d155e31fc63481e90ee631d28cec6690f89309ea128c2698672f648988c330cca4672619cc37099a30ca8cec8a122a218743e287cf0c9618a431187c70d261f8c3c594e7154a17a40f492b10716062a8cdc39f2289150e32587cd0f9e1e4c2a14ff580fe01ec7fa4bd997b2464c315864b0faa1e2c3e7861d103a2bfc6df81e9286a14825ecc62b29fa2282165c22b102109fe29485cb1f5106be5ec82ba800b09fcafc81af059600128ccc61312360de4340519589ca00d415d421584e208528c9c6651e9d463e138896ea31308cc96d517f8c3a1f128bec1e3169145c61758b44a2cf0ae491182baa2631994a975073846608bc58f4587a0e6303a1c4c587071144ae97f912a958f2b1c93291311a3922e61de88b880030ec4000488980fe2222852c6292149359e2fd92c088e302d46b3437986f211c21a4c349231d3b263108f7286fb0df476451618cd25aba233c66508cd44f68b085b29d7f0d7475f45438c3e150a3b8c6350ee10f0606083c09ef31654b5d42d385a63de20aec66902b9224e8478892805318cc0144ac7958e271c0f68b04a25744ac54c4b23a9722c8a89cc6111591447e09d90fea21b338ca974e6f9e9e31ea22bc4d709ba115a2c8c5bf0f6a1fbc2c885ea89ab0ec475441d3abde13520bfc17f1cde074a885c3b12bc94426314862b18c9409e2df8dee9cdf060407c817e985b491481349378c3234b2497cc2d125d178e2f189371cde4422882c62b2691435e31390d6a1f7553c27c9198a1d70c640cb50db816207fa25bc183096d436633186651925435e314862b18cd417e82f82b281b3036415b45ad83a216b2860c22d1cf141ae2a7906aa16b18a43138bf29c7f236471f867ea15f05b415f85d508a909667c78258922714bc48983f72951426e3208ea90d020b841ac5081882a420234cc6991821422e18887c0a10f02c4098425984b20b4c15950818a5e105c8065073975a0e3c5e050719f1e41c21d9c0b1013104ae1ad83b302560d3a835c4a30c3541a607b940ea0bf494415b5057a8de23842ad503b8166030c1015039871e494a26dc4db099a294266bc66919ad409e9c88dbaa03b0c441d692d70ea2476caba500d922a259a805d0c9027e3c3a802c2b32d7a0ada7f9c62509f24f727f1c1cd22153f460eb80c69f9721342438f029f8b0c441d691e925ad3f0e1d683e89f6f0bb487743f5a84a1d6ca5b415787ea) (ReplayFast.packedGroup 6 0x4454a8492d703062fe40ec8c0496d319a48898bf895933ffc364911d1eb522461ad8fc29113453c45043cf81620f3c1f5442d885a44d491788599ace4b2445042918c020a443da442d80f644d45bf8c15045a377410484cd1b590a4638c94b085170bac2f8425385d60aa2095d0ab112101ee095897d00fa01ec2978559085a422420a8e2680fb25f42978559085a25f4297828b15922da403e82910452331c09582fb0c3a42043e288a127ce18a4a4188592c5e222203ec97d0a5e1564216807d077e25f418886432102094c1ac91db28f52da6216897d05162b245b48cc72a5d2da64be852f0ab210b44be83110fce128c72d4ac9935e423c9dc85cf21023e5c973428b8516366c564861d0f8a228489a93e70c0218a45b494b117f1366e14584132a5d0a2e216897d0a5e04ac4d7908f277242047cb831304a64b9c14585bb24ce3f1c45091350c525b32690d3c5000d338e1888fb3070511762f4845d0b765a6a564c6630cca36da4bed46b12fa30f40958ac8987b199c3328d9b29152b2630e866b11421d343148627187a2bcc4728da292fb04ac327946b0c3a1f543c587cf29fa20746df8d1705870b0c57f490b807a512a42cccb909ae329a3fcc6691f8d1a1e2d896cf0d0d173636d8eeb1dad0b5e30a8d20852b47dc1f5428f8ea24b5c7c782d6825710b412c8fcb1e063d2409591a90a5e0a3c7e5884d29da1432095c42d025609641da8fcb109a543c1ad93a507d909660959135048b53447b78d60825709147a4842d025614bc12c828f85ee156409882b900fe14bc2ac86432112105442c9653094e089a12cc12b0a5e09147a4842d0c8e4074b2482291f622b22095c2451e9210b4323812b05ee0bd4918859b0262105c2aa96050572183c14a807f062a1732095c2451e9210b412c8f49025610b43fc910d06220eb43a8873f246504ae1228f49085a09642168f49048a25f43a892d7051e1cfc00e812b032d0b5e8ed834e84b30ed43208f0305ae24a2122c42d04b214bc7a4824505660aec2ac8ebb0262010420a88592252242c9e2884c9217190c059947f277a164a42cc2852019091621682590a5e21643218f49203a0914114864712162b2684092309217242ca974859885a09647a4901d221908a618982288523190c39f829126f228ac0628ac884b33d24216864710b20acc12c8f9c90b321642168ce3076a0f9a671c6471e922164216913112f921667a4842d0c8e0d6c2cd87f9076a19047818ea901620b840378c3a8ff310b4323859b1e920d6c24487f919c6443418883ad25ae0cec42c4ce38c1e50d427188e12842236a12cd08704b125f6671897d27e90d461a894d5069d44c61d69413210f183c2bd4f9d8b3648c4b02908684b31d4414283ad06220964a1f4f6f89a2369a7a4d3b9082a423c21684170a6251ac713c4a712cd094612891c89c070ed4320899c9b033dbc0dd896e9af71f4c34987cd0e9e516a571d53f11412aa689884c68ebf4d8c604444781c20aea216ce0326a2380c21684470c3a18ac32587cd15521d7c26b8f488ebf18ac32587cd0e5e0c1c3239231082e416c30e8ae31b0209c41448cb506ee06246bd4447885a111c5c88b97171e4d8426b87cd0e9e191c7134447a90610b43239231082e416c10f8409091218ac32587d30ebe2aa45e684471342099413391c6955310b431586470c961f343a78f5b1551389e4d082e515530aec159808309ca087c2329583187510b6701842d05ca187455484d700aa1b62554c4891c0610b406d82e51c4e514459c8c55155208b40478f9ca8a318ac32587cd0e3251c4a8a4e278d162e5a701ce270912380c72d51e18c961f3438c94b10c0a2282216d451085a396c8f09515aa2a135c02a8f4f1665545659c8f4f0cce2daa8f0c48905d608b48f04e5b8912396ca97442d89121874713842d05d62c8426b8b28a8a31224a288e038992193c3e986930be21324323952f0412393c133836702ea380aa28c4c91c4f193c3e9875f09121fe4a978665098e4ee420485fb1bfe5144713550b97da062454a5509a23a2282a7ed6c30f9936066c08764a907520c26b9548a9cf07e40fd8f1ea9c719a455c513d851244f2756ccc11d5a108449754bd89ca00d415a5487895a4ee2a41cbef09a22f4aa40c1d1018d071e0c0817d038e04d2a3ec03101be05ea758c5fb1d6151ae4d786470b35516e22e85e928af11242dd86a6a897416c94a80b1052950fe42c8382a10f594c843829486773e3c19d54358b36155a865c4cf28ad15f66dc8af5197e3c5c63540ab8afa02d203dc07f00f602ac05b90ca8787190406083c31d5150ce2e7816c9e3f423ca074eed9dda02d277fca6108a2292223dc47b08f21a12195c32b1e3d3bae36d8eeb04c23bfa6a9c5371aa54f9617893e4a85b362c6e484511be15056298863f0b9e354a753cea71d5d503e2eb85d5018d4f8e667936319a1227e29b863f0b9e4f8c44f9696a8070edcb3153f988a21f229f2c2eb169d4f8e2e793dd843e3f729c8c1e909ae14829bfc27108920afa9b7c63f030f173cb4b80570d0211fc1dc850c800b061c0024ef99df217a27e3c61d1f8d23d6117926e910b062424b88848f931f2447a95b0a6c725749b195b0a6cb0bc4a81535fa6be31ac3198c8ca6bf18d431b8db0a6bb096c8f381f68a37076c1f095eb0a35)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa14114420f841e0b1c7b04f7ba6224bd20d9c1b31ef6445a75ad1a11d693dee0d98f7b1ff9239eb19962b27e1238e47386ad0876238a3f0d3b922cd06be3f081ae9f633ec41f4482789f2209a04fc09f21f1466629a82370ab145ee30a90891229453eab588dea263399492140d981b2417a88ec4cd2759089e9d88226a01b19042a5900ca233199c70e50e789ea439a888c75d0f6d43c633390f08edb199c27a87650ed9443629891c8a21314a423350ef889250ba721ce451c85436e81585e90c0617ecab350958b8a3e9e7d395848d6713f43595079973a50842a946b38a321acc77149b188fa26c280ac6630cce372a10bc21720e140460f08aee86ab00e40b1835482bf502c1f4815f2221403620b84a3082a3da27fcc5c51be53f0e17d8fc29f8f125c0084fc38b3a47920d6d3e903593d567aa94789f6f0eb4147c28f1f67190c7e24fb1a9fe0f9a7cec23324e13e4e119822f164d3dd6117823313a13dbe00e800b003e40324d1c01d0626268a7adc1892d210f0e78183b51f960f0c75491a921b60fb275fc311075a3afc96b4f4b9f9614344264f49891a138c99c4a178cd2199450b4761881e1d84ae94f35883212d2423c8472ad13be618883ad202a3f0a767c6631e953ac618883569cb70c446ee936d077e3aa26ffc663292528ce6ff8a329c4f198c2e286989bff55940144227844e416a6eec311077e0d5a6cdd31f1bf52e0642e93b71ff2131c11a8b809b2f4a3c28c4cd78cc6335a68ec19f28f1335e11a88618c3e218265dc5bb2afd321e2dd806c8a730c4429c4bdf8b7e131a5d3c78b2195163e84a91290b1d2d8ea3e817c967f49c42634b3b875a3cd2430c7c510c249ba592c483090a1a12591c02122f52c7696d84c6957b08f40034a89a5fa158491d43cd85120f32485c66729c521662dd86f48ba70a2437a85d30799209e27e8aec8f070014115885887fb010c1fe8118881b11244134005800a01ec58e8629114256e403d8005000e260c4858b1d0c52192c3e98693114219a433387470f0610346dd4783957a1e0c9ad8a88963b01ec00280071637242c578874711ca36824c1c00500f6260c58e8b1b0cce36ec57d840d83d2103258dc07b000a2c6a58ec07b000e00144c18aaf0c3a36845788c6503d2365c33392b121de0e341728cbb0d923edc5b14983800e01ec002890b9a0e347488986671a2522e63e687d70e321cbc3a68bd8914b44d495f48898cc649123c1c311082117fe48591668a87140c59f40059e4a17fc003800517762a4c5f181e90e8e1e0c26386650a851e0e5b48b228e8f18743a287471d621d922ffc0051e4a2e9c5f186690a87444c5ef441186ae4cbc36440059e4a0012206c4cd22dd00162a1840d082221643c1836b0c3a2224263866511421f743f185ff0c521e9c3b48a9517da2294228944928c60012444c00710b21e0c5b4888911722c743338982963b2fec593892985da540a45ccbbd177e1bcc5e048898c3a2a3c53f82ed25f237fa3c1cf250f06131c88c861d114217fc3148ba917da542ca2447839e4a1e0a3f5c53712cd1e0e3c1861d0fd619a4450866b0c0218a439b90b5144609c4a8583768fd756a4450862917511e0e3c18669226a22223c1d135176d150e30e85430bfa17ec808453b8cc61f12112c225233108a629d822888a714f422941598cce05623afc61f2d891a2e3178ece885b18843f541b983723dd20ecc62f0f05074e4268f030c820ed47ff8ef70ea20c4496b89bd05024354494818b8b06338a003c1d31e4a07640c58f0303a610b4003868b098e44642938f030b763f2c42683b50c3a3f1c23382e504e23aec1f582b5137a072c8fb819c8d1716ec30e85cf0ebe189c59d8bb083a707640c58f030b7610b403d868b0bf654bc7e382e51d7626f40e9468ba0c6192a003cfcb109a3c0c32083b51ffe3bdc3a8831125ae22e44a58281000e43541f5892901be15a42c18c3a83170764216868b1e4a062ca9f875fab5222820c5c1d9085a1a2c79281d9085a0ec428d84c70ebe2e5ca9f864b1bfe1f4c3ea82e50d261e2c1f58a330bd2076c5cd863f03151d7e4ae87d50f161f4c3499363076217a42dd86810d0a18fc279875f1b362fca345c07b0d16331458dd10911411fe64a582b28d170ec428d83b10c3a1a2c33288a10eca188c3da8ef88d17321cadc8f4e8a370a2446a8f92885b076403d842d0a363c0c2dd8b1b0c3a1fe43454b1b83b20df428d4983845e4a74592451b885a0764792851b10b208bc4c1451b963a0ec458d8b290c5625743e987d51bfe1a4c3c582e50bd23dac1f585bb0a3613345924b1d845e21624c1c61d16362c74b52895c8d17228442c8669045e260a216c1d90d163c0c1be842c967719a4815442d8b76187421687f98bf640aa216c07b0c8e16ec3fc842d0b2e173c66b88a0885b22ac21647f996562ebc17587f886fb213478186410ea20df496b468b80f6187434585fb0c56315c5558b3b118236de17593708d171a2c45091e10cce2db2345cb2b17320bac345442d80f610b259fc49721cd10b659f822d1c5222820ecc42d226a076403d8f251f0236dc6ee442d885a3c940ec442da26a10b403d8ddd16d2336c3348db7a22636b26cdc4cd0a312da614490790016003c564861724e61aaa564d44d2d7e11520ecd135085a303c5b48bb71592) (ReplayFast.packedGroup 6 0x3dac1f585891a9218e4351c36123ee3aa22c4c279009233a41d882a316aa146c6a3825926c635122b1cd47009233a413c82591a8a0b9417a8ea900b218e46a442a384b2351414cc2eb049a3dc4a38427984b235146a585c522b21884600924283830ba415140498092351c12c8d450b7a1884048c0552c05012604882f100923e9456881e91a8102460488d4b0c4209646a280550b7607045aa82791a924fc41c58e4084f3189c45041c1804e350c8968ca7004e350c0b682710122352c12c8d4503820e2c9f88d490b364b744d787cd04563e620e0c72d0cf9024612c8d450b8a09646a2809107161f6a048c1c127f6310c0488ca70622188402a827906ae55fc5aa427983824fec6218091194e0c446a3862100aa1f1c12c8d450f5a1e04aa241ef86220cec67141c18122329c12c9159045607040f7867329661fbc3d482e504b23514176954516aa1b246a341ef872a310c1c581c10122329c310822d16aa3ac46a38259221235120e0c091194e09648ac8271038252cc1c583950e76310a0e0c27104560b9414c82b316a9024612c9159071e024433987f717b22b42048c2590b8a3512013c027194e0c2412c89531a89009e1b582590a8202d46a591591a8a14940488d470b9608cc2a28ea70382158c3c8879b04e207bc3ce874d0dfe1c843aa874104fe1594a2f86a31886092c124875104f233a417495b7064609bc1ee8145004d02460488ce90a8202d46a582591a8a08cc3ed88750e7e0e2c5aa8eb1188502461198541016a352c12c8d450b1202442cc824d1fbe310a12cc05504b2350cb3e8bce9a6708cc7ca4287a1621efa12cc2590b760a1c69985951a9248443da87b70f521f3c32594910bfa352c2e78d470b4e09c48319473194d418e69985951a920a1c12c85bb179e418c7499424a42342cc12c5063926a1c7439086930fae17ac327949105e2352c67489bd2a1d0a469a082912b0936de17582a29a6714bc6998b552c0a154c1438935210134ce5e7862100aa08b46998db715a10a1e1438b55188601545e78f598c42528a143cc43050e16546a4895d0f9a1c647ac822b25b62f3a7acc2870b2a01ec6a44287988614bc12c85550aa658141158bcf1022352431d955b122509668318d49179e0a1c5aa82591eb2350a12ccbcf050e2d5412c816d04e248443218d53048e08b417595512c621bec3875211979e0a1c5aa8c4324221f3438c9470a423418c6a4895d18850a1e8318d4904b23f7437a8271194e0a1c621878912ba18fc3e68d4b0e5e25ba143d0631a92096490886f5194e0a1c5e786431aa6091c924822b284a584438e8d4b0dfa3c7413482f119d1492612c893521024ee2908d0630b11483e119955123071c3c9f3878d296218247995063979e09641a382751a851e267ee821f1aa51cfe17893a284b31cfc6748d47179e418c62182592b82350a12ccc43179e483c6a4825912ba352c3e5863f23061c8c3c4868084b32f3c33682cb04b1483e297863b239a1654a468e890b163db4062952ca0c733a45e78f031a9616fc9078d432d5235248319490a41f08cc8dd8ea70f3609c43908751284a329a8c1c0b50c7e483c33f868109060ec45fa473f9a8e0bc439f8d4b2956352431d85bf05e22f3c1e885eb0f6a1ecc3df879326ce1d348dd9213296e350c6218ca7239a165418895f11e864ada39fc2f107a202d47798d49155e1cfc5aa80b507a23bcc6a48aaf179e18fc2979183194e18846a08ed115a1460e05a8935062251cc30d828522f51cfe05a852f0c7e351c5e782970546329c188921128e6186c39f8ffd22710a8e11682a32a6258ba869cef301690d1e1a391cc8b1302d46a58d491d821674a4887d30d2617a42dd85c50b7e35146a385370c8616249c6806ca17f187c3108bd4a17753aca3f82029ea73d4c90050b78c2242662ca865897b31d34390873717b141ce5ee9425196141c614491dea08759345dc5013847208dc011436986c618f41b44e1389fa384a5a5d073178608b45a54e7b85720aec16889088a733bdc29c4dad9b9e093463b4c2d9cf630b46d641c3899a070a7f4c3b10a353f6e355861728993e5617883f49c37386c3a98e048a3f16f428f4f6584c60984785803524fd3d7e115815c97eb2fd49de4eeb8c42410a483cf4d120d0f1605880af07893a562b88ed884a33e3c12890709d2708ac03d4e7b985a4922429d4d90152002c05788528db71b6c95a4e7785d60bc44e946dba54242fc25c90b6840f081c36d8e7704c23bac25e8e969cef3b5c25e8e948db71b6c13382651f2905260e481cb2245050e0a48f6502863f6a605cfe91ebe39dc60581471d2539de7af8e771cf505060a090ba9d37481c95a826124b905060a091828803100471f4207a02612f484c82071d35204e8698812a4cb1d64526429d853a1b7a930d4d92b26002c00f8f34a2e30bc48b8504fabe22eca819c5cf1aa53d0e06294f29d3f4f149ce4e85a09e3a140a4813d1d3d3aae8198f43027a05247555245843e3a8415a523b896a184432c51dda92a111c037508d922a12d2809ceeb23b93b1651386b927e104ee8098ec502764232919c437086a02cc93051e18c820d4489151c78d123b6433f51a18c820ed41a8884ca2cf4f341f74ff79fee27727ecc5dd0a163f649324ffd890e544a5c0c61f17013d862ca865a8453)) (q (ReplayFast.packedGroup 6 0x3bea0fac9ed0c3e167c332907703ea16ec78193f113c60e2c95889b683eb2784293861f2156278c233861f0cca19ac374827713a209c44f68527136e3b4495882e506da49bc80081f4a0ef131c293861f06220efc83b93f10b761e0423350c78456001283fd6472a351bc64f7907720fe27bc75f86f113bd41fe4f7907f0c7227b44f086690c3e54f4b6050ab9016429e1ae8e02a0ff27bc83bc78313e91bc6378840f13c91bc61d893f10b761bc44f8969313ca4a4426346f1ad561bc483f5063849a17a486d87b70bea59ba82ec9e913da1bcc4f550599006131a7e8c13329d20faa7e1c01900123aec11d4f999ade10846da4f958672536277fceff14f53e1eb2285549ef30c44a1f4f71a53a009a7b6c6291fa93dae31686331b7114ce29985589ec309747c793aa9ad3507ca648d689087292442189cc9eab48bc5bf822d182927667ba89d89e9f177c0df81e916953d1e44891ee9e5b34c46f481e916313c7ea7492fe9d6f3adc37a428d8b9e500c02b863f05193c66126893a9c2b14bc2a9952d1ef10a36a198e15214e44e41464efba2563e92649cc8f0b7a324a3dcc7b9200d385e331967c9bf751bc8ee4df791c251bc9dc4ded85e259f4ac786031e6537862208e168393072477d4dcf8c4208b47d381bb26e536c61198700858b16f417882c49b2f0e54a5947018e021e6c390831d0c0a1e92213c427025e041425a49d993b208b44f74cdd99ba363e11e80049a570e2c1c04cdd847a4f944488fc2967f1e9459f4c8d84ba18fc44a48d991b242acad14c198f6a5612111cc3b04464adc7a3826724152e0e978933e8ac3496c9a185612649034661a804bab62345a015c04b08820344a13802a840b002c0cb40f181e2067c863949e80cb08149dd81f2804b03bc012402b80560192589c487018d12e625c802694ef12f4013493b891248a20fbc1f72ab5235630f87dc8b4716ec1a3422f8c82448c1ac851129a9029e175822f014d144631e9614854756bc1518c3a8a1f591c82f41a7834e34ac5898de103d2373c60c8621223236c21e9c50f0a2216d20f7c38b0d061a0427985bb28020f4c2f641a7970629dc66e81ef038a37dc6c78c8d183218846f085a303b6069ca0084f3255237eca6f8dce8b4730643108c8d03de0fac240c2e50db10716144893b0b462354893848122da4e3c82f41a7830630645898c8d1b1e18846f087e30ed21b9c0f78a7719ba2e0c0ed81c50582069c264810b26ae12d46e7819708120c64ad383571bed32360f78a7719ba2e0c33186651bf6146c6fb43af86ae0a2430b91c883df29dc66e8b8307160ebc1d88dfb1b2e37b478c96a303de3234318866318321884a0d4f19851244326cbca7719ba0ec46fd83af18322e0c6cb828904664724291866324dd365e53b8cdd076237ec0f78c8d0c620e2c60c8df707521fbc3c991ba94ef29dc58986690fc61dec6f08dcf2d3a36c26b5c22b269106b6087890103c606b25c1cb13170607bc6468d8f011e094c60c4a778c423062129d471045a1c743888252934f18843e241ef83de337460c8309162619a44d3835b2b2e29da4d3c1ef19ba30643108669134e380c3f1878b1bc235ac6d884cb1b2d3c1e11695509df3188433284670c124fda0f7cef906b629dc0f78db11bc2133c320928f051e30643108df70cca51545894ef983de19041478fd883df1d441d68f8f03dd3b8e33193d09d4f133c7aa4c438c5e16fca524813a60a310c78c4207840e1b7a365c8130d95352e5f4822d16c1352627e911c9a8b13f47838c109a8711e47e84853864a04dc08e8d450cae351c6a1885302665494794919f028a41626a3c43508ee007ca6c90f49a8b04dc6a2843508ee007ca6c90f89a8b04dc6a181332a4a20248d1905d028a3cb26a1d0e90cae43926a0c4cf268d34fe5e082ed165133a624b90e6994f078c29048a7801a229a621c43f25ed2d568fe92569677363c7718d9283df07bc59d48c383c613e4890489196aa230c1198b2e862b07ec448428f875a4b5c7ff8bcf062243cc1be819726ae002c00f87eb062a183c14794fb18850a3e1d692d71ffe2f3c0cb831121e64d5c005801f0fd60c54307828f06b60df41f593bf18871154a3a4bcfa9da45e25aac8c316f92b460b686a7271a3e1a3c8c61d0f2128beb4e8d54926b18eca6347bb8c52009a3cec21f02d91e46335938711411dc6182838082b3125c28181588eab18f475f835d1df2502a3a0c63b1ec11cee298913d27711bfe318832f2c321eea364c52f0b2a18eca548f6d018a0b849de91cc884718e435783612b5653942b18e8908463de22b1c3b10a361a04a728279235202c49c583ea85473d0c8d442798a363aa212cc63906ba1aba024d6a12c7d009e5e78279009233a40138c43076a190412c82a3194e07bc35742a384b235140248ce9004e310c18482a306ba0d6c6a48a2f0c4e41dc0878ad0854701246748279004e310c49a8e0283df0d6c0f74027804e0a8c5aa402780aa009c7a78d48804f09646a280271a8e14a42b186c90716329c2de8770804f012467482790ac61b241dc838b004e350c653830704b2351465087250e321cbc18e867d045609c40b682b305ee3c7a364cca7009233a413c89350c7226741b08a2f1a8234fc5688589821e078ca0b4563809233a413c825907620a8c5aa851b0ac6) (q (ReplayFast.packedGroup 6 0x27c4115807c851b173c31f8f0d051927c65cb862b17824d34a21864a917727bc2e78f1d17821d1ca44838b117527be26388ad8cca22b24f6cc0f0c4a192c3e593670fa61a4c5cb8f230bd2131c2dd912d06b22fecb2d916293c3278432549eb98121c6e38d835893d31e0c60649e7a26a303a4f2c42117dd278e2e7966927e122b64f088a08b4b2f8c2d28be30b7616fc60788ad10164fc43cd838b216122b660688ad000927863148bee8b4b149c17885eb0f6a1ea42d289df88a22fea4dbcc0f136e17d42fe8123248526de6078be3098e2fbc2a1c54317f524d61678efa92272ca41df93f10b761a54167912a90a714bc779859503ee244c2a9480b8cda150429388f11865201e31087e28553460c11a82ed055218849d98323034a562a3aec9932d2d0c561d895210c7e1a0488585cf27d607447cf8e8706220c54ab68ce28b5316a440146bfa1aa41422e6c3ad1ef11526115873a89a30bac116949929610c8611983210a91112e98e86032cf9106e822865720cd0d6620d8cd306b2193c20d8cd30c3a1f3c40e8cc288370d644058cab08363274225940b09a2277c1b0968b29ba333c65c8cd5084217149678e9525d51346a058bad1422201c13b8cce8897106c64e8cab101613845088cb900c6330c22585952d5230a4244811d1e7a202487c444b975a13845088cab00c632e4667844b08420d742228f0b23821a2466a85031e251116017910107dd106e20d8c2907a2202c2e68ccf049a0bc46558359091217c43db86fb0f2a09b4ad8806319a228449ae84e124ad106e1788cab06b2202c31e84d109c2284465c80630be21edc37d875d04da1114123841b084247cc66744d1901618f41ac84d1213232ac508806319720bc41e88ccf08421afc94f92331e091afe7a1802f086e3ca2268c2f107a20d7c49a8115250a335428594af0d7e52ec95e43599956134466983591972134c429435999560d644db8a1086b32eb42688cd30992202c1ac89dfad5a17321acc6210912277c1ac8c9c93bf30a4667824d29e20bc466a86d91d8a38ca268ccab09a232e24e8c23305e209bcb2a86f8936f134c65c480b9956333465a8bad101630a4499c40f04663cbc8c4480b9576202c6698cab199a32d42078bad046615243cd87210646043c429c2cf1421202e5d68f2519990b2e165807a900f30a4126855d026e201c669836727c64d7449d4807826e1574655844b9422333c6148cb90896108426988528b9b30a464e852f0b2a0bc42b18cd50b9a33444d7822b27462eb22e6d56f0fde1c642e685548ac7165440395d8889728442b1844a900f138486e46f19eee3fea2e6c22b25b62eb2274c3651275112e65c8c29026e0474225883b09d23fec9f88e95195643142108ccf0e82173c66695c119a113a665c8c29023a04dc225883b21863d8ca9c83e88897448c66a8cb91852047409b844b292e13a40878aba8897112c8664563ac2628446148cb9071641ec392871912022aea274ca11185232e408e8fe11076448c8248cd50897140c661435989c20d84a0596ad1852333c1a3c24d12760b867508a2707cd0a1e69c8ca516a636dc5e642598b7e3512117cc03045e2fda124c20d190108be82c8be883eb5624ab941d7821e2c2a0c7c59f0c42298477f818d892e4cf2082c62100510296241923680cf0574509405da73e0f8489140298de200a40fa89ee80531bc482e89f500520d1c4f2848913d2470439c89f080531bc482e89f50c7216544f8802900ba019c123824d13be0c440828fe306b1019e378859500ba4fc42dd95ad13ca27c431c806704b2158c4ef89d105d617bc3db8795011a27a2033c6f10b2a01749f8912313ca18e44f182f111961edc37d826d014a019cb1582e11ec24354a704067a7e2448cad68595020a24ec298854b0cae1a248d48066814b0d8c762893a80bb27c437883b1077e277c1b18ec51e3100a602e905d13ea1654014818d0716075c37883b51d8a0ee41db89f113ca18e440589e9238210840c780a5248e208c99485cc83af278c14388ca831f075c1da83b71d8a491c41189330b99063682e89f500ba00a44f2859513e21bc49f885bb13d218cc2b387952b0d00a62ca89f10de2091c12689df00520d741da91e0805316544f889e513c6232c3db875d0f2a00a49dc89e908124d4c4f6402993e2131c01489e880bb41744fa89e50b2a27c4378822b0a9a26dc4f182f111961ed43db87bf0eea1bec3a68269269609bc123824b0492277c030805d020a27847d29489036a0e2c89193f109e616ec33489e7100e27ac81585f709d213ac0c6844a820b4f2c1df8311031e041411749b7a0ba27d42ca86f113ca1544a3789b713e2277c4fb84c7148716f42948c9e93ef41744fa859513e21bc44f2855128de26dc4ef824d0a9a085c244922b00a526de1ae884d0d12122481e46f18de241744fa46f193ee27a437889ef068e27b44db89f08de31bc44fb49b7aa7a1aca4d2c2f114851bc64f6861f13d254f47674347868e1024744434793d227b44f3953d068e27dc1a584c7206e27aa1a3cd450b7616fc1a384c684ef165486e41f584ee1e0c4fa863903ea269430f89ed136e278c2649001221d09de2a086f113cd07d60fa84c713c6187c13b89d120023906720838b19764fc2800c66713d509de6ee89e10cd2278c30f87650e8a) (ReplayFast.packedGroup 6 0xd6206acb97017a149c3c18c0d17de2f8c06a8c0f0c725a2c0148f1f023a2f4c244840f09a6569487c90f521be016c32b84b12aad03565f185270b7e150a05ec0d5017a131c60785bf136d0486181880281ab0234604863f01aa04844298c0701aa02f42638be317820bc4ac7880a824302f42638bc102421694603412181aa0234604807d116a0b647448237210103565e08c0d13c21f4c17886c6817b04841ac80bd181a18747b987cd13c102f605e812106b22f040468c090696278c60388f90e8902f66078191172e18c40908359089a161c5e0859f011a302403e8297116603549ac82711fba16ec05e960c832304842c380d5181e0d643348bc1011a30240de96250bf20c143008191190e506a0dec1210b0e303c1ac8bc1011a30241388fdd05e226942dd85f329650646224808d1812190c0908c0f06b22a6429b8bc10c3612540c885bb0b6609c45fd818921720dd20c8c1210b0e0d6454c808d181258dc06280c30ba20f2c0cc8bfb0312450a090c08d181214dc03e811f083a5134b5f8c0f0b7606441e48c0d024258dc9e54121811a302429b807d083a16ec5e0811f181e06441e48c0d0cc6513445a8b970ba6048418c936711aa301c5b48595080e404a0c8cc0f17820e5417f8b96824355bc9098859098d03563968bc0817b484c3f7872f243e06f49ac87f10e4e0e546cb967720620cc406a969901e6083c38287070a0e1414a29944503220784090408d817a303c5e08355172e42145e987f10f2a17140468bee86ab02f460783550fe61a4c80c435597a602f4607862d1782582c8a2835905fe0c4426387c10f561e5499b8bee85ff01f41c58eb10b0d02f605e835917820bfc60682f10be21efc3a683d5071a24d45cb42ff9782189cb3040bd97a601f405e8c0717c6149420795d309f61e643c985bb0b7a1da43da84c70be20a2417285b5209a1124041845e817b01f42ae8be3017a30340428b9705fe44b42dd906285ff131c29485bd13be131205ec627178201f417880591c02131c2dd912c814f147c3e340858c72396a03ec07d172e021460480a7017a14c43078615065206fc11e824d0b32472a03ec0851812029c05e8531180e14fc30b8b2900fa303417588751d86303c47382ff2b1e2f0217fc3b526d102f65e980bd17820214604807d181a2ca417f8355181e18b42e2884713ee55a41c58587172e1edc18885110f2a091c2b38bee86ab01f460686391a7e02146048bef238e10841aa84c9273e0d7c17d8ec5172e093490b4355810a30245f7842100fa303431c91c71a7e13841f142ff817a34fc0428c0900fa303401482ff06aa18e45f791c70842134c1f1c2fb253d0d5605e8bc1010a30245948c0f0b8a44ac34a42ff9a7e2f0404280a700fa30342648bef080a0bfc1aa840907c510160428c0917de108469f807d181a18e48e384050cae0bec951440585f649fa1f1c08518122ca4221911126b50d567e493b90cae507ca3782fb24820f8a17fcbd3010a30245f78421180e303c091855e817b2f4c59482eb010a3024053807d181a0bfc05e81bf135e4ee4219835506ba0d8432b8b9723ce00a4470824d00c63b94778911f23f90d5605382ff017a06fc9dc89af010a01f460688b506aa479c128900d28150d5649d80a705fe02f40df8085277210cc60489e51ec90bfe0428c09014e01f4606823d283e490410b82ff223e1c241aa893b049a2e5c9118fde86ab0bfc384911f010a029c11e941f2482302403e8c0d06ba0d845cb8029049a27d42a8805285ff2ca41758085181201f460682ff06ba0d845cb802928de09340318ee485ff0214053823d283e490459482eb181201f460688b505fe48545cb42ff8c7a3f7ca05855107c60d54a3740bd810a2ca417580a700fa303420291e505fe166405e91e6880b101488f91ea880b0214604807d181a0d741b08b971d4200a4017824d00c63b3217fcb2905d60214604807d181a46fc1268b97017b0d748ec408597a60bfc05e8c071a7e01f460682fb037e08f446684051bc20212466cd3f05f606fc11e91e485ff029c03e8c0d0b2a18ec45a88cd0a6e3e1c4d7962d032645ccb1b82fe817b01f4606891306ba02f2489c07d181a18ec5948741037e08f45e982eb011200a403191d9005e3b4a042cb29180e06fc13786f90f2602145f140bd80fa30341b0802916520bac31d8bef017a19642ca81bf047a2f4c03184d323c600bc76e40bd972e00a45f7811d1652029c03e8c0d05d6195c05e81bf047a42848f294ed015102f632b863b119a3852053c0bd00fa30340538b2905d6131c33285eb0f6a1e4c7be8c070b2a122472f86d8817b029c59484c7181202f41ac95c90f52306205ecc0900fa303405e8bc1014e131c5948755172e56c43ca87b72b0902f60538b2905d6131c03e8c0d07a20bec5088c090a5202f434a87b70f2a3ea48958b9706be244cab04a11898e2ca405395f5180e01f4606859507a20bec17584892565029e263807d181a2ca42dd85bf0b7a303c604863f1de61a04603838b014e0d647be83b10f3642c45e049f7872a211a489c4c700fa30345948d5d12260d624fac06320ae3bd24f8c63322bd01f603e8c0913df189c30e864b0f9e20745fd48bb8c961f343e9870d0d264d340dd956880fb01f432389e9180d01f64f389ef051a22ec51182711652)))) (q (q (ReplayFast.packedGroup 6 0x1592041c029010628ec1118f2506a9088e0418a3b00aa088c128c22b0f21088e041807b1475020e2aa808313f61d54504802902ba088c11983548447155404189fb06ba207c7018a3d0eaa2824014815d1fbe088c51c85310b2a28dc12885c5127609843dc40838aaa00a41118a3907ea28f405a834b146e0a644ea8fe914123d7c2aa8029044628e41fa8a3d016a0d2c51b829913aa3fa450483251d8a093449d86212772020c15d82e507be4fc42dd87b88107102402a8083106628b21fac02900aa0fd47ac89d487eb088c51c8555064a00a402a967d06aa0fd41c5839f14120ebc0e243f5864a1af41fa4555943a00a42a1c62100aa0b4e17886d8854718849c1815d0cd60b94115873723ae0aca111c2a313f60b4c11189d52b0a1ed438c947100510a8e15182d38b7e155405a8a3c8547088c4ea82eb0a860154ac287b50f263df41aa82a3146e1654b548a1d05f63924abf42a384462754ac287bf0e9a1ed43d485432b92551450482711d7e0c4450e8d2b29e9088e2a1881f044600a415182d306ba1d5485396a9141228f451b862d1d9216422aac5430b7616fc2de855f14790fd61d78a3685a727ec1118029054618842a18055075e28dc97995b0854700a42a18355237608cc3cd8721284a282475f918913f5088e50e8223016a0d542b38a3c8447088c50e82f10a8601542ca8a370b7a17ac3da93b50051088e50e82f10a86167c1fa8a370a5216f42f587b50f6e1e4c38c87a90f2a169cad8827113f618f401491bb2b420d541c59057044608aca12831d0ee22822111c55505461854169822287eb28742bf85bb0b0e28742bf85bb0a86207cb0282d90a5e3a2401483f521020d8a1fac22b0a8618ec178881f1ff628f49fd83f513f628241888f6f10dd15fe2a1863b05e2167c40f90d3147a16fc2d2858b235a159c1aa960505b23a247c3822b00520fdc01193fb07ea15fc4fd8a09062223a447b94472511159e2df85668b4b150c8698a3d0b7e14bc2c3c3550acf578411980288abf3bcc51b4543947601547b8453f80aa147e74987908a23105c2cc4119808a55ac08c93e10a9603fa197c6630f8a1c9c1978ee28a0f140c4b4450583aa05e40188937096907deb0d81f6838718a40e144fb820e407a262ce2f24890b5e30782d6897f1364347447182063e5222fc6271ed5117686b935e88b316b4acc444d80e64862221c6110d0d101693e845887ff198c34c433b866e0cea1f1c28f20390f2e087943a82db05b4138934c87930c4493a43af85b21654b2786c8809307a4024432398a20d54191862100aa44d43b28c4f0f6a165480c8c4a864731441918aa10c4201543b28745075e44d462743afa9ba30c44728c46864731444fd8323189e189432587cd0e3201ec115946115410c8e4fd8c510c420154550810f27ee1f143b287c7060a0c249f387ef0f5a308c191822b135e31343e082d918950e9e746819686ab353c1aa8d6508e2189432587cf217e20721aac3a718920d5467790bf08e20154a058d59099213e48a943a7a17e01549d9835519de2f5456b83251d82359485f8471120228d427096ad004e358c7138d5886ab35641aa81e915ad0d5685f805506631d947d6432f860e424c17fc26127b1083e63e8de3072a347a0dec531289a42a425f415fac12320206ac529102d02f605e80d5098e057c604936f05fe303c1078b970c6201f406a84c702be30240de87f30dea16ec091867085ff303c1078b970c62057c60480d5098e14dc0de87f30e660d641cf86730b76463c2d9420f981e198c05e815f18120bfc0de96a9180e187c3e3415f837a035426380bd00fa057c603861f041e3ffc7e08358841f02f403e80d5098e06f43948b97041e3fa41ac832f07163282197c15f180e22d403e80bd01aa131c4f48b97041e18e47f483590c6a06f4226824d0e5226741b08333005204745f7420f82be15740de87f300fa035426380bd181e17148cd8f0106b20e2c1448357075e0c5c17a900482bf15740de87f30da2035426380bd116a14c44f78c0d041e0d74a0590a70992303c1288bd30b8a3c041c583e9069e057c0ed811b00520c0e0318150841f27bc60680bd01aa131c2ae935d172e093449d836100522f4c03180d5098e14c403e84891dde42249e741bd837a30341078b970c560c0c4558358860706f460682ff181202f41078783180e2e5c31587a301aa131c03e912d0b76093496e8fa90f961824391832f0716071217fc0d5098e30341078783180e2e5c03e895d0f9a1cbc17f811f13d90bfe05e82ff26de303a17fc3590f06301c6c08b96841f303406a84c7017a01f47ff871b18123c744f341bd97c606f4603848917a60354263807d0a6202f434987670bd211742dd8409225a1a9c74493b906b20ffc604901917f62a6460781890c725a2c0e7946f1d6906f65f180d5098e2f4c0c8c6930ece1e5c478840f0a46117206ac8b5017a03544568c0d06ba380c60785bf0322301c2938be309f62f4a0c8c0d5017a0644b5488ad1819064606a86650b3e02f445a8c090b7a0644606835d1c06303c2ee862d1ca61d942c841919812035405e8e2d26f627aa06ac0d5181a464c5cb40d597c62fec22880d50812064206ac0d5180e2e5c74487c91811064605e8bfb17de125c22895a7074e1d8cb2d93ed0f4e548cab88a990312) (q (ReplayFast.packedGroup 6 0x4b0c98d448184be4e7ca05832718da016c9ca85410646108424084cb190512069678ed92456324c97543278cba016c2e286210c46198c7c28765064d0e1e1f382ab0701097e2e4805a83b33bf47748441087e48fa0aac435086e008412f405b8cba183c9ca939f2816171c1c3805b03b2055406f80e107dd07666ad8da31e121a2421a8477086e3b64915801f25be030c2d2813525c212ec8684155a8b2156202dc05b28164e7c9ca81550902171c1c385a70cba183c3098c4b004e07641c5839f091e32b20ecc6750fde1c64a6b855880b7502c9cf939502aa12042e383870b4e1974311860f0c26076463383070d0e425c6d7922b27723c2402d84e528b21b1438484d12576508c8268b648d0f0e2c1cf8cbd091f0e041f383e901ca0bf42ac41d9a73e4e540aa85c70b4e07642658d45071616ec96f848f2579169e6d98de31ada132c96f904708ee3c2401b938883b3132c0ec4387890205549ca939f28160e1c14b823d0b4e323c7aa83070d0d169e3318cd71eb232121c3c48102aa4e549cf940b070e323c64282330cc621821c3c4810d1e08cc0aa92210e3a1e5c75785c70cba184c3089395273e1a545c28df9096a2c548ae85a71ba20e1c9578cde8d2b1a3c331967d090116de84885b68d1f12041838155272a4e7c6f7866327ed1a2e18383208d0f38949fb45c7a72a05549cf850b22ba12cc82445ad85d63fb2240c481272a4e7c60d80bd17ae12242658e591d9d12069ca8bf282ab1a1c9ca939f02161974308915d0a1612d4311860f02aa306c05e8bff17ca537c26393df0b7616c424084751cb90556085865d0c2212d42048687272a4e7c8ae868b0b8e183c31081550b5a043c52e8a7914ce291c3338f1729be285453a883920c25afc4ed45ad960e2bf44e484970b5905563108687272a4e7c0aa84811629055609b86210216197430884b508121a1c9ca939f22ba0f44088868f1bc636446e8866702a91a3e31084818cc61a1c9ca939f0cba457431187e9071612041f3468b8d0e19740858611272a4e7c1e88db317e6198c31084b515e6368c6bb915d081204440878155a80220e441981df02a91a1e2e385c9a72a502c1a345c78b9218842e38663021619743089395281612d4204868718ce2ab462c8c7d18e63e2488c46878b92171c339c6211bfd17262e3865d0c464e549cf940b1736171409193de8b8f4e7c32e810b28162e843108c6d0c222acc25a8c8318be4b0c20485c710660694a0045c789fa13d463c446588ca02d2128c25109ae13340134251987a02f4128800488cb135c23245a386b63eda289c64128f60efca3992a503a234843404465a7b60d5220dc4f516050f6e33482c086170bc451241438836050c1ed813d0615106e3618e7d04ce099480d43db82863d721d0c57106de4bd21bbc2eb05e22d3213dc959295e25ca0dcc2eb2b19068617888cb03da1efc3de874d0f160f6c3474157829251da0a0c141230a42f409c903e81db3af41039264809f013c07640f5a2d645d4130918681db26d44e981e913ad013e543917d1501012618395cd072a38dc13086fe805731540248c7b188e08cc01540499402311c02486590c1e18ec63191d50aa6134ca10932a809316542448048809b3ce49e3841a8093311c500806318c64754269932105623ce2015c40f2005000e27e862f0cda198c024960105c617142e385c90b46454c3f487dd0fc61a2ca0084cf09960e84a3386e70ed2079c177804d09120dac015808f0342455402790f70d6e513ca6d800301ea09ec1bb402b88ca3f3401584e51e7501361b5848f0a2a0134289847f090603b40d08465081200ac985919709ca3c9a076c0ed0372013c8a58157229106e6876815721c503b625e944f01da4522026c1d103aa06e483e804d2386513c0d5800301ea023c37641b9833e06840dc8fe7252a3d9a2d1c66d0a1613f42448e5c85c713f431793de8093168c02482e28b47198c2d18bcd0ba759f41aa45a389fa198c26585190f0a1dd42bf969d1af90b8e33985d305c6339c26582591a8a168c67f42e38ba60dac33696a905c519ce6a484fd1a76132c28c87850eea5a746c145d38d0e174c339468795ce189456745d389fa0624b4e89a90eea17143c286871a6d0b8e34a84fd0a16499c34c8aa3073e458c3f7872f0eea15fc4b793550ba609c422482bf15d21d942df8e6505c6395234cc69524ce062478b969d13524fb42dd85c50b7e235462c8c5b0ba618ec568469589fa314c65991630fea1e2c69a868789961462339cd7f1a6a189626586b28a1f14c42d9910d22da143a2e9cae51afa363462b8f17196d16b62678e0e8b4f374424b8db28b4b558c6ef40d3860e034c7484587941a00a43108359020a286c33184fd0106132c8a9457f8c3e1d920c8c65906d21982082c359141a04140c88a170abe18e4041856789965b020c8c5670afe0644509457f8106157c1a58fc9142a508450684890e71159e2af84890ace195c727857e8acf06445098df70acd15fe2af81911426020c2448595142a18e426496c1141a48ac2108e568acf157c0c88a130912020c2ca8a15137618e432e9365140e0d744fc91e7049a41bca108b548323282c041861f03224c9c3e34565a7ce4ae22afca0d14320d643798a0e8aab14948c482331d310fd611989c6844716f4294866525e6) (ReplayFast.packedGroup 6 0x84c14a8653018209dc24481191e9a095c05891f70262302c15a802913b204942a340c1a816016c026821306c20ca412e8a27028e12ac05880c123ee1b2c0cc8c0b02623fc42c386db025a399c1338128852b016c1b0940b0cb252d431d82df052a0972109c2130c7615e432c42078d1617241b8805b06c2019c026940b0d0e177c103829d08623fc4901468b80b60d84a058fd08d0f04cc9df952d040d177e02d85c91876194c36f8361009a502c2ef80bd04661894103829d284209dc5324625ab26549423892610bcf152c30d45df8996133c04145c980b60d8447045178a2e480a25dc1bf13b2078c2ef437180ce013402d83612816265c31c912325ea539478f83df2c360dc410388e100b60d844cb806722460f7c026940b0c723c7c97a961b29ca0dc41039495039e017415d8207292a4f1c25a86150ab202d447185df0976134c74d909d098247e225dc029137e17244dc4371814a15c446c406780b60d84a0593af0a1651a432c806709763b14b0d8579191a095c86984a7001a3a7c9e78bb280cf4ebc32c805b06c24f149c594690a16502c41d822b21c20dc41ef95db2b5a4fc423b81d101ee4f0c17e83850bce1f945918c0b0052161c7768067081257f22f3c65904ee154411b82391d524234ab590ae86e3016c1b090e124a208ac9c5940b107625fc1f58fc30716350c4a38f310906302c01485870612509438b946706e209c415b823d0aa22ecc04144bb80b60d849e2938b0a164ebca05883b0bce25fc398806f0975179e02d8361278a4e2ca0583df08ee1894010800f2ad6179c8464625a75e016c9e2850b07be4fc49e195db01ee56b4a3483610c4a229c8d5929509663bb413b82790fc11896285805b07be576c07b95ad06c24f149c585e7096a18542ac806f1dd9179e02d93c50a160f7caed81d105ca0d84a05883b11c204c40a18f830052270c31086670db1172649989c68427097406282128b8f013402d8361005202f426783e500ba048c7a045a7a0da43f409c91b68adb013402d8361005202f4267940b07ca47dc02e950d2742048c4768e9a8a8f22047a98083021e2a0a092c22d024a3d4c041413d8bbe276409e88c0897701341f58207014a251a08dc04d00b60d84a0586df07ca02fc7f8915d1802302c21080630236351c79444018c721002190c04d00b60d84a0583e523ee4efc12b93bd040d054e0a984d32515054e04184cf188d04f60a68b7681a71364653404d80b60d84a058027009a054c06980630975034e026815304660c84069863b0cb2009c2ca805b06c2502c2a3823d027a208c811856d060e24cc2688b5e8adb171c4fe454782a60c8402680d30c7619642ca805b06c2502c6fd813d804e498409e84bb947e24cc4fe4153809a034c31d8659004e165402d83612816293c5788c65021e240438f86d302a63682190c4b300b6034c31d86590b2a0d843f293c72ad6042c02680272816151c25d806313fa293c1838321087a11048fc93772401151e02d836101a618ec32c93c7281654940268595046604f452744bb9dba3b5421d8ed726ee3b6a09ec027091212ea026c13d01a618ec32c802700b60d8401480630052009c24480bd09b2013209ec05b152a0d84085813d2816016c1b080d30c7619642ca810b0052498401380631726151c3458c0b07c2179ca9a86868a8f016c1b080d30c761964a0585730ada087c2a3959308e2186a2a3c10b00b60d84014940b1726302c1f08e8527e22fe41cf8ba907020e1494090ea8287302c1f28142876700a41198a4484ff2e345d8425f84b6097426281d9801a0eca0a3c1950442289c1c0412d939e26e2069c05b06c2502c01385a7025a00a44fe8635049a1724069814703b248cca10825e83b3502c02d812d06c227f42d38635005209342e480d3028e009c13f81d9278e208c816414787160d844fe8ec5032a088452b8381028d09fe02d8361025a00a4a0589fd0b923a4438e87a30f2e169c12684090a8e293c3128ec526ba295c13f8a528c4b016c1b088e1004e18942598e7f087e40a2312d02f0c4a497a2e4c5a72816016c1b0812d13fa09344e0810b027a1724347c4352842237a2e4c4892816016c1b089fd004e2d5476281950442289c52b83811026051e1cf8586827b2384a4a806f104612d405780df26ae06ca096c0270b4e016c1b0940b00c604b42e3824d0b9201bc40488230162037c12e9257028e04f484145c98216016c1b0940b0d16096c12e801d29b21722345cef1028e04f475c81331d2d1a1e05e810f15dd171e5c9810f154904b601380630b4e016c1b0940b0b8e04b4ab58435114e096c343824d17262a9463184d903c6054c76386cd07ca1c648a086de8d0f009c0ec8ef50c4b194c08c412d80c63a2c74784d90ca6318c1268e7f04ba04b42e4d1f71815171e013802f00de4f1ca378809104602c406f825d028240b4126826118c6136481245a7804e016c1b0940b15e62fcc5288c671202043c38f86d31b46054e0f181528287050c36f45a58a6e15c49c685b08977018c25d80bd1b4235d42078f391d4a04f43458c628977136479c434391b650841a1448f8cc6425223bd5210e610c9e15d803917cd097e23b906e80b70c9c02d939f2816097c5c98ba1171e189405e4481a62e110479d43278c42016c9cf940b04be0c9c2408c8b0466))) (q (ReplayFast.packedGroup 6 0x6ac372871103d607f40d6888700e601dc17582a4822b07f40f5889d022a23240d6888700e6094a08ac1f5040e07ac0d681fd00ea01cc49282130356042c0d481db06be138408a817b030224c428594c323b651747bf421383d607f40fa835f04260454498421383d607f4331889d0dce201a0fec207035a084c44781fd0dce1d2c4724213840e01d4039821303521b9c3a594b88427084c116820703d202f2109c213040e0ba4039807705421c4c37381fd0179084e31082ed00e601dca9386050491081e43181eb10aa06b412e883e835b01e410981ad10c621a4422885f0c4213d49aa84970eee1df49f3873720ea213c289884b10b64b6c9c0822b16d221c20d6c21303ea07ac039821f040e25dc49081fd03d21b8c37086e727ce519c3a5907511fe144c46b81ad1d220f5c415810b0716138489195ad2bb64f149d28504840f07ac03c8263124a2474103935484c7084c33381eb03ea087c310807500f2098c4ad849726fa13ba131c07500f207f40f486e10dce4fb43a5849909d9087e03a807900e622bc44e80bd115207a424b830e8427084c4cd821300ea25dc03c821f09e2256a10fc213017a1884804937c842707d40f5807500f201dc14e885510fa218c34e84f9043e1df4425874d0e6e098c188829510e20a241ab83d30716084ca038800852b0a54431429d83d601d403c8073053a262c49881e9061e125c4b8429da01201d403c829d03fa1b8437493ed0d3a22bc310866a853b07ac03a807912421a74103c7790ece081a14ac0791081099e30f866a84c707ac03a8077109e0dd442a425d80e601dc27b825d27da1c2a0fac87703d624ac4c281f503fa26620fac07500f21b849f681f484bb199c03a8079049217dc277424980e601dc79f421f872a01d403c869d291e5942109c35f24d5081e177891883eb13bc24b896a83d7084c0f5898500f207d49aa896a83eb084c0f5807900e61de43b3846112a107ae01584c900ea087410f824903ea2094041849709ea51e43bb877d0ede1cdca06907503d620543aa880f095a20847448933106907d6124807900ea07d427684f326aa1a740398971109a081c42f41f580ea1df43748737079641d442f807903ea212c3aa884e849300ac2648079299e22a210fc955043a20ac4578075043e23fc83a87350dce0f2c431421f915e0874415875511ae0534431421d89c200aa109c99912ee256c24b802b099201c403a807909de02f43be873720ea0d643aa821311ba18e44d694e506c213cc9c288308427266c3aa88dd12b600ac26480750a064e142708830840f06b446840b78ae658aa040c5e92bce146203fc07f010202dc05c8fee827722f409d41c9849202f20cccaeb1a0207a46c3413ba3a6020a00cc8fd027500260048018830b2ad41594153a9a60aea0a3c3951031006600c908f048241520a1c5b70b6504f6a4a8447288104b618e80bc824b02f4014912b03c62a3a08dcd5501062f6c6578d5f0b122b6a060d053246902fe18e8aa880cf149447a405d87ce07241f7405b83962c4a026d5f3214a36e2019c2330b4100ae02d8361005651bc015805b0066011c02686530aa2090410d821d094e186a026c02b0066011c94d803300561964259940b0c7638bc03386590c76013483c860f132e016c1b0940b09120d0c0418c0100ba02a47e880c3118e4e3ca3a883712c235046ad405d80b6302c1f28eaa806700ac02d83610066196491d860f0aa61f92019c02b00b60d8432980c10a9a00cc07f87028067016c32980c100561534a058361017e453c019827700ce12d4ac98c0b23ee4efc02e845528ea17944b08c011e890306a05805b06c2013401580bf229e019c3f284b524c2186460593bf00ba1094a9580c108aa57c40c28c01274e2f340878ace817f016c1b0914f0056019c04180330fca48ec05f92f50ffe473a060d3bf2a56413a05fc05b06c2020c0338ff109121204916403384ee0492015c05b06c2019c026940b06e203040158ff1023655ac9e38033017e09dc0418125886a473a05fc02904663fc405f849714b5046e7f884b5092a1854ac98559017e427c9038033097a0ac48fd40bf805218844ec83b30466280c53289c714b629cc78b858727022da453740339dbe481c8fa8441010500ae060837100b60d84033804d281600ac25a86152b26156408d80bf0286302c10f821307ca4efc06c813d2a5600ca05fc11b009a016c1b0940b292a208c1588033046604f461682bb274e0f9408785a7099e2c12019c881021e0464901402b80b60d849e3806700b60d841b8804d2816549408d956b018204940198233025a051c01593b9086a12242ee8bb31802258488183228057049402d804d28165494033836106e2046c019812d0466042c80a8c2d017e133c106802a828f09dc616835509a602fa096c05b06c2229ca058962824b016c1b088a72ad6502ca92832082370134a0580bd0246133c87e811d151a078c8db856d0b8d04660b584fd0835030608c940b00b6030409285c906e20d8403394210966046c93086c10ca6189208dc04d00b60d84a05814302363fc404181530996299c210824d24950466a05805b018204942e4837106c2019c31d86590912189408c81431fe2480c79d826324b10496750948504ee3d32060c5c906e2016c1b08067009a502c3458207043e) (q (ReplayFast.packedGroup 6 0xb404b81f1124e4a1c14b83d1057a0be2032c3f3026e10ec0328429219e056c8c841fda726003c9bb92e283e74b8c248847925c5009609b875728a607cc9748163004a433a0ecc1532d8d03c624492e2818b0ee417b8009128e503c2d985b50c1e489a03bc6410c7e289c06240138c7e18e40d3824d018a01f4309838306ae0e0407886791a5a087c03b95c307ca0ab454e801322ee3e8c0d2903481e3184c1c082810c820e0c3e883570c7201f41b380c50c7e1a142f0847b164a03c41f5816f02e6166c46d925f215a29dc92640f18c7218fc8f8821280ef076406286410c7218fc0fe81a7049a184c3429469043e0bdc12480f1070601dc109c23f0b2e496a078c1d90c7e18e40d3824d043e190403e8367026e03141f282f7049208c415682e50d0a13cc183959912a6084c07886f90f3e09b4ad8825484271a1431c860f042616c443d85591bb50956b298b171be2466425985e284631a1427983070c7e18e40d3860f0c260e042d9959912a603c43cf95b11be2156409882b881e3093438c87750f524b6c748823104aa16f4aa2923d22ee44bc1b680f084ab374c58b8ce12cbe36d2124c2e5045639aa10fc6410c7201f41b3868528d2031431f81a70c1e0fac0fd81f9073a264c59292fb0b36498c92685bd1f310316320863f0c223a8464686b907d603149d2868483b318fc31c81a70c8218441b28f19098a32340ec825a842718fc31c81a70c82084c10f8ab105322a2a10fc6410c7218fc0d3821304aa092410f81892d3a1ddc3be93e70e6e50941a2822b112209c447593b884ab31ac14c8b66843f190431c863f034e084c10f824998ee0a645b9421f8c72084c31f81a70c82184c33386210fc61deca3c818307062d0414c8c2e842718e4310863f0c82071493d8213043e33246178cbf0fc6083488c877b1a39087e31c862102ba08ac11f82331b5637249be969c842749ec0d38b0115ea2ac455f8497085a2c3c6b5815c825b02f4b09812c835b069c6448b9f1cd230ba03ec63f0c820b8449d83e705ca18e4311807d09e61a142dd8e01034e36b40af84f5042501f631f86410c720b8449d821f07d2076c1f381ad049201f41268b9f167a08b412a823d23da4e9433c8b250dd5095631c821f0c820fa41f3863f05c206b459e81db049224ec6d6849701ca3174558809b011e3eec43f93a50cf211fc0c181890d4e4fac617421f87d2076c1f3863f0c820b840d6863904921f0c1f481db07ce18fc32082e1035a18e4124807d1276093463780bd1672199c10f407d8c72190431f81a704ba095403e877317fd097663e877318e5095631f8639034e188c12a88b116f109563b984cd21822dba124c2e104aa09240d38b6517e6319c1168810849324ec1098667049a2cd45c9821f845a1e42109cf1918d506b6072863f05ea084c3c18249035a087c6d441ad83b618fc311825d1b4606b4249868509b6539c128425d9276190431186130c9601ec3e6822b070e1c6412e824d17250976a128f19184909566cc8f1918c10926320821303b618fc12487c318de3c646de424984261e0c0ed863f0ee6092410f8dd88493076c1098773017a188c309807b04560e1c1558359284a3f5438b825127da43bc15f42138c7218fc0d3859b04922c941094249a74a4bb210fc6390c7e165c10f92ed164a4e9211fc6390c7e421a10fc6390c7e165c109d2ed0cf2107a0fed521002d06b60ed84f313264e9424386a704a2124a0c7c63d0cbd01e6a728d2d129901de23c948080eb01dc53d8a6b00ea00a203bc077045600a403c8587061208fc01480790b0e19a44d3407780ee29c401480790b0e19a43108115149105ee9f395e2822b4ee420487fd28ae40aa03cc07714e201e45148029051e28140bd8fe913ba0a3408a417b94fa01dc538802900f228a41478a05060e188429d93e728e20c742a489dc80ef01e451480290a8201dc53e818f140a05ec2af83b10a363fdc9e486e30e1e15047fb89dd00f228a41d889cd0052292442192d91fda09c41728385096e25fa0bdc18f140a273403b8a7d02f6173c02b863f0d020e2c279802914d619a43109401241a099c0cf8737107905ee014818f140a0c1c0bd418f80ee29f403c8a2900523c7414781a71cd2161a0bdc953034d045614c81a680ef198c03b407980521884530866705a501deb3e802880eb063c52a407397d22a740478b2e80e3045403887cd0c961eec08a80710f9a193c26b864b0c52256a038c1ad043e1cbc83a81150eea1c640bd807100ea01e4039888300ee0c7496d8305118a1a8447d81fd0a6201ec8448237122a186c320891109e223fa03bc72f043e0454115807b046607f2039c72f0e1a045403980771f1a084c74981fc843f1dd438c870d043e0924115831d0c16084c03a807909de222a124c0050229087e08a90c702f61c6408a81f50eea0c74304860b0c024dd403a807909de25ea109c07300ee0a9a0d4c40908c505ee0bd81150426193c0d487cc8427094408a417b822a084c3d587cf02f5084e33281150c3a01e403b85ab0bfa5272103c52f0c8203142ed82552be247fa0fec8b720ea240a0fac73b045652fc93a41eb8512143a0d6c74f00f201cc23088a283531d3c03c807308c2253a0c0d17b0fcd05ee128864e822b07ac10381fd022a206c0bd810f113905ee103807500e6) (ReplayFast.packedGroup 6 0x26b41d88657065600bc36b897e868b0874528941915e50cf6a38875b29710ca611582d8864f14bc3ce858a864308b40ae43139e662264135430f972609345f942f984a24cea166c4150a65081e18882cd040e0cf4a394229846e08a2169c2a505a50bbe128952e85d302f4a99851885a702f4a4182a90faa1e2c28c80bd2a660aa43e9869305a60b868598f0285a7190c05e948305521f543c587d30d261f3c30e8081077e467416942dfa8de23842ac42d391962e8a166c5cf0a5e0c441df84430fcd0af615487cd0c3a1d9489a866700c10ad628191708553192c3148627056a0aa45f982bd17e10aa632582b50bf60aa428f92ee85530af415a864b0c520aa432782511e3a2c6a15ec64f04a20aa42e786a72866234c264864b0c52188c03d8219004e40cc9c690810146473a15ac0050c9617f411585450f1a17ec8bf42a9a922091432742a5854a01ea153c23900f50a96115829d8f2217ec3029464830f0a940c3829c854b185c2ac82a1895a00aa14ec6170af5061e82a86170ab2061c1899080830f0b640c3940320aa184c30c8c8d053a0a8411283791d0e53941b382a507d607ec02d42a585b2185c2ac81870542089474383670c26539430c9403191a0a742ec905513660bdc4a584b3095a1412150c6170ab20acc15c82f702610a7682a86170c261a042c9867f06f20ee424187f8830f184c0c3407180e2142214bc071286d0a56038892685234b1c2a891ea82ef257c0bb807485030bac1788b5080d302f4034835884db1884815426bacfa08ccaa9426396ce098c6d582ed1b9d098e5b382a915e905b6abf87c7022a16ec388822b02d909763e285650229096e7ee81a684ab45cc1c042498c420922127c22d0b59092e42c81a684930bac36c42478cda022211ac2351d324b6a0f0c24703c607846884247944207a452c423f89ca0c9a10fc24d05e2485a0adc35d076a056a044c061047e37b40f680610c72087c0448d031a22132c11f823309c2265c2a08cfb0912103c98a89072401087e030823f043e07b441682471442429c4ff89331481091e10f82f103da187c2f887b50f26290436c860311e108fe10f8029017a01845f6863901122efc17881ed09960e9454b421f843e09245f6824700c202f401584c90c3e18e411f86af2b525b0211fc02b026e15040f686571f2608f4031823e8493087c5df81ed017a136409582ed164e2fb4123c061017a07b430f863917c2159c3b095432b52047c5ff421f83da018403189d1046604dc2a08639043e3c7c12383631a0630d4124811d28de3a72123c061026e18e478f81ed00c6091c124946f0fca1224aab4249a3d6208c76942478056195c11f946f09123cf211fd20510463b82118c02b06c5087e0f6806100c604dc2a082310a26087a118c6391fbe0d7442683b51e0616642b98350843f27447ab967c842b3f7c78e859884273cac4bf42119b8239c468c41f3845625f20f6c06103e607b20fed2db184d07ce5e8853f016907c6309886d0b0a18fc1d885e10d0a34b41ce41ed81de01820b8c7850f6a14740ed85ed05ca25fa077c0ef1aa9058e030816302e207b40f8822d102231bcaf6820883e30b2c59b41ed909a0ed47e58f4b274a53b41f5417196e605c478185bb06fa3324b17871d036f1a4cac2417196e631dc1298d83011e2c020b1c06102c62dcc6e482eb241e09c4b2c86f92c6205c463b8dad2b82288c6e94171a41e09c43a88cc9061236dc4a98dd31e3a069a0b1c1631f261a820b1cb6d045a0a4440885bb1e0631c20adc6390d06268c473835081df009c49c80ef19d65a2c5188d4d02b6429c622415b97a2053456940ef8a862f4204bc10f2419019617582f1168d01866ab80971bae01846e58f251809018604b8dd700ca193c3e6871900c2058c11592db1809018604b8dd702b625f4602815b1ba231e404b8dd700ca193c3e68719045650946658061051e1d4410a8dd480c3025c6eb80650c9e1f4c37e822b00c2298c03180ef04dd018604b8dd700ca193c3e68719180a08aca128ccb02b6374463c85a31a360bc403880971bae019432787d30dfa09a4125826f00c21f3438c94250c4e1f2c3b587a31312474490e86910c12182c0da83ab0e7a367c35a89f108e650320adcc7902b6301453180630c86025c6eb80650c9e1f4c37e87cd0e32058c115826f284a09ac665824705e2346c1d68ce282c7025c03d8dd682b731e4321855d012e375c0b1815b00f5058e68d8c0505e2025c6eb80650c9e1f5c3a687d30dfa1f3438c8fa5291206d47498269284a084416683ab2a52093a0adc22b012e375c032864f0f9a1c641ad8c05284a3f14665409782e2056c0b180972d520eba0b8c0970e82058a0adcd1b012e058c2ca815b14c626346e184bf03da1e3c3a694b916ea58141b190811d11058e6e5815b14c63014581810f0895056e270802b1a360bc40328dc3074a2c0a04bcdd1012e372c6e18d9f0ec23612095d55509161d2a064c12b08a9025e04b8dd11b3e10845198dd52456122406440ef85e2346a064c0652642195c96640979b3e3744210907909124c92032cdc30996367a016c1e92b15009601280e325c5009603884e51f7a01bc9c99459006204dc01b91ef2596412c0f992ed03fa4b4c23780250d521bbc03292e902c605c486781b72322032407784c1019a))))) (q (q (q (ReplayFast.packedGroup 6 0x4f140a4968b03fd00060638ebb0001015e049863f280614dc02b8f1d0b9e1a041d880a10166025c05f8bf524d102feb4b96cf1919025e04980a103f6014404b80748143015ca01875c812f024c31f85cf0d020f841d888d300ae500c05084f31e3a076c0288097017a2ed43348e4d2801025e09b81db0266025c86480bf2379025e65f809715e902fe31084cf017e0f6c61740bf899e1884160811d1c2102b60eb80bc8157199cabe4093812602b405580bf018a0ec41da8a2700a2069c78c81ac818b01441f380c5039e00244d940c5847a3d1a05fc0ad0126165a055c0ad0126165c1f080ad012602ac781868506ce05bc0b993a9068602d2055c3e101560d6c0fc81fb08ee503a055c5d52a56175c2ea80ad06ce21340e5819d0c820f9404980bf047a3f945918e8d2a1a054c01180471c7e02aa05fc5d70baa02b41b3884d0396067404983e500a20aec4489204815b024c0158639029202b43aa83b12a421abc76286811366503c32b8fe901be08f461d40ad8126085405685d7029218e40158093002e1ae44d9940f128a037c05f86571876175c0a485d5033a08f45918e8d02a63c4418d8401015502fe049839a815b024c9f883e10735024e0498639015a3c0c35393f12a8e0ec406440ada11e024c31c89b3029200ac29885d50bae539c0ce80ad017e26b41d88657135e3e1ca648254817f024c0a4908f0c7226cca7385d70baa067405685d50a6218e4015815b0942032416e40ad8a620b7c31c802b0912423c15d90a7056e085c2d784ad1f92195c8e3845b207a310478c8d36812712242988051034e166c4d78553042e4daca1085610baa539c0498fe900a212b41a1811a812714c47c38d69135d014602880cb042601ec11b8093051a0b84323870926d651bc03b848907de0facb1c817506ea4cea049c2e104a2024c11593511022520a049c0cb26de51aa03bc4e50e120ada028c07700a2084c17b809305fa031417282511341024e03d80ca80a3032c03d80cb015a14c4170821301263aec028828d01b2032415f82af091203aa056c213019608dc1158ebb00ee0ee41db805101d245ec05682510a5e193c30d87cd060a1c6405f40e98426032c03b828d046e58e4059905e81b31754229868d25f5024e14680770426032c11b80932c720362049c0e90456014414682e126de435c32487cd0fa61f5438c86930f16024c09640e980ee0f840658213046e3aec028828d05c21324128853122f6186c1a4831b01fe05f4a87407780a201dc73683ea80ef01dc065807b0992193c3e6871905c2014434182e50d0216ec279828d04564cb4096407780a21a0c08282e10c8e39b428683e903aa0d9c0bc84b300a20b8408282e50d0216ec1468bf5226e2ecc4248e0080a3032c323860f0c7e089406582130c7e01ec2a8820905ee0bf4a1084ad00ee0144074933a80ef23ac12840518196084c03d82090e120bd4a5082f705fa01dc17083d124f23f4c995925f06da4d141638051026e11bc0bf8685039e4c349948b83237206d4226417f87be05fa104c21301960aac15b807b10a2183c155867b0b66094455480cb0c1e0aac33d85b304a201ec11582088557191c06582e1051a01ec2c2943d06ea032c109828d0c1e18fc03d8585287a0b242d8827104560a9c2a9840708ea115420280b3071612b49c98343004e01a4266933a851b0b8406582130c8e0ec47f48251051a184c31f81f100fa21b423d836700f60aac4bf81730b364cea146c0cb07625394736894d278a0fac0e8838505fa01ea112c59b0aa5084e10980cb00f63acca0f90af198e0bba109c0cb00f6084c1d8868129ca5484323845927a64fac9eb8319051a090c2cd8fc88427089406582130c7e51aca0f8eb3215d0b2633d86410196191c03e83eb29ce0d9a112c0cb042618fc30983b127a651ac0c98bcf032d084e128862327ea190431f86670cca550c5b894f7053237320e7c3e500f9041634184870d01032e08280cb157a0ec428d81cf0c264f4c436800523e2084c1d341cf87821352082c78308ca3314a9740f3a18e2042065c0cb01e60ec43c18cc5070e02d2079c0b50c7e032c3c186810b9e56e41c340cb8c7e219c05a864707a20ed44268f031e3a13cc1ce82c9039e04140658feb069e08941ad845701e5041631f88670592073c05a839d05521f543c5884d09e63c741da940307a259c4894810506b64b4c012913f1e2a0d6421f85188593074c18a4105816a115c279863f0c8e073c2c780f389c60c9498690ff22b658a493c80f306b2041416489f329990e764268fcb27810e1ea9784d71cdd0dd68f3859b0c7e40ca1b8cab715be3db4549436d8c8e3cda0b5c6cb03e62a249874119823205ac4138af686c3009c27e8d7281ab01846f38de301aa36221a8d05f1236003404c815286470c8c5c7434580f608ac85a88ba8657078c0c48ea683e72bcc0f98d0926ca368a17fc395060e1d34390869707aa0bfc96d41f3868a2fcc0f9832b1b6600ac2648da3043a294487d8af3133e14621a2cbf303e60c1c1848c670eaa32f20f9c1a706a236a41a28c6708ba2fcc7cd81f325b50d160d382e11b660aa43e986930f9a2fcc7918ec906890b8615487d30d260b821a8c783034d0d1665e828f1b5d0cae10e8a511b46009c31c802b17e62594031815b18ce3b1478f8345197a) (ReplayFast.packedGroup 6 0x16fc3c48cf2814f01e41d78048810b02140488bdd1ac2052456e4085810a0124318839500f218ec02a82f129124c4c6cb87450b761c642bf835505b216541158327163902160488055064659f45c7404980f2009c024821d010901260338bd70122019c6b680271896356c67884fd0091024603c80b50c72214c0484085810a020a048c06717ae02442a18cf0812301e4048968b010502460488085004d024603c83af016902160338bd71896356c0a68ad880cf06b40ce85cb02de02142ae8067012217740e54067833a019c02a80a706a9024604281ad0c5a02440ce80790a825b0c3cf85912b62061a0cec1ad02de19cc26340918aba067404896890359067604881ad02de06ec183819d0e4a1e7cb0795b119e5067604881bb0c4206b40b786bd2d860712048c16f033a073c6798621010a05bc2ae89610121073e0d6819d0c425b0c3f780550fba1e9c84587b50f3e02140b7855d12c23d442f5960304c2057464b419d835a067403341cb8912398a053c61f014d07161ca8cf2837705bc0428c4d1f3a0c8a0dac55d068d06b60428bdd010a05bc6b881ad18a2015436e87a32b6106b6042816f1ae214a4033855d00f201545ee862112c25b0c233866b0f6a09c439085eb05ca0bc467b8755056608ac839416f835a0d540b7808517ba015436e8797255506b60b780850aba019c0f58cb100aa2f7407f8d3c82df05bc0da81ad03732e945488003004d06b60d685c5010a18b4033855d03d6071485f838b1f0906b60d681b58c4205bc7138026835b019c2ae819d2d11061e1ae832282df3534283802680cf157403c805502de0f440c382ed00ce18b42e282fb091e06b4ac28e391c923b643d986571c7a4d9c72384b90ce1019e0da806702de061c176808500aa373c5ee41b582de061c17683d1010a157402a85dd12c206b67d382fb1c95061e0b783d10372072c590406780aa0d540338b211b620d520b7c16f164202145ee80bd004e17140c3957a82df05bc02a85d300f200ac01384c9010a15740d68b5d0d662d620d6c62100aa0bac7d38dcf12c105be5dc8b43010a33dc310848e810b015405a81ad036a2ee4310808503722d0c6e781bb1f4d02160d6816f036a01e42ae808519ce06b40da8c97177202d402a80ff04da06ee2de8cf2836b01e40b782f100aa354403c8621059e020c0d080bc82df02d40d680270c6601540b78bb91862339c310824d04ba088c679416f8a8601e42ae81b505e206ec12684891d8a38c40b741cb80aa06da0ddc055171e06de31086d8836b06b402a81b7036a06dc0d680790aba015476281b905f61bc4126893b1c56195c90d8e41164203ac1c581bb2146009c8e084bd043d06ee89181d52bb506de0d6807900aa2e3c6188b330c4239020dacbb91eb22d0a0b7c0b505e210e41628ba5098e05bc39d86fb2cfd06b603c80b50c7200ac2ae968b0106056c78f81ad0cae415c01584af000204fa0d6c55d00f25a2c015815b1d8a020c26480551e322e3c5508c470c42493a0cecbb90b8a1f6c178838b20863ac41889581098d061e0db87f282fb582c5ec87f680f7023c129407982fa01ec03c861d00aa061c78d8c4d29360aa20c3c61d00aa5b0c45087cd0c560aa4062832282fb1e0c03c407b80f2015403d83551d820aa42bf87cc80f701e40be818705521f4c34987cd0e1a01ec115818bab0a06ecaa84187830e05f403c82a90f9e187440e8b56830f05f40c3807905521f3438c87cf0c3a0b4ca35822b284a0f2440e8ca8830f01e40be8531211e2c840bf8bdd05a605f403c82a90f964d9c5eb80272af602f20bfc2a70c8201ec16982370b362454b278f6882fb01e40be8c4700aa444c013417d9e3601e20b7c0550f8901e603c8bda82a71884197407980f22b6a07fc62101fd01e66af807919ea05263108055025b1d9408dc74511c903a613885bd221101e60748caf00f22d6c56d8bdb1a7658bca98824e81d301e45ad8bdb00aa1b7438880e91eb2313a074c07916b62f6c3a882711e0d01e66af8bdb0c42015403c8d6f01d235cc05a8fe9195e34ec07fcf5f022903a633680791ade2b6c5ed8621004e0d843178003195e389c125924280f32f6c56d862100aa01e465787dd27da28bc013407997b6188402a866b0e4203fc6b983b100f2313c18892d71e06190442680e921aa160c2e64079876202d45ed92db002608ac0c3807881ff2f6c31096c30fde532c01340eb8c6a5224a0293f281d34db413c40df963e239453f40d98f9a1c643e7861d103a07f2065c0bd0cfa0d62064c005045618743b2829d2b5103160288aae817f005c4bf405b8c1e184c02d407d802e541a02dc3570cf6107200bc3b12a42005c4de81fb1e56000402b805100b6184c31f886d034e16140638b2508f601f40b9816f017e236c6b7898f0f92313a05fc63f0b35016e1d8952129ca1a041e0805a802f4efc02b801681270c440c54017876207c473640018c7200040a4894c800300ac880968b017e024c9d480010c72015c1e18ec5002e26cc05040bf800218e402b83e10d45024e97a800100ae3dec24295470166448c1f082a10056440442693071d460d443a9903d08b60a1a000c1490c72500c04992f5109a448c2ec8ea307c200047fd874101be039c2b98571016a40f44148f1112ad0286a089282812f3f7c2b98f028127)) (q (ReplayFast.packedGroup 6 0x1c61c5806515f20244561851300c201c454282ed07aa1d0c9b3867515d901c61de83bb07162a5c310809110ca018418886ab20e24d5c005801f0fd6029c57e40658a260184331809101020c4405a80b70c42019468c8923168e01c41c583bb077a034c68b86ab24ea41c49ab8d130016007c2bf87eb0fde451468a40d38c4202442df8f850c5e340a038c31101223ac41c080ef1a2e09c468985bf0a4e119a032c0810a2602d40308311012201946e08b6b0c7a034c6dd807107063ac41c091db1b7e09c41a984df06be1ebc0f0950080e3019428980b516d625e405b862101220184188838b07760ef40388dbf0d5641c49ab800b003e1fac6de80a78c5a17147c2407192ea1884331859f0b7e029ca15890d27063e143f781e503ba0b9c317867708d601c2069c0810a2602d40328b6b12f2370405b862100c20c440779275071636fc2df80d31b7a0396114818081a718b47c24065816e18840408513016a01843318091062207a4069806524ea03941c58399072e0e0c1c0818304e203bc4c08dd30b7e5b0c23388ef04221fbc2fe852b0a5a044408682f309fe0a5a077c31107020a141c191db1dee18f47bc835306760b643f38e89021221ba072c663256101960f4866328da024403240d380c2198c069967d16d9034e0f4862100c2198c18880d301ca2354133942b0f4e1ba41c583830702060c8ed82710796137c6e98a5f0c7a0d7c1a940e58c42371cb61811a81a73bdc0f480610cc60c440488eb10d560a241c583bb077a0f648ef929326ae099c005801f0fd6371205bc513016a01843318091062202f45938bbf016e49d41448bfd07b2099a05bc091177e02f40f4851300c2198c26385bf066202f4048850b2a66387c85d8e64816b018404880b5017a24a45df40b58cc60922040c0910c3a0aa43e680b50102377406980b72d86345a069c61d05521f3405a80811bba029a05bc25105521f543c587cd0c3a5b0c1614081816a0efc33681ed05521f543c5809101022d1c5b593911509020633681ed0c820aa43ea878b0fa61a4c05b8d1109ae020205bc2a90fa61a4c9ad40b585521f3c30e853b00c1029eb618dbe812f36f41698dba812708ccb2a40918122025c049805100c2198c15487cd178e1d9204bc21d01221d5404b8061014e29642c38a4b0006270a053c091012e142c013835d014e046403192e110463c4a053c091004e02d41ae802b021e018c25780a6812f0d748d0809702b502d604887551fbe0d7454b8bab017a2fb400180611e060ed48d089a3016d029e74188232089024e6e08c03012633245808091014e01840018d9c814f261c07789bd283201d2049c0a7130e024418883ad25ae3ac48ed80b500c221347818641137a426c86a8092816b029c04883ad1d62374c188838104e22f1c2df84670bfa0522053cc0302c62dcc6018bc7012214ec9f3848f2c5e069c1f18cc8812302445e380a7180631dc05a8dc901a607b40728b732baa14ea072c091014e03cc0728dd2829358d492140f3814e02440698d9d18ee07b43188b01178e3704b1a8e270006490c0d3885919910396069809103da198c2df8bc72055034e0538091016a372463b8c031266360a05ac091014e300c63b8b01016a2dcc129808f1b0502d605a81ed014e02440308d8318ee300c5e38dc11b3a034c6e995051486159c31f81a681a73fa493d825c816b02440538d83180631dc1838bc70cc614ec3e393e70d260c741158f23022a374a053c051226a0182048c21d004e00ac26480e5016a029c0158061048e1324048802913fe296c31080d309e614643c287192d864b6c52f822b290d034e31c92f529ca16ec993826c8123009c0488b95154e078c0878ecb01a5024608e802b004e13240488a9703c6018c0a886d50f1e034a048c02b00c2091c31c802709921884183814d15f6018c2688a850122242cb6040e5804e2fb46308d9515da292c48081e3021e4fba05ac0270056132405a80e5152e2e5401481e3219604743c386cf0605039605a84fd0cc6188401584c922a502d6013802b0992029e05e8af918de29640878901023a1c7c3698063029d02460158aa7084601840488aff0b7e0ebc2ee8afd04be06d4126865724c50246211912d03d617442ca8e14810b1e0c0428005178608ac30e92db27ce2074689408581e618ac3c1864b0fae1d341788a6907b9020e67285bf19c101e6072820280cf16f47fc4055a04e37aa024c2832c8e0ada013c027009201e4167808300aa019c5dc808503422f72013c04900aa019c0428079059e54f40418027177213f419640678092019c02a8bd7010a01e4b548755037230ca02ac06700aa012403c854319e21d546568309004e0874041808515b2056c087831f1ada2e9c38f40558a86015403c80492d520b642ca852f1d12245c023964f296a259a02ac0550ba5021603c8049017a24f40338d5b0c7a02141aa8e8905b214bc20b8415045625040ae8359279641ac85b408584ea02f2024c079010a087403c804901220ebc1aa4091814e020c0138079010a00ac2648091180202d46238ad51a9a043c18640b58c3e015405a9455154102d630f814d0c6e047456984970ed9029e041809117ba02f45c7802715222f4448290ca810b0124042809119da029c1aa8cf7004e13f430f8c310c6201e431d92430b76) (q (ReplayFast.packedGroup 6 0xc4407240eb903a012a071c27d0056167206cd2b3240a0a7c7e740b79766009a02fcbbd00be341c05b8603062502de5de805f2cfa341a02fcbbd0c42017c68580b70cca4c0c8158d0f0b7616f477981f280bf2b045de805f0c4233e4068811480bf03645de86f90456038c687805f01d6287c08780ee81d708e411b822b177a02dc48f80eb01df034477540eb82160b3c270908d0aa21bc202fc0b7069633e45a2809d011e02dc31c822b283e0bec8b88e3f1f5609bc7da8faf0cae154402f802681c733e45de86210cc614ec335815d27ce1c5464c81f5049e2d1206ccbbd0c4203443b240b79a1a02dc5de82a51a19034e89a8d0c81a3199c02540b79a0e00141158d670f222ef205ac3c702d633047b1892f09ea20da048c0bd153a2ed4b4e8bf681032ac431b8af4807345a488384e722c900964c1809128de02d44c180910072020406887090456191c272823b26d64e4c82680d3004a02dc264864f06ea1f5406c878b05d102de4c1809100724e4c06884e50e1202d411d904d0102009c9b580d3016e0f1432380250b36154407180a3282a169496f92d109ae1f7c820824481a7191c1b28051079d034605a898301221c2401c8081155e08ec9c98ebb01c602dc0b48175211a154417c40b7a6d61c241f740b5930602440518709007208ac00e821904364dac9c980b1015e02d40628aaf0826065c40283ed053a058488d88a0816b260c10c80810a6a00840a14091812202d4040802709ba135c01482cb140102d624486472a5e0d9c72740938f22048a048c09304a202044c180910aa21224256933a812702044c180930122122405b805101a2191c2a8854f081208ac01380b508664ffc97188db099212c425181730c8a186c9d8831b22e635ec083850f055e06cc1b840b5804e02044c180910912154420a807101a602d425688da81a7154420a854f2951034684784150a9e24fc93a94c9028502de244808113060244323855106ca4b8a034cf6300d102d69de858108fa1a9a04bc7cf0096187440e40938102105c048c04b0912199c048805122a22282048c0810c8e009c55783651f9240f47cb922a81130ad414040818f060204044808518710226044802718f602dc5554089810a02060408783004e0014115808909ae204463d4089800a08ac0288783011239e464540898cc61874a4d869a810302f401384d70f06014460a80bd1fe6012a038c1f727b9019681e802680c3105420b894080b3136401340538b76171412d404b80b2014c04880611eae326c032809103da01c468c80891a262efc3108ac30eca11a43cf8a2109c20b3c67d8277186a03fc0258d1480e3135ca97406580b20184048805319362b0c0018d0280c301640298061152e2eac5f6800303da132c053406180a601640328ab900c22bb41788e1280c3014c02c806515720c240f680611602135c86391d080c3014c02c806500b207b403082f100e2270c26c812a80e3091c57d80531572024c1a5808100e1024e31c886501222bf421c8aa706be2bb48e3842124fe09ec966406583d2019403081ed016a025c04940a785e20e9204bc1e911ca0bc43a4874b0d261e2c2f7959b0a39024e0f4862124f6034c16040658c42198c096405980a6024468880bd06b219a402c8dbb00ca370493688a080cb34cc0444059817a024402983590cd234443108af900ca31bc0498061012e36f40538a5900b22dac17686d880b30bc4b4789791b8205fc02c85311b7d029e0488d11017a2be47408358812f0244688805306b22be405e80971d02296204bc55d0122344405e805306b2019463785410102025c6e0409380ca31bc1c7817d1172215c6de82a914b23704040c595229901961c682cb1b820bc40758fbf065236f2029c065014e024c02980bd012234440408dbb048e4a5c9cd40818122344405e808125b651c41158b6b0e760b646df82c51b7902060488d110e3a1c64349874529120e2c94b90b327e1014e04880a701a202240408d13177e07b4030809300ca1bc42ca8ec51a2a0a641268a43168e345c144873b00ee16e424488eb00a502069b2808081a319b43318093014e019404880ef0c42054cb3e8f591a262d1c0798d1503d6034468b96c30f3d03ce048859505b23a24b02822b1a0606f496d8d170e2e4d9ca6540ef8cda02445df81232c19024e040806501222e5461a8c6f0c4223943a287490e325b0c049869318ea31c40fa935b166d029e04080650122029c61a8c6f18ee1d1c47240a7810203bc0488085014e0b2c05e40a792ba1f5c3a68091014e23945df40a78122029a077c0ef0122020468c8c031b8207a4472833d0e8a2dcc38c809303ea3722077c091178e02040328aaf2a0a31dc68c8dc103d2307c0f6910f01a7132c6ce40b783d202d626b916e810301940488a97154e020458080a785960212040c091158601945538a9700e2020433183950e7e02d49cd822b150a1cec57d4081952e0244561806101122bec1a58afd053203ac542838b0a3501c60488ac305e22a9c57f82c526262bf403080890ac62bea032c0810a260184331806515f201c40538aff1d622a1405aca970c420244561967d15f605b457040a7960218f40488ac30b7e029c1af82f1138655548108748814f0c44b58407180ca144c1c5807115fe018404885bf15862bb431782f12965) (ReplayFast.packedGroup 6 0x1d340e788e501a906ae0f38121011a16f429481f9017a33a402541218006047c6ee81a7038a04842dd81ab0bea327a0d5c1210b76012c333902a8243000c02d8289083a16d429e868c820f087c36c405388a2140c090400382d2012c00180bc800f14bc32180068007035402981cb000607e2029c053011a537c0f340538512014c08381f880f350c406a8073039e07a406d80792b3a3e42066c62100e63822045c6210cd61c8437487650fde1d1436e87ad042207240f8831127ee3bac80b8acd0c1218041158411011a098c0c0947b28e6060c13888ef03563be435880cd03ba022c2e085c304b5098eae287b10751096e2278296812707840ef81d90d4a0c44a3d88e90d56086c1c5809284ab01b40d34253a29a208a128c40f004d057605e8359037e05720e1c343004d05ce184830702e503ce9288b68812707840ef92b103b10236049808d0385001600280f2812300140484081800a0202029c00500a5020e0028082849b00142be40ad800a02b2039c00500e5004e0028012849700141314177800a05da03ac00500e90136002804c833300140cc41c9800a0722117c005045d057e002815e818300140604249800a3cb20d3c005034d091e0028890848b001459d423b800a352a11cc0051b3508a6002969e844b00149f24223800a588a10fc005228d086e002955e842f0014a144215800a22fa109c00510f108460028994841700144b64209800a24b2101c00518d507f60028cbe83f700146d241f9800a2fda0fbc005194507c60028d2283db001462e41eb800a2d820f3c00517d107960028d7883c3001468041df800a361a0ecc00515d5075e0028b0a83ab001454541cf800a2f220e5c005176907160028b9e8387001469741c1800a30fa0dec00516f506ee0028b4e837300145c541b5800a32020d6c0051a6106860028d92833b00146724187800a36e20c0c0051bd105fe0028c9482fb00145a04173800a30ba0b7c005121d05a60028c2082c7001459e415b800a2b2a0acc005157d05460028b18821b00145b340df800a2cba06ac005153903260028af4812f00145584093800a37940028b170192338404980971bf903260028de5000a131c58b86210126557c06a8dfd009613e4064819f2801032600284c70126557c10680c881ab001426380c9060e024caaf93f7000a131c58b80932abe1884087810d022237f40648de5231650040028307012637f431886210096557c4d58de52316077c0f387650cd63b9c3ee92430e4a1c841d193ed25b651e4275869d093611b414b829504160cca064c005098e012c0498dfd19224b5c0c180c900ea2c5c6f2810f11850326002809306b63ecc7ec4097800636d2049c005011a34bc0498ce10762131c310801707d60b94a8286d8812700146da8b171bca012cb4e877b0cd2201c263408d800a37940028db5162e07a426386210096541470e40858c4200b2033c005170e16fc5c54055800a2f7c610405180ce0152003c3110c350016002822b053a001a012c4e50e120762003c007057a001c15487cd012600946ee80c8800f1e0c04b8007173230540288084800f001c0028e2f012e037c06a86690119037e0498531004a001ca26804b089207ac00380051c5e191c0288365127602f40e1830e81ab001c3238bb704fe014427440978cc62b8a046d1051141009600380930c8e00940288cdd28d608ac14e8647004a014466e8007012602345e28345165902363238007004a014466e809328d608ac96e87cd0fa61f5c38686930e9a062c06f808c804b44d400393ff0fa61a4c3e6870d012600146c7822b03160a74598400781aa024c04b85370512001c0128b231591001e04980070299025e01281510f06025c44488a482a3024c04b889e81ab00946c740c58c365afcb1b944c804b0b4c012409382a200941698159018a104c01282a90faa1e2c3e687a904a2001411580d5012614620acc0c5082644ca0a8c0c504a21e0c7c0952e829f37cc5bf8cdb1a52070460a40c5818a025e04b82a8829b0acc83f82b882931fb43f54143804e15bc9d4903c825b403c54f4119800254ea06ad2c101a903ce6ed8dab01e6336408c8df500062c3a079c1191bea04b45be80f31a4e050c1478c890cc63d64609412d8286304c91c8dab01e6349c1478c89060e012c14481191bea18bc6ed81070b7616d4224841d0a460562083c497182226a43f781830eea10347ed40f398260f4466e812d023237d40a48107009618840794149823236ac0258df10c4247a424b93811b1504b608c83d11bea33647eb8dab23d218bc9fe87f717b22c3a08ccddb02324d3c91c8dab02574464025411b83de0a8a08cc149023237c40a6812a8233052408c814d00ae2c3c09683b5109a0d6c08d83ed01b65664467412d9b1605245be8b0f011e04b4609414d82922df4609837d1b163224129808f161d05260a48fe9028737c43328ddb24721f749f68143009505266ed8cd900962c3c33492390fba4fb4b4e8daa828750b4a0e4119961e362c03a8c13021e04645be808f023604b61298c888237304c1be811a823301d4609810f025a04640e98cd8825b304c644830700ea043c1b3807d238a3362095ccd916fa36dc60941238c421f7208dd20d19b104669068c12820f0e2c1ca8eb1191103ce9298daa81df4f5468240e59dee)))) (q (q (ReplayFast.packedGroup 6 0x1c8407787e30ef63a440f6804b08a24d540454101811a040408386210cca1f8c33587690e9a1c84084811103f6080c064805f25b607a4025822b07ba114417292a708c1044608386650c421f8c084877b0222012c228849726aa51240cf81d68223041c33286210fc6042433587210e9a1dec095821103e2075c0da83d707ba044480b839107260bcc02586210226200c295852d0a020a5a084c1070cca07840ec86210cd61d3414c4101820e188404686650cd61d3407d81991f4a078207dc08d28e609c4a3d8183183a012a079c20d040503be748809680b7012c0558107023e069c310805b0cce2da411581210cd60014390829c8157012c07781cb0c4205bc0fe815906b2125c40e84f521e244649f380ab099e067c03a89bd02e503be0e586210096199c0b881f681d70c7c30286d881cb1434082850a818b1224062802b0cae087407280eb054201949c680010286012c8b38f8b01ed03ae01584ad0056195c31d80c500ca0fa49c6856b0af2012c250857506f603dc7fe860c81cb00ac32b821d01ca02bc7d840e58166031401586570c76039435787550a2a0a84032938d2be2012c18b84fb01ed0396062802b0cae18ec25680b3015e019474a938d277a2fd4781801f0a2a1cac069c0f7009503160158657043a111204ac2010275021e94191eb04660c2a03fc28f25ae1d540e9804b0ea202341388183183a09fa024c0e500920c44355807f2b6a021c07d804301d5021e072807f209a0a2402493d52b6a3ac418886ab24ee034c043833f06024d5c9d88152810f039403f904d051201249ea8909020e021ca568176810f039403f95b5045601241888eb101a600141a680c50a6e165c72887a480ff039403f809501e501fe0728049010e0c44355828927aa01fc07581090202052416b91c881d70c44355828927aa49dc03f81b123924d5c0a4408781ca012414493d500fe021c005801f013202cc142408786220a24758833f018a06c401f80ee8093034c072828901d60c640438385009203cc05781968093185c18b95b5209a01241808153815e08141204087851203ac30b85b32d7e57ec946808701e652bc82640eb85120f341ab918101620b5482f40e5811a086c06980050a4e187c3e387971e66041a069c00301d618843318153011a034c3b287dd062203943f787a70f82069a0a9c3c906ca012c285825b0c0d03ae08380eb011a086c0a881ad0c421b74069866b0f5a0c4407281a72a8a09c41ec818081a7041c310815301a605fc183818701d6023410d96c30f8e1f1414d86bb0fde1d9c115827d009609ec24b84510a4651242ac81a3035103ae31081f527ce03aa069c1070c42198c3e293e703ea188433187650fde0234069804a853708340bf415382a2025c0a9815a852b455c99f84e7266909462de808c803b007418b93d7043249ca0a3c0bd151e051c54641bf969606fc7aa88c11e9e1932092c125098e09447394235970221743318603046a4452028cc2b00a24c2211ad0d9046a2e22092ca9317762facb5b8b90809f0804149804f024a08b414d4293a362469c273911682bb00a47ba87a4829f2b1c1008667052605740a784f92802188470c8b2b12922eba146c3fb229d098e1008ac71d79023e04782fb044a381c9b8416d8cfe176447941158c7e069a06ec0dd039d01e603c815b03c2073c31080d10cd604540a6872103760a7c7af81f6829b1f1c08a87670456518c9bf92c480f3053406a81e7017a07a4131809d01be01cc03c82ed1c0a381c0b64263817a041c02581f90383024427a87750f0a14720a6c5310382098c14a814d02b20a3404b429586b206d4146d2a528f651cc32086be829b03440f4814d0c4219ac3a6822507b9098e0a68621051a012c33386bb04564ee4204826303d24464125426384c6077a146c62103b2034412e41c19ebe19a40919467029a1884298908f27720a3402582cd082e129c7ad8295071a07020a6c2a30cd23d7c0a6827107e20a340c4804a8547188402586670cd61c8414f817182b20d640fe84f502e10a7e02d829d8a620314956873a853323940ef42958c823da2146c0ff03b10536298814c84f307e402f810d05da4e0a069c0d3188609e2069cc4301a50a1e2aa817e850b11547f7428383561a7a0e0c1c102c5092e12581f8838307040b681ec8243199c09041138cca125c08984510f8a004460b84f50369044e0f68637022509fe0f281a103fe26a213ec1a103fe078490981ec84f7199c02687a1092e061c02f8279aade080a13ac2f103c103de07b92d484df1a9c04640b9818602cc05c89b082e705cc18f41ff8b7e068209cd0c90272463207bd2e109ce44ea073c0e701ee41a410e81fe84cf00141198003048d098e41c81bc84b7085c0c084f5030d037605e83d104b6037c13182ed00e601e472280dd1c0d098e12d80df01aa00b405e425b8096041c0e586690fba4fb40484027887a009a117c43f004d087e220802680c7018c01341dd8876009a0e4c4d3004d071621080268357132c013418d8aa2241a043c0871d6d01c6038935c8243187c98d4107824202340f38107247202f40258451031a07e20b8c1e92801041e00181ab034e18fc0b885bb1e1a0484aa180e509120d94726810682e302f400181ab034e18fc09081c529ca13cc0b88775045d071610f85ed0f7e) (q (ReplayFast.packedGroup 6 0x443a003c013000e00440f0401798863c8401692548023001c00981bb02b6004c00481ad0cc6073c36e8711049d001e0258009000e069c22f825b00221884a6281688023199c02b8009002e125c12d8007000a1f74008936727da11241228803011a14c465d85b0802f07e40fd80850191001e02b80090cce004c002800703f2079c0b4850305da014c0468073013a1b647028e0d019a50c4449400780ae002400b8667000a1884335805b030e079417f8203000e1254033938104960232033c0130012061c02b866704f219bcabf405b8012096c24b86670c421f1c349812327da0044ab48449001200142dd86a7011a200c0ff40578012001408680df03d606e424b86210a0618bc9218011270216ec224826e802f015c004801702d1015e002866d00b6015c0fe81cb0c5e125c2818621248600442dd84490d4e020a02bc66700260e3c13c90390c42015a02dc10d02fa037c310903880af07e428196b2809b061c5ec81fc800b004c004804d009208a4002967d000501560098169039e0e3c0e5404d99ba004e00480810026012c026824d03f5013602a804b009a0604141818902a1013602a804b0102016c02681b5073e577c0eb404d8356096404681ab05c6533c2dd804c80ab012c009805b06b207f40ce81ab05c6533c2dd8083009b1124036401380aa004c02d8537289a112437a85bb00061884040804d00ae061c038804a80ab086c04680130006020402a8621009a16fc02bc0792485015631087dd27da061c0d0804b04b6200a016c44900ae0232009c081009a004c3109239005a027424480cc805b02f40b481f909fa580404640138026022c033802d02d205fc03d8150805b019c331802d03f202f406a83ff029a0152016c6630cd61c54127802c8027004c33181a080cf037c08681bd0372058c1ff866304ba019a045c005048e3e843da828b01be385c0dc40818912012c12d850b00fe0d6c7a4407f84b601f628592e080e3096c7e3405b80b600240388075000501e612d804a80eb069c2cd90790912398499282390b8a09b2009c01303cd01c6004805b0b3601c44d785dd0446482c03a8b9d2842155a03ac1a70b364cc40e281f9045a0432038c009283e10d40d3859b0912397c9928239038a123c086405b8012165c0d380050a4a016c00180711e66099c3cd8721284a067403f828680e3069c2cb805b0006385c002405b800a1494123823d1c5249ba02bc5bb0b8a0952016c05b03a9005e0dc83210339004e03e81ea80130024064801303f2188433481e50fba519c3e293e704da09ac02580051eb603fc01640098096125c00484f5002601c4184862100ae005c3349161002207641098451137a0234040936f034e1fec07f8004805b0e2c016808c80e3012c03881db01aa0024009801706d613d424b8091031245843bc877d0bf21a4c39b837307160fac17285f080e30024009836b0382012a02bc009002601d402b80d50656012a02bc0750012133c3108070802f002400b805703f2012c0d590f129f213d424b94cf0be6023428c84490f0e5a5c3b781a7038a130a02bc0130cd2188436c86210012015c3ef805f00e343c402540578012004c334862105da015c02580710992443c87880c880e30024009866906124fdc085804b0c421f74a338ec90f6a12d430881ef02363d6c0ea40578026005c3348621200e1d9c20487fd0892012cad3808d01fe00143af9697034d005e0f38009002618840f082751da20762004c013001202340ef8017034e16f4294804b03f622140eb401783be005c02b8013017a0c24004808d0a5e012c84481fb03ae114424b81890efe13bc138877702f6416a02bc013017a00240468b09000900b62dd85bd022a1a02004c0bd002619a4004967d0009002603c936f002e02f4016800900ae004c0fd8071109a26f427980750096125c0eb80ad255d01c60d380bd036a01c40af8f1901160fac172808f0e3a1bf46b58268811f35aca12408b86d60e2c1ef8ca10e4a1c6439794252ce6032a016c013000a0c249b78953034d005e05e8013064206f2009c0130156005c11d81eb03ce00b430186050cca52c4046871d0f2e1c443498f3303160012016c01703ce18840f581d90116078401681de8117005c0f381eb06fa01f67ac81ec802f01f400b80d1036d016e7ac8096802f005c05f94fb00fa44dc06d80731c16033436c401780fa005c17d83651c7638e436c401780fa0bec00b81cf01aa01cc05e80dd03d2386a00bc017045a016a00bc07d05f6005c7118e210cd61d3404581bb03aa23940de408b85f6388c71083bf06221e049b9401799ba0bec03e82072a3e069c00b80df01aa01cc702808e802f005c02dc1bb03aa4d940de401780b6181400b831c80fb0b9405f822480b708b417586210e0200146e782511f4d005e363871c8027016c00983590396188402581fd035643c2009c08d020e188404580bf05ea024c00981a709aa184c074886c8027042c009807f00fa02fc17b83b108ee005c31f816d1e1a04147cf913703a20e1415681b28127022c049808c802701fc03e80bf05ea0bdc1d8847703b2025c064801329ca3c3408284f30b76031c0e8804b070a09c42d44093817e0b9408386210cca19ac39080ea8117041c310808d0cca040404580fb0125022e083866501e6041c31086650cd6) (ReplayFast.packedGroup 6 0x152c0c6802d0c3611c41108c0b003500468a78435016e502421582de8013000c0038005091209dc015865d0c22183c31e82df0012005c05b82fb02aa0282004c003000e001432e860f05be18f4244827700560804a1085510276264440694af12ad001e0018007059e00ac2448015005a127425384a90012004200ac0092731004600884e5004a39ea008c003005602dc9de80c3207622340bc40098006001c0158ff5059e002400b802d096615445b19195035e264409381c68013185424f849d094e404c2ac4007800e1224001802b05f60bc472140078006122401582cf0096017c00381ab1cb243c2003cb49017a2b1467e807b186d0016001939700060014003802b0402012c8a78015096a00449c69377277a0dbc05980c30562026c9ab84271816002200ac0030952001c1fe94c1005600148a786530096122417d83630b32502405b938d294e4ef41b785750af2354c06180fd062228ac0cb804e8023000c002914f000e00ac100804b0cce12d424480b705f6139403780af01664d5c213850d08aa00240a0917103921ab42d384f500290026001823d005608044ec81290021001600384b3001206340028023000611c4015820111c20d8c60583370035008e0018009000a11c430b800700563d3425984a70402012c33394212a5a0fdc1d080b911c20d8c60593cb02ba053a002c4a7000a15d4a104005800612cc25380090ca60fec79a803b031a001c0158201000a302c2cc85770037000c01582fb006d0016001803b005620bc25982010096199c0e694ef29b204bca6a8383068250c4002815d04c5004601c89c48013000c003865d0c7650840018f4d0cba184c015863d0c76183c9cf882f08121224004803b0816250c05880af22da57ec2d88197071208d40284009800600ac244865d0c7a536404a4007800e000c0158201002e184424e84a90012004434794a7277a15e41d08d5301863d0c6fd8427181600a475e8ac70dee00cc4e54011891237ec05b4009802e08aca378011007e002400186110952127401582010096199c9bb868f294e4ef42bc8d5301864d5c21381b318162cfc4e340118006005c7f2849d0056245410c8011007a4ef2008d46f0011001e2538f4d0022090400180410cba18f431d882f0036129c0088f4d00460fdc003802b0402416c09e819512ae038c09d4041894e00b201bc00300560804076402d8006004400b802b006e4a6c0d78003002e12cc01682cf006e010c09884e5015e01040bc40438006005c01682cf096600dc0158e7b057605e4a578041905e04d201bc003005a0b3c008801700563fd42598415006e184c49f82270cb20c6c2a88103232a06bc0bc4037800600b4167801704ee097ca108489005600dc4cb86c10026142ca2c950d02c245b4afd816b0082158410740418006265c2858b82806f000c32985e6805b000c00b802b1fea00b424488e100260d8c1b4854b00c2186a016c011002e00dc01680030056080425988e1000e302a01bc0030022005c0158639132e0d8c11385130482416c16d85991c6a21ecb4b402d8022005c025802d000600ac28582010cce1064417848906c600a41fc8539033659f45638292805b000c43582310005005e24484b5002e00b401b403d81663d0c82f40378006197431e863b0c264e7c285822b005600f4a2c93c702ca01dc05780b32bf6045c1388197086e0e0c0348003273e00ac40c8cc11d5a06ac967402d8006005c11584b50216012c0089409016e4e340098e950ca6033c2d88897113609dc16786892382010402184c7005a00da021c6671dd501063338eeb0179005e00184b5002e198432c863b2812070a00bc003096a004400b860f0c7618f43298559007a01ac11f403d800600ac05b8435086e02ecab54017800612d432e9409016e005c2ba95bc802f000c25a865d281202dc74a938d0022089c82d804b02160c1430b8559113616c416781670bfe0de41bf93f10006142c333802b002e4fdc05e829303d229a402f8bcb0a06049201bcba118364fe45f5402d89f2572c5ef9130802f000c0158667002a00e409693f7028d005601680bc8023000c007802b002a12d401b8043007a004415d82b9277a0b44a7940158912000c023804105720aec16882e5007612cc20b84090096199c005802b00260054a578f43295a065c28681b3008a005c09693b71621005e00b80bd152a13e40d591b4808b000c8918e3510e60de42b440398072145c999920709ce449200bc667002e00b6b3e8b04802f13e499c81ab240608cc578401580761444009c0030cb218ec0e14011808a002624480b6800f000c20c882f29b218f414683390cb9001600191230082011c00281c90dbd0016001850b0056017c00280590d5a544427c8af6800b0d6405e8aef1536369a001c013000e002433680490006082410a820b02de188481c804a8007004c00184e3091a12240608201235d000e00380090cda000c31080130092198c24480050096085c28593390fbe1d943f1866b0fde1dec00b804d0191001600884ad24620012008c48900260024336800700060014115823722f601d4008817506ca1f9c182833700960c7410b850b0e3a3cec92c869304ca17c2008c0090cda01fc0254009802200240c040118026001c0048049035a061c0a88249045206ac00a80550c42))) (q (ReplayFast.packedGroup 5 0x448c001401f86be000a00ec63d0005006e00083628033195c00140138002017a003c003000e1384001939525be006400d80131e1d006e00c8007003a24ec00f801b23d5007e00c84370166516200ec0030fb2063c0aa401b80360384130928280370064912939280334b3400192df045e3c3c0ee939f258e00c400092e3258e00d494180b122da166497282910aa2098449d8f8f297a443414085bf06ed004e10f9421258d001e0028001000600648228013003a006c96684ad00960194003949502ae3ee48c681a5000249940e289c8803b12b40018001002600a402580071ff61d0400e806528de00bc043401d800618ec74a83a10cfe1a04217860c800f004c003807c8033000c00c801d04e6006a00ec00300324f1c32884a5003616542bc88972349006e00180130d1247047f892e0803312c49e380648027000400995372319004e0098f0f026e052c0a2900b25be411425880f900ca53549c681cd01a5004e09b8013278e4f3c0379045001602bc097813880270004a9b400f81b2027a006c00100062c34692800f0002004c37b80190036043c006401b94da1484a80878e8033006452b81ab14d900660e480591b4d005600082008027004400980bd2a7a029c05e40138002004410080010006017c01480bd099e078c0318c7f104631a2008c003001f1384002400d80c64c047d24001800600ac256800300561384000800d005e195c02e400d8006012c00080c50056195c006850b091201949c68437086a030c00f819701ed0036001802b0002031432b91c109120192000c0031fbe00ac2708001279e003403780b104ae51bc36b802f1046525415d855b01ea12ec9024001800600ac000865501e10006001802b1fbe1384250804b001e039c9df91f70266046400088950026004400a4013a71a4ef414a801f1ce9003e24480170006006c01584af0cb613849de95f10042003cb2784710482004c28681d1015e026400c920503660fd401440138006006c01584e10cb63f7caf8847117ea12bc02594e50025006e001802b095e012c7ef84e1018602a400b80a50906004e00c8007267d004606b858d0ac2004c00881f3023a43e200bd319264a009c79e40159e764c5c01393228027299c53c84fd03e5001e003961f14d9001e2818006802307cc63e84fd191d002673b92b2800f13e45264005800600ac00380050321001e00180050cc2012c4cb850b0cb218f431d860f0c2200ac01680070aa6122436090790026064c83294590486028c0b0916d003a02d2003c50b037e08f417d91e501124822002c0030056001c100800504ee122400486530022129c259942111c2) (q (ReplayFast.packedGroup 3 0x12c0028003091246cc000850b267e002400640018002002a002c00b000e0052001c0030009002e008801a800f007c00340038032001a000c005095a12240038003003212bc00380170052008c9de8021003a57c419b9439093a4a649c683352d2e246c201801f00260054016813f2c9e06140004003800e007c00c8325292a1b5c001806f278e00bc9e7946f015e002c097800e8047176424180248037006c0034017800e02dc00c801680270394011400d802600ac0139010800f1224003400989ea140c006400180020022001c253000500b600094ae805700049324029a382000a013c0010eb1009697a80028047) (ReplayFast.packedGroup 0 0x22)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37002 : (runProg 6 (evenMask 217) (s37002,get4 s37002 0) p37002).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3942 := (m.poolC true [44] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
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
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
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
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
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
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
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
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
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
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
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
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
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
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 20] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 39] [57] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6505 := (m.poolC false [23, 34] [57] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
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
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h40 h52 h54 h56 h64 h84 h90 h100 h106 h107 h110 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u109 := (R u126 (R u110 (R u106 Z2380 106) 110) 126)
  have u112 := (R u126 (R u110 (R u106 Z2386 106) 110) 126)
  have u102 := (R u126 (R u110 (R u106 Z2391 106) 110) 126)
  have u78 := (R u126 (R u110 (R u106 Z2393 106) 110) 126)
  have good : Claims4 f s37002 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3975 u78 78),Z7068,(R u1 Z5 1)⟩,⟨(R (R Z807 u78 78) u112 112),(R Z4806 u112 112),(R Z7557 u40 40),(R (R Z807 u78 78) u112 112)⟩,⟨(R u65 Z1700 65),(R (R Z5393 u90 90) u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2941 57),Z6007,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4196,Z7188,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1051,(R Z4924 u78 78),(R Z7691 u28 28),Z1051⟩,⟨(R u71 Z2019 71),(R Z5492 u112 112),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3259 u125 125) u128 128),Z6737,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4396 u112 112),(R Z7290 u52 52),(R u65 Z424 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5034 u78 78) u109 109),Z7784,(R (R Z1233 u84 84) u120 120)⟩,⟨Z2412,(R Z5606 u102 102),Z2412,Z2412⟩,⟨Z3517,Z6833,Z3517,Z3517⟩⟩,⟨⟨Z598,(R Z4641 u109 109),Z7438,Z598⟩,⟨(R (R Z1495 u94 94) u125 125),Z5303,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2656,(R (R Z5728 u102 102) u109 109),Z2656,Z2656⟩,⟨Z3756,Z6932,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4007 u102 102),Z7089,(R u65 Z33 65)⟩,⟨(R u65 Z851 65),(R Z4830 u109 109),Z7587,(R u65 Z851 65)⟩,⟨Z1773,(R Z5417 u90 90),Z1773,Z1773⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6357,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4268 u90 90) u100 100),(R Z7213 u52 52),(R u7 Z304 7)⟩,⟨(R Z1097 u30 30),(R (R Z4954 u78 78) u100 100),Z7715,(R Z1097 u30 30)⟩,⟨(R u110 (R u106 Z2163 106) 110),Z5516,(R u110 (R u106 Z2163 106) 110),(R u110 (R u106 Z2163 106) 110)⟩,⟨Z3355,Z6757,Z3355,Z3355⟩⟩,⟨⟨Z515,(R Z4439 u109 109),(R Z7310 u28 28),Z515⟩,⟨(R Z1312 u28 28),(R (R Z5196 u90 90) u100 100),(R Z7823 u40 40),(R Z1312 u28 28)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R Z5634 u112 112),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3570,Z6857,Z3570,Z3570⟩⟩,⟨⟨Z654,Z4688,Z7471,Z654⟩,⟨Z1569,(R Z5326 u90 90),Z1569,Z1569⟩,⟨Z2731,(R (R Z5796 u107 107) u112 112),Z2731,Z2731⟩,⟨Z3787,Z6965,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4056 u78 78),(R Z7126 u52 52),(R u65 Z68 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4851 u102 102) u109 109),(R Z7607 u40 40),(R (R Z914 u84 84) u90 90)⟩,⟨Z1833,(R (R Z5443 u100 100) u102 102),Z1833,Z1833⟩,⟨(R u121 Z3057 121),Z6511,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4310 u90 90),Z7247,(R u71 Z330 71)⟩,⟨(R u7 Z1135 7),(R (R Z4982 u78 78) u107 107),(R (R Z7739 u28 28) u52 52),(R u7 Z1135 7)⟩,⟨Z2207,(R Z5558 u107 107),Z2207,Z2207⟩,⟨Z3422,Z6786,Z3422,Z3422⟩⟩,⟨⟨Z553,(R Z4494 u100 100),Z7364,Z553⟩,⟨Z1375,Z5233,(R Z7847 u40 40),Z1375⟩,⟨Z2560,(R (R (R Z5673 u100 100) u107 107) u112 112),Z2560,Z2560⟩,⟨Z3613,Z6878,Z3613,Z3613⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4742 u78 78) u107 107),(R Z7491 u28 28),(R u7 Z723 7)⟩,⟨Z1594,(R (R Z5345 u90 90) u112 112),Z1594,Z1594⟩,⟨(R u56 Z2828 56),(R (R Z5821 u109 109) u112 112),(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨Z3833,(R Z7011 u40 40),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z4088 u78 78) u107 107),(R Z7158 u40 40),(R u20 Z160 20)⟩,⟨(R u20 Z971 20),(R Z4881 u109 109),(R Z7630 u52 52),(R u20 Z971 20)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R Z5473 u107 107) u109 109),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R (R Z3123 u122 122) u128 128),(R (R Z6683 u40 40) u52 52),(R (R Z3123 u122 122) u128 128),(R (R Z3123 u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z366 71),Z4348,Z7272,(R u71 Z366 71)⟩,⟨(R u71 Z1174 71),(R (R (R Z5004 u78 78) u102 102) u109 109),(R (R Z7760 u28 28) u40 40),(R u71 Z1174 71)⟩,⟨(R u106 Z2284 106),Z5582,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3451,(R Z6804 u52 52),Z3451,Z3451⟩⟩,⟨⟨Z580,(R Z4602 u107 107),Z7400,Z580⟩,⟨Z1439,(R Z5266 u102 102),Z1439,Z1439⟩,⟨Z2632,(R (R Z5692 u100 100) u112 112),Z2632,Z2632⟩,⟨Z3658,Z6905,Z3658,Z3658⟩⟩,⟨⟨Z770,(R Z4785 u90 90),(R Z7517 u40 40),Z770⟩,⟨Z1638,(R (R (R Z5365 u90 90) u102 102) u109 109),Z1638,Z1638⟩,⟨(R Z2874 u120 120),(R Z5845 u112 112),(R Z2874 u120 120),(R Z2874 u120 120)⟩,⟨Z3875,(R Z7043 u28 28),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3986 u90 90),(R Z7072 u28 28),(R u65 Z20 65)⟩,⟨Z811,(R Z4814 u100 100),(R Z7564 u52 52),Z811⟩,⟨Z1712,(R (R Z5398 u90 90) u112 112),Z1712,Z1712⟩,⟨(R u57 Z2946 57),(R Z6081 u40 40),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z264,(R Z4220 u107 107),Z7195,Z264⟩,⟨Z1058,(R Z4931 u78 78),(R Z7696 u28 28),Z1058⟩,⟨(R (R (R (R Z2077 u100 100) u102 102) u112 112) u120 120),Z5497,(R (R (R (R Z2077 u100 100) u102 102) u112 112) u120 120),(R (R (R (R Z2077 u100 100) u102 102) u112 112) u120 120)⟩,⟨Z3317,(R Z6743 u40 40),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z431 65),Z4404,Z7294,(R u65 Z431 65)⟩,⟨(R u57 Z1242 57),(R (R Z5038 u78 78) u112 112),(R Z7790 u40 40),(R u57 Z1242 57)⟩,⟨Z2423,(R Z5620 u107 107),Z2423,Z2423⟩,⟨Z3524,(R Z6840 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z609,(R Z4645 u109 109),(R Z7446 u28 28),Z609⟩,⟨(R Z1499 u125 125),Z5309,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2660,(R (R Z5737 u102 102) u112 112),Z2660,Z2660⟩,⟨Z3761,Z6937,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4018 u109 109),Z7100,(R u1 Z37 1)⟩,⟨Z859,Z4836,(R (R Z7592 u28 28) u40 40),Z859⟩,⟨Z1787,(R Z5424 u112 112),Z1787,Z1787⟩,⟨(R u57 Z3021 57),(R Z6395 u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4279 u90 90) u107 107),Z7223,(R u7 Z317 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z4959 u78 78) u112 112),Z7720,(R (R Z1102 u30 30) u54 54)⟩,⟨(R u110 (R u106 Z2169 106) 110),(R (R Z5524 u100 100) u109 109),(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,⟨Z3375,Z6761,Z3375,Z3375⟩⟩,⟨⟨Z522,Z4462,Z7325,Z522⟩,⟨Z1355,(R (R Z5201 u90 90) u112 112),Z7827,Z1355⟩,⟨(R u57 Z2518 57),Z5642,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3577,Z6865,Z3577,Z3577⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4707,Z7476,(R (R Z676 u30 30) u46 46)⟩,⟨Z1578,(R (R Z5331 u90 90) u107 107),Z1578,Z1578⟩,⟨(R Z2743 u54 54),(R Z5802 u107 107),(R Z2743 u54 54),(R Z2743 u54 54)⟩,⟨Z3803,Z6978,Z3803,Z3803⟩⟩⟩,⟨⟨⟨Z88,(R Z4062 u78 78),(R Z7134 u28 28),Z88⟩,⟨(R u20 Z921 20),(R Z4857 u102 102),Z7614,(R u20 Z921 20)⟩,⟨Z1871,(R Z5448 u100 100),Z1871,Z1871⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z6525 u52 52),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z334,Z4319,(R (R Z7252 u28 28) u40 40),Z334⟩,⟨(R u7 Z1143 7),(R Z4987 u78 78),(R Z7744 u28 28),(R u7 Z1143 7)⟩,⟨Z2242,(R Z5564 u109 109),Z2242,Z2242⟩,⟨Z3428,Z6790,Z3428,Z3428⟩⟩,⟨⟨Z561,(R Z4508 u100 100),(R Z7378 u40 40),Z561⟩,⟨Z1379,(R Z5240 u112 112),(R Z7852 u52 52),Z1379⟩,⟨(R (R Z2586 u52 52) u54 54),(R (R Z5678 u100 100) u107 107),(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨Z3617,Z6884,Z3617,Z3617⟩⟩,⟨⟨(R u71 Z739 71),(R Z4746 u78 78),Z7497,(R u71 Z739 71)⟩,⟨Z1602,(R Z5350 u90 90),Z1602,Z1602⟩,⟨(R u56 Z2834 56),(R Z5826 u109 109),(R u56 Z2834 56),(R u56 Z2834 56)⟩,⟨Z3854,Z7024,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z4095 u78 78) u112 112),(R (R Z7165 u40 40) u52 52),(R Z189 u100 100)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R Z4885 u112 112),(R Z7646 u28 28),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R u7 Z1990 7),(R Z5477 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6715,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z370 71),Z4356,(R Z7276 u52 52),(R u71 Z370 71)⟩,⟨(R u20 Z1193 20),(R (R Z5008 u78 78) u102 102),(R (R Z7764 u28 28) u52 52),(R u20 Z1193 20)⟩,⟨(R Z2316 u46 46),(R (R Z5589 u100 100) u107 107),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3458,Z6810,Z3458,Z3458⟩⟩,⟨⟨Z586,(R Z4614 u107 107),Z7408,Z586⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5284 u107 107),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2640,(R Z5698 u100 100),Z2640,Z2640⟩,⟨Z3677,Z6918,Z3677,Z3677⟩⟩,⟨⟨Z774,(R (R Z4790 u90 90) u107 107),(R Z7525 u28 28),Z774⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z5371 u90 90) u102 102),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R (R u56 (R (R (R Z2899 u40 40) u52 52) u54 54) 56) u64 64),(R Z5852 u112 112),(R (R u56 (R (R (R Z2899 u40 40) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2899 u40 40) u52 52) u54 54) 56) u64 64)⟩,⟨Z3879,Z7049,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3992,Z7076,(R u65 Z25 65)⟩,⟨(R u1 Z825 1),(R Z4819 u112 112),(R Z7576 u52 52),(R u1 Z825 1)⟩,⟨Z1731,(R Z5404 u90 90),Z1731,Z1731⟩,⟨(R u121 Z2956 121),(R Z6215 u40 40),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z268,Z4248,Z7199,Z268⟩,⟨Z1073,(R (R (R Z4940 u78 78) u90 90) u100 100),Z7701,Z1073⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z5504,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨Z3333,Z6748,Z3333,Z3333⟩⟩,⟨⟨Z457,Z4419,Z7299,Z457⟩,⟨(R u121 Z1274 121),(R Z5046 u78 78),(R Z7798 u40 40),(R u121 Z1274 121)⟩,⟨(R (R Z2451 u109 109) u112 112),(R (R Z5625 u109 109) u112 112),(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,⟨Z3531,(R Z6844 u28 28),Z3531,Z3531⟩⟩,⟨⟨Z621,(R Z4654 u112 112),(R (R Z7451 u28 28) u52 52),Z621⟩,⟨Z1558,(R (R Z5316 u90 90) u102 102),Z1558,Z1558⟩,⟨Z2664,(R Z5746 u102 102),Z2664,Z2664⟩,⟨Z3775,(R Z6941 u40 40),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4023 u112 112),Z7104,(R u1 Z42 1)⟩,⟨(R u20 Z878 20),(R (R Z4841 u100 100) u109 109),(R Z7596 u28 28),(R u20 Z878 20)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5431 u100 100),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u57 Z3031 57),(R Z6429 u40 40),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4284 u90 90) u109 109),(R Z7228 u28 28),(R u71 Z321 71)⟩,⟨Z1114,(R Z4964 u78 78),(R Z7724 u40 40),Z1114⟩,⟨(R u106 Z2177 106),(R Z5531 u100 100),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3384,Z6770,Z3384,Z3384⟩⟩,⟨⟨(R Z543 u107 107),Z4467,Z7332,(R Z543 u107 107)⟩,⟨(R Z1364 u28 28),(R Z5207 u90 90),(R Z7832 u52 52),(R Z1364 u28 28)⟩,⟨(R u121 Z2538 121),Z5652,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3593,Z6870,Z3593,Z3593⟩⟩,⟨⟨(R u7 Z707 7),Z4720,(R Z7480 u40 40),(R u7 Z707 7)⟩,⟨Z1583,(R Z5335 u90 90),Z1583,Z1583⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z5809 u107 107),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z3823,Z6986,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4068 u78 78),Z7146,(R u7 (R u1 Z101 1) 7)⟩,⟨Z954,(R Z4871 u107 107),Z7619,Z954⟩,⟨Z1879,(R Z5453 u100 100),Z1879,Z1879⟩,⟨Z3105,(R (R Z6563 u28 28) u52 52),Z3105,Z3105⟩⟩,⟨⟨(R u7 Z339 7),(R Z4335 u107 107),(R Z7256 u28 28),(R u7 Z339 7)⟩,⟨(R u71 Z1158 71),(R (R (R Z4993 u78 78) u100 100) u107 107),(R Z7751 u28 28),(R u71 Z1158 71)⟩,⟨Z2250,(R Z5568 u112 112),Z2250,Z2250⟩,⟨Z3436,Z6795,Z3436,Z3436⟩⟩,⟨⟨(R Z571 u28 28),(R Z4547 u102 102),(R Z7386 u52 52),(R Z571 u28 28)⟩,⟨Z1389,Z5246,Z1389,Z1389⟩,⟨Z2602,(R (R Z5682 u100 100) u109 109),Z2602,Z2602⟩,⟨Z3633,Z6892,Z3633,Z3633⟩⟩,⟨⟨(R u71 Z746 71),(R Z4768 u90 90),Z7503,(R u71 Z746 71)⟩,⟨Z1606,(R (R (R Z5355 u90 90) u100 100) u109 109),Z1606,Z1606⟩,⟨Z2863,(R Z5831 u109 109),Z2863,Z2863⟩,⟨Z3861,(R Z7030 u40 40),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z194,(R Z4107 u78 78),Z7171,Z194⟩,⟨Z1023,Z4892,(R Z7668 u40 40),Z1023⟩,⟨(R u7 Z1996 7),(R Z5482 u109 109),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z3232 u64 64),Z6720,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4368,(R Z7281 u52 52),(R u1 Z392 1)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R (R Z5023 u78 78) u107 107),(R (R Z7768 u28 28) u52 52),(R u56 (R u20 Z1200 20) 56)⟩,⟨Z2321,(R Z5593 u100 100),Z2321,Z2321⟩,⟨Z3472,Z6814,Z3472,Z3472⟩⟩,⟨⟨Z590,(R Z4619 u107 107),Z7417,Z590⟩,⟨(R Z1469 u30 30),(R Z5288 u109 109),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2645,(R Z5704 u100 100),Z2645,Z2645⟩,⟨Z3725,(R Z6922 u28 28),Z3725,Z3725⟩⟩,⟨⟨Z779,(R Z4794 u90 90),(R Z7530 u28 28),Z779⟩,⟨Z1659,(R (R Z5384 u90 90) u107 107),Z1659,Z1659⟩,⟨(R (R u56 (R (R (R Z2904 u40 40) u52 52) u54 54) 56) u64 64),Z5858,(R (R u56 (R (R (R Z2904 u40 40) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2904 u40 40) u52 52) u54 54) 56) u64 64)⟩,⟨Z3883,Z7055,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3998,(R Z7080 u52 52),(R u65 Z29 65)⟩,⟨(R u65 Z843 65),Z4824,Z7582,(R u65 Z843 65)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5410 u90 90),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u121 Z2963 121),Z6301,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z4260 u90 90),Z7204,(R (R Z295 u78 78) u102 102)⟩,⟨Z1077,(R (R (R Z4945 u78 78) u90 90) u112 112),Z7708,Z1077⟩,⟨(R u57 Z2099 57),(R Z5512 u107 107),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3341,Z6752,Z3341,Z3341⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4427 u102 102),Z7303,(R (R Z487 u78 78) u90 90)⟩,⟨(R u121 Z1280 121),(R Z5056 u78 78),(R (R Z7810 u40 40) u52 52),(R u121 Z1280 121)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z5630 u109 109),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3564,(R Z6851 u40 40),Z3564,Z3564⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4667 u112 112),Z7461,(R (R Z649 u78 78) u109 109)⟩,⟨Z1563,(R Z5321 u90 90),Z1563,Z1563⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R Z5791 u107 107) u109 109),(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,⟨Z3782,Z6950,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4032,Z7119,(R u65 Z64 65)⟩,⟨Z909,(R Z4845 u100 100),Z7602,Z909⟩,⟨(R Z1817 u107 107),Z5437,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z3045 121),(R Z6493 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4295 u90 90),Z7242,(R u71 Z326 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z4971 u78 78) u109 109),(R Z7735 u28 28),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2194,(R (R Z5552 u107 107) u112 112),Z2194,Z2194⟩,⟨Z3412,Z6780,Z3412,Z3412⟩⟩,⟨⟨Z547,(R (R Z4484 u100 100) u109 109),(R Z7356 u28 28),Z547⟩,⟨Z1370,(R Z5215 u112 112),(R Z7843 u40 40),Z1370⟩,⟨(R u121 Z2547 121),(R (R Z5659 u100 100) u102 102),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3608,(R Z6874 u40 40),Z3608,Z3608⟩⟩,⟨⟨(R u7 Z716 7),(R Z4736 u78 78),(R Z7484 u52 52),(R u7 Z716 7)⟩,⟨Z1589,(R (R Z5340 u90 90) u100 100),Z1589,Z1589⟩,⟨(R Z2771 u125 125),(R Z5816 u107 107),(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3829,(R (R Z6996 u28 28) u40 40),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4076 u78 78) u100 100),Z7154,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z966 u84 84),(R (R Z4876 u109 109) u112 112),(R Z7624 u40 40),(R Z966 u84 84)⟩,⟨(R (R Z1922 u102 102) u109 109),(R Z5459 u102 102),(R (R Z1922 u102 102) u109 109),(R (R Z1922 u102 102) u109 109)⟩,⟨(R (R Z3118 u122 122) u128 128),(R Z6673 u40 40),(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4340 u109 109),Z7261,(R u71 Z362 71)⟩,⟨(R u71 Z1167 71),(R (R Z4997 u78 78) u100 100),(R Z7756 u28 28),(R u71 Z1167 71)⟩,⟨Z2260,Z5575,Z2260,Z2260⟩,⟨Z3443,Z6800,Z3443,Z3443⟩⟩,⟨⟨Z575,(R (R Z4594 u107 107) u112 112),Z7392,Z575⟩,⟨Z1393,(R (R Z5251 u100 100) u112 112),Z1393,Z1393⟩,⟨(R (R Z2611 u118 118) u122 122),(R (R Z5687 u100 100) u112 112),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3647,Z6897,Z3647,Z3647⟩⟩,⟨⟨Z754,Z4778,(R Z7512 u28 28),Z754⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5359 u90 90) u100 100),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2868,(R Z5838 u112 112),Z2868,Z2868⟩,⟨Z3866,Z7039,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4116 u78 78),(R Z7178 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1044,Z4897,(R Z7683 u52 52),Z1044⟩,⟨(R u71 Z2012 71),(R Z5487 u109 109),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3254,Z6732,Z3254,Z3254⟩⟩,⟨⟨(R u65 Z415 65),(R Z4386 u107 107),(R (R Z7285 u40 40) u52 52),(R u65 Z415 65)⟩,⟨(R Z1229 u84 84),(R (R (R Z5029 u78 78) u109 109) u112 112),Z7778,(R Z1229 u84 84)⟩,⟨Z2404,(R (R Z5599 u102 102) u107 107),Z2404,Z2404⟩,⟨Z3509,Z6820,Z3509,Z3509⟩⟩,⟨⟨Z594,(R (R Z4624 u109 109) u112 112),Z7427,Z594⟩,⟨Z1484,(R Z5293 u112 112),Z1484,Z1484⟩,⟨Z2649,(R (R Z5723 u102 102) u107 107),Z2649,Z2649⟩,⟨Z3738,Z6926,Z3738,Z3738⟩⟩,⟨⟨Z790,Z4799,Z7548,Z790⟩,⟨(R u65 Z1692 65),(R (R Z5389 u90 90) u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2937 57),Z5865,(R u57 Z2937 57),(R u57 Z2937 57)⟩,⟨(R Z3927 u100 100),Z7061,(R Z3927 u100 100),(R Z3927 u100 100)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3976 u78 78),Z7069,(R u1 Z15 1)⟩,⟨(R (R Z808 u78 78) u112 112),Z4807,(R Z7558 u40 40),(R (R Z808 u78 78) u112 112)⟩,⟨(R u65 Z1701 65),(R (R Z5395 u90 90) u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2942 57),(R Z6011 u40 40),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z247,Z4199,Z7189,Z247⟩,⟨Z1053,(R (R Z4925 u78 78) u100 100),(R (R Z7692 u28 28) u40 40),Z1053⟩,⟨(R u71 Z2021 71),(R Z5493 u112 112),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z6738 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),Z4399,Z7291,(R u65 Z427 65)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5035 u78 78) u109 109),Z7786,(R (R Z1234 u84 84) u120 120)⟩,⟨Z2413,(R (R Z5617 u107 107) u109 109),Z2413,Z2413⟩,⟨Z3519,(R Z6834 u40 40),Z3519,Z3519⟩⟩,⟨⟨Z599,(R Z4642 u109 109),(R Z7439 u40 40),Z599⟩,⟨(R (R Z1496 u94 94) u125 125),Z5305,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2657,(R (R Z5730 u102 102) u109 109),Z2657,Z2657⟩,⟨Z3758,Z6933,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4014 u107 107),(R Z7090 u40 40),(R u65 Z34 65)⟩,⟨(R u65 Z853 65),(R Z4831 u112 112),(R Z7589 u28 28),(R u65 Z853 65)⟩,⟨Z1776,(R Z5419 u100 100),Z1776,Z1776⟩,⟨Z3018,Z6359,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4271 u90 90) u102 102),Z7216,(R u7 Z305 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z4955 u78 78) u102 102),(R Z7716 u52 52),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u106 Z2164 106),Z5519,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3359,Z6758,Z3359,Z3359⟩⟩,⟨⟨Z518,(R Z4440 u109 109),Z7314,Z518⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5197 u90 90) u102 102),(R Z7824 u40 40),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2507,(R Z5636 u112 112),Z2507,Z2507⟩,⟨Z3572,(R Z6858 u40 40),Z3572,Z3572⟩⟩,⟨⟨Z657,Z4696,(R Z7472 u52 52),Z657⟩,⟨Z1571,(R Z5327 u90 90),Z1571,Z1571⟩,⟨Z2735,(R (R Z5797 u107 107) u112 112),Z2735,Z2735⟩,⟨Z3789,Z6970,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4058 u78 78) u90 90),(R Z7131 u28 28),(R u65 Z69 65)⟩,⟨(R Z915 u90 90),(R (R Z4852 u102 102) u112 112),Z7608,(R Z915 u90 90)⟩,⟨(R (R Z1839 u40 40) u52 52),(R (R Z5445 u100 100) u107 107),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R u121 Z3059 121),(R Z6513 u40 40),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4314,(R Z7248 u28 28),(R u71 Z331 71)⟩,⟨(R u7 Z1137 7),(R (R Z4983 u78 78) u109 109),(R Z7740 u28 28),(R u7 Z1137 7)⟩,⟨Z2210,(R (R Z5559 u109 109) u112 112),Z2210,Z2210⟩,⟨Z3424,Z6787,Z3424,Z3424⟩⟩,⟨⟨Z555,(R Z4498 u100 100),Z7369,Z555⟩,⟨Z1376,(R Z5235 u100 100),(R (R Z7848 u40 40) u52 52),Z1376⟩,⟨(R (R Z2581 u52 52) u54 54),(R (R Z5674 u100 100) u107 107),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3614,(R Z6879 u52 52),Z3614,Z3614⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4743 u78 78) u109 109),Z7494,(R u7 Z725 7)⟩,⟨Z1598,(R Z5346 u90 90),Z1598,Z1598⟩,⟨(R u56 Z2829 56),(R (R Z5822 u109 109) u112 112),(R u56 Z2829 56),(R u56 Z2829 56)⟩,⟨Z3837,(R Z7017 u40 40),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z4091 u78 78) u109 109),Z7160,(R u20 Z161 20)⟩,⟨(R u20 Z973 20),(R Z4882 u109 109),(R Z7632 u52 52),(R u20 Z973 20)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5474 u107 107) u112 112),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6685 u40 40),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z367 71),Z4350,(R Z7273 u40 40),(R u71 Z367 71)⟩,⟨(R u71 Z1175 71),(R (R (R Z5005 u78 78) u102 102) u112 112),(R (R (R Z7761 u28 28) u40 40) u52 52),(R u71 Z1175 71)⟩,⟨(R (R (R Z2293 u100 100) u107 107) u112 112),Z5583,(R (R (R Z2293 u100 100) u107 107) u112 112),(R (R (R Z2293 u100 100) u107 107) u112 112)⟩,⟨Z3454,Z6806,Z3454,Z3454⟩⟩,⟨⟨Z581,(R Z4603 u107 107),Z7404,Z581⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5279 u107 107),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R Z2634 u52 52),(R Z5693 u100 100),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3671,Z6906,Z3671,Z3671⟩⟩,⟨⟨Z771,(R Z4786 u90 90),Z7518,Z771⟩,⟨Z1640,(R (R (R Z5366 u90 90) u102 102) u112 112),Z1640,Z1640⟩,⟨(R Z2875 u120 120),(R Z5846 u112 112),(R Z2875 u120 120),(R Z2875 u120 120)⟩,⟨Z3876,Z7044,Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3988 u90 90),Z7073,(R u65 Z21 65)⟩,⟨(R u1 Z814 1),(R Z4815 u102 102),(R Z7566 u52 52),(R u1 Z814 1)⟩,⟨Z1713,(R (R Z5399 u90 90) u112 112),Z1713,Z1713⟩,⟨(R u57 Z2947 57),(R Z6083 u40 40),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z265,(R Z4223 u109 109),Z7196,Z265⟩,⟨Z1067,(R Z4935 u78 78),Z7698,Z1067⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),Z5498,(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨Z3319,Z6744,Z3319,Z3319⟩⟩,⟨⟨Z440,Z4408,Z7295,Z440⟩,⟨(R u57 Z1244 57),(R (R Z5040 u78 78) u112 112),Z7791,(R u57 Z1244 57)⟩,⟨(R (R (R Z2448 u107 107) u109 109) u112 112),(R Z5621 u107 107),(R (R (R Z2448 u107 107) u109 109) u112 112),(R (R (R Z2448 u107 107) u109 109) u112 112)⟩,⟨Z3527,(R Z6841 u28 28),Z3527,Z3527⟩⟩,⟨⟨Z615,(R Z4647 u109 109),(R Z7447 u28 28),Z615⟩,⟨Z1553,Z5312,Z1553,Z1553⟩,⟨Z2661,(R Z5741 u102 102),Z2661,Z2661⟩,⟨Z3762,Z6938,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4019 u109 109),Z7101,(R u1 Z39 1)⟩,⟨Z864,Z4837,(R Z7593 u28 28),Z864⟩,⟨Z1788,Z5425,Z1788,Z1788⟩,⟨(R u57 Z3022 57),Z6405,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4280 u90 90) u107 107),Z7224,(R u71 Z318 71)⟩,⟨Z1103,(R Z4960 u78 78),(R Z7721 u52 52),Z1103⟩,⟨(R u106 Z2171 106),(R (R Z5525 u100 100) u112 112),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3376,(R Z6762 u52 52),Z3376,Z3376⟩⟩,⟨⟨Z525,Z4463,Z7326,Z525⟩,⟨Z1358,(R Z5202 u90 90),(R Z7828 u52 52),Z1358⟩,⟨(R u57 Z2524 57),Z5645,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3579,Z6866,Z3579,Z3579⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4713,(R Z7477 u52 52),(R (R Z677 u30 30) u46 46)⟩,⟨Z1579,(R (R Z5332 u90 90) u109 109),Z1579,Z1579⟩,⟨(R Z2744 u54 54),(R Z5805 u107 107),(R Z2744 u54 54),(R Z2744 u54 54)⟩,⟨Z3805,(R Z6982 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4063 u78 78),(R (R Z7135 u28 28) u52 52),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z924 20),(R (R Z4868 u107 107) u109 109),Z7615,(R u20 Z924 20)⟩,⟨Z1873,(R Z5449 u100 100),Z1873,Z1873⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6529,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4322 u100 100),(R Z7253 u28 28),(R u7 Z335 7)⟩,⟨(R u7 Z1145 7),(R Z4989 u78 78),(R (R Z7746 u28 28) u52 52),(R u7 Z1145 7)⟩,⟨Z2247,(R Z5565 u109 109),Z2247,Z2247⟩,⟨Z3430,(R Z6791 u52 52),Z3430,Z3430⟩⟩,⟨⟨Z564,(R Z4510 u100 100),(R Z7383 u40 40),Z564⟩,⟨Z1384,Z5241,Z1384,Z1384⟩,⟨Z2589,(R (R Z5679 u100 100) u107 107),Z2589,Z2589⟩,⟨Z3618,Z6887,Z3618,Z3618⟩⟩,⟨⟨(R u71 Z740 71),(R Z4747 u78 78),(R Z7499 u52 52),(R u71 Z740 71)⟩,⟨Z1603,(R Z5351 u90 90),Z1603,Z1603⟩,⟨Z2836,(R Z5827 u109 109),Z2836,Z2836⟩,⟨Z3858,(R Z7027 u40 40),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4096 u78 78) u112 112),(R Z7166 u40 40),(R (R Z190 u84 84) u100 100)⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),(R Z4887 u112 112),(R Z7649 u28 28),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨(R u7 Z1992 7),(R Z5479 u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),Z6716,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64)⟩⟩,⟨⟨Z386,Z4362,Z7277,Z386⟩,⟨(R u56 (R u20 Z1195 20) 56),(R (R Z5010 u78 78) u102 102),(R Z7765 u28 28),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R Z2318 u46 46),(R (R Z5590 u100 100) u109 109),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3469,Z6811,Z3469,Z3469⟩⟩,⟨⟨Z587,(R Z4615 u107 107),(R Z7409 u52 52),Z587⟩,⟨Z1447,(R (R Z5285 u109 109) u112 112),Z1447,Z1447⟩,⟨Z2642,(R Z5700 u100 100),Z2642,Z2642⟩,⟨Z3716,Z6919,Z3716,Z3716⟩⟩,⟨⟨Z775,(R (R Z4791 u90 90) u109 109),(R (R Z7526 u28 28) u40 40),Z775⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z5372 u90 90) u102 102),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),Z5853,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩,⟨Z3880,Z7050,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3994,(R Z7077 u40 40),(R u65 Z26 65)⟩,⟨(R u1 Z827 1),Z4820,Z7577,(R u1 Z827 1)⟩,⟨(R Z1738 u42 42),(R Z5406 u90 90),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u121 Z2957 121),Z6245,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z270,(R Z4254 u90 90),(R Z7200 u52 52),Z270⟩,⟨Z1074,(R (R (R Z4941 u78 78) u90 90) u102 102),Z7705,Z1074⟩,⟨(R (R (R (R Z2082 u100 100) u102 102) u112 112) u120 120),Z5505,(R (R (R (R Z2082 u100 100) u102 102) u112 112) u120 120),(R (R (R (R Z2082 u100 100) u102 102) u112 112) u120 120)⟩,⟨Z3335,Z6749,Z3335,Z3335⟩⟩,⟨⟨Z461,Z4420,Z7300,Z461⟩,⟨(R u121 Z1276 121),(R Z5049 u78 78),(R Z7803 u40 40),(R u121 Z1276 121)⟩,⟨(R (R Z2452 u107 107) u112 112),(R Z5626 u109 109),(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩,⟨Z3533,(R Z6845 u28 28),Z3533,Z3533⟩⟩,⟨⟨Z623,(R Z4655 u112 112),Z7454,Z623⟩,⟨Z1559,(R (R Z5318 u90 90) u107 107),Z1559,Z1559⟩,⟨Z2665,(R Z5752 u102 102),Z2665,Z2665⟩,⟨Z3776,Z6942,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4024 u112 112),(R Z7105 u52 52),(R u1 Z43 1)⟩,⟨(R u20 Z879 20),(R (R Z4842 u100 100) u112 112),Z7598,(R u20 Z879 20)⟩,⟨(R Z1814 u100 100),(R Z5434 u107 107),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u57 Z3032 57),(R Z6431 u40 40),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4285 u90 90) u112 112),Z7232,(R u71 Z322 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z4965 u78 78),(R (R Z7725 u40 40) u52 52),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u110 (R u106 Z2180 106) 110),(R (R Z5534 u102 102) u109 109),(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,⟨Z3385,Z6773,Z3385,Z3385⟩⟩,⟨⟨(R Z544 u107 107),(R (R Z4478 u100 100) u107 107),(R Z7333 u28 28),(R Z544 u107 107)⟩,⟨(R Z1365 u28 28),(R Z5210 u100 100),(R Z7833 u40 40),(R Z1365 u28 28)⟩,⟨(R u121 Z2541 121),(R (R (R Z5654 u100 100) u102 102) u107 107),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3594,Z6871,Z3594,Z3594⟩⟩,⟨⟨(R u7 Z710 7),Z4730,(R (R Z7481 u40 40) u52 52),(R u7 Z710 7)⟩,⟨Z1585,(R Z5336 u90 90),Z1585,Z1585⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z5810 u107 107),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨Z3826,Z6988,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4070 u78 78),(R Z7147 u40 40),(R u71 (R u65 Z115 65) 71)⟩,⟨Z958,(R Z4872 u107 107),Z7620,Z958⟩,⟨Z1909,(R (R Z5456 u102 102) u109 109),Z1909,Z1909⟩,⟨Z3106,(R Z6565 u28 28),Z3106,Z3106⟩⟩,⟨⟨(R u7 Z340 7),(R Z4336 u107 107),Z7258,(R u7 Z340 7)⟩,⟨(R u71 Z1161 71),(R (R (R Z4994 u78 78) u100 100) u109 109),(R (R Z7752 u28 28) u52 52),(R u71 Z1161 71)⟩,⟨Z2251,(R Z5570 u112 112),Z2251,Z2251⟩,⟨Z3437,(R Z6796 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R Z572 u28 28),(R Z4548 u102 102),Z7387,(R Z572 u28 28)⟩,⟨Z1390,(R (R Z5247 u100 100) u102 102),Z1390,Z1390⟩,⟨(R (R Z2607 u118 118) u122 122),(R (R Z5683 u100 100) u109 109),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,⟨Z3642,Z6894,Z3642,Z3642⟩⟩,⟨⟨(R u71 Z748 71),Z4771,Z7506,(R u71 Z748 71)⟩,⟨Z1614,(R (R (R Z5356 u90 90) u100 100) u112 112),Z1614,Z1614⟩,⟨Z2864,(R Z5833 u109 109),Z2864,Z2864⟩,⟨Z3862,(R Z7032 u52 52),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4108 u78 78),Z7173,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1025,Z4893,(R Z7673 u40 40),Z1025⟩,⟨(R u7 Z1997 7),(R Z5483 u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3233 u64 64),Z6725,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4370,Z7282,(R u1 Z398 1)⟩,⟨(R u56 Z1202 56),(R (R Z5024 u78 78) u107 107),(R Z7771 u40 40),(R u56 Z1202 56)⟩,⟨Z2401,(R Z5594 u100 100),Z2401,Z2401⟩,⟨Z3501,Z6815,Z3501,Z3501⟩⟩,⟨⟨Z591,(R Z4620 u107 107),Z7420,Z591⟩,⟨(R Z1470 u30 30),(R Z5290 u109 109),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2646,(R Z5707 u100 100),Z2646,Z2646⟩,⟨Z3733,Z6923,Z3733,Z3733⟩⟩,⟨⟨Z780,(R Z4795 u90 90),Z7533,Z780⟩,⟨(R u1 Z1663 1),(R (R Z5385 u90 90) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2933 57),Z5859,(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨Z3884,Z7056,Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3999,Z7082,(R u65 Z30 65)⟩,⟨(R u65 Z845 65),Z4825,Z7584,(R u65 Z845 65)⟩,⟨Z1765,(R Z5411 u90 90),Z1765,Z1765⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6305,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R Z4262 u90 90),Z7209,(R (R Z297 u78 78) u102 102)⟩,⟨Z1079,(R (R Z4946 u78 78) u90 90),Z7712,Z1079⟩,⟨(R u57 Z2100 57),(R Z5513 u109 109),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3351,Z6753,Z3351,Z3351⟩⟩,⟨⟨Z493,(R Z4434 u107 107),Z7307,Z493⟩,⟨(R Z1282 u90 90),(R Z5193 u90 90),(R Z7811 u40 40),(R Z1282 u90 90)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5631 u109 109),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3566,Z6852,Z3566,Z3566⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4671 u112 112),(R Z7463 u40 40),(R (R Z650 u78 78) u109 109)⟩,⟨Z1564,(R Z5322 u90 90),Z1564,Z1564⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R Z5792 u107 107) u109 109),(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,⟨Z3783,Z6953,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4042,Z7121,(R u65 Z65 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4847 u100 100),(R Z7603 u52 52),(R (R Z911 u84 84) u90 90)⟩,⟨Z1820,Z5438,Z1820,Z1820⟩,⟨(R u121 Z3046 121),(R Z6495 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4296 u90 90),(R Z7243 u40 40),(R u71 Z327 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z4972 u78 78) u112 112),(R (R Z7736 u28 28) u40 40),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2196,(R Z5553 u107 107),Z2196,Z2196⟩,⟨Z3413,Z6781,Z3413,Z3413⟩⟩,⟨⟨Z548,(R (R Z4486 u100 100) u112 112),(R (R Z7357 u28 28) u40 40),Z548⟩,⟨Z1372,Z5216,(R (R Z7844 u40 40) u52 52),Z1372⟩,⟨(R u121 Z2548 121),(R (R Z5661 u100 100) u102 102),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3609,(R Z6875 u40 40),Z3609,Z3609⟩⟩,⟨⟨(R u7 Z719 7),(R Z4737 u78 78),(R Z7486 u52 52),(R u7 Z719 7)⟩,⟨Z1590,(R (R Z5341 u90 90) u102 102),Z1590,Z1590⟩,⟨Z2825,(R (R Z5817 u109 109) u112 112),Z2825,Z2825⟩,⟨Z3830,(R Z6998 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4079 u78 78) u102 102),Z7155,Z141⟩,⟨(R Z967 u84 84),(R Z4877 u109 109),(R (R Z7625 u40 40) u52 52),(R Z967 u84 84)⟩,⟨Z1931,(R Z5460 u102 102),Z1931,Z1931⟩,⟨(R (R Z3119 u122 122) u128 128),(R Z6675 u40 40),(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4342 u112 112),Z7262,(R u71 Z363 71)⟩,⟨(R u71 Z1169 71),(R (R Z5000 u78 78) u100 100),(R (R Z7757 u28 28) u52 52),(R u71 Z1169 71)⟩,⟨Z2261,Z5576,Z2261,Z2261⟩,⟨Z3445,(R Z6801 u40 40),Z3445,Z3445⟩⟩,⟨⟨Z577,(R (R Z4595 u107 107) u112 112),(R Z7393 u52 52),Z577⟩,⟨Z1426,(R Z5256 u100 100),Z1426,Z1426⟩,⟨(R (R Z2612 u118 118) u122 122),(R (R Z5688 u100 100) u112 112),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,⟨Z3651,Z6901,Z3651,Z3651⟩⟩,⟨⟨Z758,Z4779,Z7513,Z758⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5361 u90 90) u100 100),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2869,(R Z5841 u112 112),Z2869,Z2869⟩,⟨Z3868,Z7040,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4118 u78 78),Z7182,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1046,Z4899,(R Z7688 u28 28),Z1046⟩,⟨(R u71 Z2013 71),(R Z5488 u112 112),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3255,Z6733,Z3255,Z3255⟩⟩,⟨⟨(R u65 Z418 65),(R Z4387 u107 107),(R Z7286 u40 40),(R u65 Z418 65)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5030 u78 78) u109 109),Z7779,(R (R Z1230 u84 84) u120 120)⟩,⟨Z2406,(R (R Z5600 u102 102) u109 109),Z2406,Z2406⟩,⟨Z3510,Z6823,Z3510,Z3510⟩⟩,⟨⟨Z595,(R Z4627 u109 109),Z7428,Z595⟩,⟨Z1485,(R Z5296 u112 112),Z1485,Z1485⟩,⟨Z2651,(R (R (R Z5725 u102 102) u109 109) u112 112),Z2651,Z2651⟩,⟨Z3739,(R Z6927 u40 40),Z3739,Z3739⟩⟩,⟨⟨Z801,(R Z4801 u100 100),Z7549,Z801⟩,⟨(R u65 Z1694 65),(R (R (R Z5390 u90 90) u109 109) u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2938 57),Z5868,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨(R Z3942 u109 109),Z7062,(R Z3942 u109 109),(R Z3942 u109 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3982,Z7070,(R u1 Z18 1)⟩,⟨(R Z809 u112 112),Z4811,(R (R Z7559 u40 40) u52 52),(R Z809 u112 112)⟩,⟨(R u65 Z1703 65),(R (R Z5396 u90 90) u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2944 57),Z6057,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z261,Z4200,Z7190,Z261⟩,⟨Z1054,(R (R Z4929 u78 78) u109 109),(R Z7693 u28 28),Z1054⟩,⟨(R u71 Z2022 71),Z5494,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3261 u125 125) u128 128),Z6739,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),Z4400,(R Z7292 u52 52),(R u65 Z428 65)⟩,⟨Z1235,(R (R Z5036 u78 78) u112 112),(R Z7787 u40 40),Z1235⟩,⟨Z2415,(R (R Z5618 u107 107) u112 112),Z2415,Z2415⟩,⟨Z3521,Z6835,Z3521,Z3521⟩⟩,⟨⟨Z605,(R Z4643 u109 109),Z7440,Z605⟩,⟨(R (R Z1497 u94 94) u125 125),Z5306,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2658,(R (R Z5731 u102 102) u109 109),Z2658,Z2658⟩,⟨Z3759,Z6934,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z35,(R Z4015 u107 107),Z7091,Z35⟩,⟨(R u65 Z854 65),Z4832,(R Z7590 u28 28),(R u65 Z854 65)⟩,⟨Z1777,(R Z5422 u107 107),Z1777,Z1777⟩,⟨(R u57 Z3019 57),(R Z6363 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4277 u90 90) u107 107),Z7218,(R u7 Z314 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z4957 u78 78) u107 107),(R Z7718 u40 40),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u106 Z2166 106),(R (R Z5521 u100 100) u102 102),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3372,(R Z6759 u40 40),Z3372,Z3372⟩⟩,⟨⟨Z519,(R Z4443 u112 112),Z7316,Z519⟩,⟨Z1341,(R (R Z5199 u90 90) u107 107),(R (R Z7825 u40 40) u52 52),Z1341⟩,⟨(R u57 Z2509 57),(R Z5637 u112 112),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3574,Z6863,Z3574,Z3574⟩⟩,⟨⟨Z663,Z4703,Z7473,Z663⟩,⟨Z1574,(R (R Z5328 u90 90) u100 100),Z1574,Z1574⟩,⟨(R Z2740 u54 54),(R (R Z5800 u107 107) u112 112),(R Z2740 u54 54),(R Z2740 u54 54)⟩,⟨Z3792,(R Z6972 u28 28),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4059 u78 78) u90 90),(R (R Z7132 u28 28) u40 40),(R u65 Z70 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4853 u102 102),Z7612,(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z1843 u40 40) u52 52),(R (R Z5446 u100 100) u109 109),(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨(R Z3069 u107 107),(R Z6515 u40 40),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u71 Z332 71),Z4315,(R Z7250 u28 28),(R u71 Z332 71)⟩,⟨(R u7 Z1139 7),(R (R Z4984 u78 78) u112 112),(R Z7741 u28 28),(R u7 Z1139 7)⟩,⟨Z2212,(R Z5560 u109 109),Z2212,Z2212⟩,⟨Z3425,(R Z6788 u40 40),Z3425,Z3425⟩⟩,⟨⟨Z557,(R Z4500 u100 100),Z7371,Z557⟩,⟨Z1377,(R Z5238 u107 107),(R Z7849 u52 52),Z1377⟩,⟨(R (R Z2582 u52 52) u54 54),(R (R Z5675 u100 100) u107 107),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3615,Z6882,Z3615,Z3615⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4744 u78 78) u112 112),Z7495,(R u71 Z733 71)⟩,⟨Z1600,(R Z5347 u90 90),Z1600,Z1600⟩,⟨(R u56 Z2830 56),(R Z5823 u109 109),(R u56 Z2830 56),(R u56 Z2830 56)⟩,⟨Z3839,Z7021,Z3839,Z3839⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4092 u78 78) u109 109),Z7162,Z163⟩,⟨(R u20 Z976 20),(R Z4883 u112 112),Z7637,(R u20 Z976 20)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z5475 u107 107),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6705,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z368 71),Z4352,Z7274,(R u71 Z368 71)⟩,⟨Z1182,(R (R Z5006 u78 78) u102 102),(R (R Z7762 u28 28) u40 40),Z1182⟩,⟨Z2308,Z5586,Z2308,Z2308⟩,⟨Z3455,Z6807,Z3455,Z3455⟩⟩,⟨⟨Z583,(R Z4604 u107 107),Z7405,Z583⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5280 u107 107),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2635 u52 52),(R Z5696 u100 100),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3672,Z6911,Z3672,Z3672⟩⟩,⟨⟨Z772,(R (R Z4787 u90 90) u100 100),(R Z7520 u52 52),Z772⟩,⟨Z1649,(R (R Z5368 u90 90) u102 102),Z1649,Z1649⟩,⟨(R Z2876 u120 120),(R Z5848 u112 112),(R Z2876 u120 120),(R Z2876 u120 120)⟩,⟨Z3877,Z7047,Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3990,Z7074,(R u65 Z22 65)⟩,⟨(R u1 Z817 1),(R Z4817 u107 107),Z7567,(R u1 Z817 1)⟩,⟨Z1718,(R (R Z5401 u90 90) u112 112),Z1718,Z1718⟩,⟨(R u57 Z2948 57),Z6089,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z266,(R Z4224 u109 109),(R Z7197 u40 40),Z266⟩,⟨Z1070,(R (R Z4937 u78 78) u90 90),Z7699,Z1070⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),Z5501,(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,⟨Z3321,Z6745,Z3321,Z3321⟩⟩,⟨⟨Z446,Z4414,(R Z7297 u28 28),Z446⟩,⟨(R u57 Z1245 57),(R (R Z5041 u78 78) u112 112),(R Z7792 u52 52),(R u57 Z1245 57)⟩,⟨(R (R (R Z2449 u107 107) u109 109) u112 112),(R Z5623 u107 107),(R (R (R Z2449 u107 107) u109 109) u112 112),(R (R (R Z2449 u107 107) u109 109) u112 112)⟩,⟨Z3528,(R Z6842 u28 28),Z3528,Z3528⟩⟩,⟨⟨Z618,(R Z4648 u109 109),(R (R Z7448 u28 28) u40 40),Z618⟩,⟨Z1554,(R Z5313 u90 90),Z1554,Z1554⟩,⟨Z2662,(R Z5742 u102 102),Z2662,Z2662⟩,⟨Z3763,Z6939,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4020 u109 109),(R Z7102 u40 40),(R u1 Z40 1)⟩,⟨(R u20 Z875 20),(R (R Z4838 u100 100) u102 102),(R Z7594 u28 28),(R u20 Z875 20)⟩,⟨Z1790,Z5426,Z1790,Z1790⟩,⟨(R u57 Z3029 57),Z6425,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4282 u90 90) u109 109),(R Z7225 u52 52),(R u71 Z319 71)⟩,⟨Z1105,(R Z4961 u78 78),Z7722,Z1105⟩,⟨(R u110 (R u106 Z2173 106) 110),(R Z5527 u100 100),(R u110 (R u106 Z2173 106) 110),(R u110 (R u106 Z2173 106) 110)⟩,⟨Z3378,Z6764,Z3378,Z3378⟩⟩,⟨⟨Z540,Z4464,(R Z7330 u52 52),Z540⟩,⟨Z1360,(R Z5203 u90 90),Z7829,Z1360⟩,⟨(R u57 Z2525 57),Z5646,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3589,(R Z6867 u52 52),Z3589,Z3589⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4714,Z7478,(R (R Z678 u30 30) u46 46)⟩,⟨Z1580,(R (R Z5333 u90 90) u112 112),Z1580,Z1580⟩,⟨Z2758,(R Z5806 u107 107),Z2758,Z2758⟩,⟨Z3806,Z6983,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4064 u78 78),Z7139,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z926 20),(R (R Z4869 u107 107) u112 112),(R Z7616 u52 52),(R u20 Z926 20)⟩,⟨Z1876,(R Z5450 u100 100),Z1876,Z1876⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z6549 u28 28) u40 40),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4328 u102 102),(R Z7254 u28 28),(R u7 Z336 7)⟩,⟨(R u7 Z1146 7),(R Z4990 u78 78),(R (R Z7749 u28 28) u40 40),(R u7 Z1146 7)⟩,⟨Z2248,(R Z5566 u112 112),Z2248,Z2248⟩,⟨Z3433,Z6793,Z3433,Z3433⟩⟩,⟨⟨(R Z569 u28 28),(R Z4535 u102 102),Z7384,(R Z569 u28 28)⟩,⟨Z1386,Z5243,Z1386,Z1386⟩,⟨Z2590,(R (R (R Z5680 u100 100) u109 109) u112 112),Z2590,Z2590⟩,⟨Z3619,Z6888,Z3619,Z3619⟩⟩,⟨⟨(R u71 Z742 71),(R Z4749 u78 78),Z7501,(R u71 Z742 71)⟩,⟨Z1604,(R (R (R Z5352 u90 90) u100 100) u102 102),Z1604,Z1604⟩,⟨Z2842,(R Z5828 u109 109),Z2842,Z2842⟩,⟨Z3859,(R Z7028 u40 40),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R Z4100 u78 78),Z7167,(R (R Z191 u84 84) u100 100)⟩,⟨(R (R (R u20 Z995 20) u28 28) u52 52),(R Z4888 u112 112),(R (R Z7650 u28 28) u52 52),(R (R (R u20 Z995 20) u28 28) u52 52)⟩,⟨(R u7 Z1993 7),(R Z5480 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3211,Z6717,Z3211,Z3211⟩⟩,⟨⟨Z387,Z4364,(R Z7278 u40 40),Z387⟩,⟨(R u56 Z1197 56),(R (R (R Z5021 u78 78) u107 107) u109 109),(R (R Z7766 u28 28) u52 52),(R u56 Z1197 56)⟩,⟨(R Z2319 u46 46),(R (R Z5591 u100 100) u112 112),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3470,Z6812,Z3470,Z3470⟩⟩,⟨⟨Z588,(R Z4616 u107 107),Z7412,Z588⟩,⟨Z1461,(R Z5286 u109 109),Z1461,Z1461⟩,⟨Z2643,(R Z5701 u100 100),Z2643,Z2643⟩,⟨Z3718,Z6920,Z3718,Z3718⟩⟩,⟨⟨Z777,(R (R Z4792 u90 90) u112 112),(R Z7528 u28 28),Z777⟩,⟨(R Z1657 u128 128),(R (R (R Z5382 u90 90) u107 107) u109 109),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64),Z5855,(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64),(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64)⟩,⟨Z3881,(R Z7051 u52 52),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3995,Z7078,(R u65 Z27 65)⟩,⟨(R u1 Z830 1),Z4821,(R Z7578 u28 28),(R u1 Z830 1)⟩,⟨(R u106 Z1746 106),(R Z5407 u90 90),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u121 Z2961 121),(R Z6255 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z285,(R Z4256 u90 90),Z7202,Z285⟩,⟨Z1075,(R (R (R Z4943 u78 78) u90 90) u107 107),Z7706,Z1075⟩,⟨Z2083,Z5508,Z2083,Z2083⟩,⟨Z3337,Z6750,Z3337,Z3337⟩⟩,⟨⟨(R Z462 u42 42),(R Z4422 u100 100),Z7301,(R Z462 u42 42)⟩,⟨(R u121 Z1277 121),(R Z5050 u78 78),(R Z7808 u40 40),(R u121 Z1277 121)⟩,⟨(R (R Z2453 u107 107) u109 109),(R Z5627 u109 109),(R (R Z2453 u107 107) u109 109),(R (R Z2453 u107 107) u109 109)⟩,⟨Z3534,(R (R Z6846 u28 28) u52 52),Z3534,Z3534⟩⟩,⟨⟨Z625,(R Z4665 u112 112),Z7455,Z625⟩,⟨Z1560,(R (R Z5319 u90 90) u109 109),Z1560,Z1560⟩,⟨Z2694,(R (R (R Z5789 u107 107) u109 109) u112 112),Z2694,Z2694⟩,⟨Z3778,Z6947,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4027,Z7106,(R u65 Z62 65)⟩,⟨Z882,(R Z4843 u100 100),Z7599,Z882⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5435 u109 109),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u57 Z3033 57),Z6445,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4288 u90 90) u112 112),(R Z7238 u28 28),(R u71 Z324 71)⟩,⟨(R Z1125 u118 118),(R (R Z4967 u78 78) u100 100),Z7727,(R Z1125 u118 118)⟩,⟨(R (R u106 Z2186 106) u122 122),(R (R Z5535 u102 102) u112 112),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3386,(R Z6774 u40 40),Z3386,Z3386⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4480 u100 100) u107 107),Z7337,(R Z545 u107 107)⟩,⟨Z1368,(R Z5213 u107 107),(R (R Z7835 u40 40) u52 52),Z1368⟩,⟨(R u121 Z2542 121),(R (R (R Z5655 u100 100) u102 102) u109 109),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3595,(R Z6872 u52 52),Z3595,Z3595⟩⟩,⟨⟨(R u7 Z713 7),(R Z4734 u78 78),(R Z7482 u40 40),(R u7 Z713 7)⟩,⟨Z1586,(R Z5338 u90 90),Z1586,Z1586⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z5812 u107 107),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨Z3827,(R Z6990 u52 52),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4071 u78 78),Z7152,(R u71 (R u65 Z125 65) 71)⟩,⟨Z961,(R Z4874 u107 107),(R Z7621 u52 52),Z961⟩,⟨(R (R Z1919 u102 102) u109 109),(R (R Z5457 u102 102) u112 112),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨Z3107,Z6589,Z3107,Z3107⟩⟩,⟨⟨(R u7 Z342 7),(R Z4338 u109 109),Z7259,(R u7 Z342 7)⟩,⟨(R u71 Z1163 71),(R (R (R Z4995 u78 78) u100 100) u112 112),(R (R Z7754 u28 28) u40 40),(R u71 Z1163 71)⟩,⟨Z2252,(R Z5571 u112 112),Z2252,Z2252⟩,⟨Z3439,Z6798,Z3439,Z3439⟩⟩,⟨⟨Z573,(R (R Z4591 u107 107) u109 109),(R Z7389 u40 40),Z573⟩,⟨Z1391,(R (R Z5249 u100 100) u107 107),Z1391,Z1391⟩,⟨(R (R Z2608 u118 118) u122 122),(R (R Z5685 u100 100) u109 109),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3644,Z6895,Z3644,Z3644⟩⟩,⟨⟨(R u71 Z749 71),(R Z4772 u100 100),(R Z7507 u40 40),(R u71 Z749 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5357 u90 90) u100 100),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2865,(R Z5834 u109 109),Z2865,Z2865⟩,⟨Z3863,Z7037,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4114 u78 78),Z7174,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1028,Z4894,Z7674,Z1028⟩,⟨(R u71 Z2007 71),(R Z5484 u109 109),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z3234 u64 64),(R Z6726 u40 40),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4374 u100 100),(R Z7283 u40 40),(R u1 Z401 1)⟩,⟨Z1210,(R (R Z5027 u78 78) u107 107),Z7776,Z1210⟩,⟨Z2402,(R Z5596 u100 100),Z2402,Z2402⟩,⟨Z3503,(R Z6816 u52 52),Z3503,Z3503⟩⟩,⟨⟨Z592,(R (R Z4621 u109 109) u112 112),(R Z7421 u52 52),Z592⟩,⟨(R Z1471 u30 30),(R Z5291 u109 109),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2647,(R (R (R Z5718 u102 102) u107 107) u112 112),Z2647,Z2647⟩,⟨Z3735,Z6924,Z3735,Z3735⟩⟩,⟨⟨Z782,(R Z4797 u90 90),Z7543,Z782⟩,⟨(R u1 Z1672 1),(R (R Z5386 u90 90) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2935 57),Z5862,(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z3885,Z7059,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4002 u100 100),Z7084,(R u65 Z31 65)⟩,⟨(R u65 Z847 65),(R Z4826 u100 100),Z7585,(R u65 Z847 65)⟩,⟨Z1766,(R Z5413 u90 90),Z1766,Z1766⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6307,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R Z4263 u90 90),Z7211,(R (R Z298 u78 78) u102 102)⟩,⟨Z1082,(R (R Z4950 u78 78) u90 90),(R Z7713 u40 40),Z1082⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5514 u112 112),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3352,(R Z6754 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z503,(R Z4435 u107 107),Z7308,Z503⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5194 u90 90),(R Z7813 u52 52),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),(R Z5632 u112 112),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3568,Z6853,Z3568,Z3568⟩⟩,⟨⟨(R Z651 u109 109),(R Z4672 u112 112),(R Z7469 u40 40),(R Z651 u109 109)⟩,⟨Z1565,(R Z5323 u90 90),Z1565,Z1565⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R Z5794 u107 107) u109 109),(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩,⟨Z3784,(R Z6954 u40 40),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4046,Z7122,(R u65 Z66 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4848 u100 100),Z7604,(R (R Z912 u84 84) u90 90)⟩,⟨Z1822,Z5439,Z1822,Z1822⟩,⟨(R u121 Z3048 121),Z6505,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4306 u90 90),Z7244,(R u71 Z328 71)⟩,⟨Z1129,(R Z4973 u78 78),(R Z7737 u28 28),Z1129⟩,⟨Z2198,(R Z5554 u107 107),Z2198,Z2198⟩,⟨Z3415,Z6782,Z3415,Z3415⟩⟩,⟨⟨Z550,(R (R Z4488 u100 100) u112 112),(R Z7359 u28 28),Z550⟩,⟨Z1373,Z5220,(R Z7845 u40 40),Z1373⟩,⟨(R u121 Z2550 121),(R (R Z5662 u100 100) u102 102),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3610,(R (R Z6876 u40 40) u52 52),Z3610,Z3610⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4739 u78 78) u100 100),Z7489,(R u7 Z720 7)⟩,⟨Z1591,(R (R Z5343 u90 90) u107 107),Z1591,Z1591⟩,⟨(R u56 Z2826 56),(R (R Z5818 u109 109) u112 112),(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3831,(R (R Z6999 u28 28) u52 52),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),(R (R Z4080 u78 78) u102 102),(R Z7156 u52 52),(R u20 Z157 20)⟩,⟨(R Z968 u84 84),(R Z4878 u109 109),Z7627,(R Z968 u84 84)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z5462 u102 102),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R (R Z3120 u122 122) u128 128),(R Z6677 u40 40),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4343 u112 112),Z7266,(R u71 Z364 71)⟩,⟨(R u71 Z1171 71),(R (R Z5001 u78 78) u100 100),(R Z7758 u28 28),(R u71 Z1171 71)⟩,⟨Z2262,Z5579,Z2262,Z2262⟩,⟨Z3446,Z6802,Z3446,Z3446⟩⟩,⟨⟨Z578,(R (R Z4596 u107 107) u112 112),Z7398,Z578⟩,⟨Z1427,(R Z5257 u100 100),Z1427,Z1427⟩,⟨Z2613,(R (R Z5689 u100 100) u112 112),Z2613,Z2613⟩,⟨Z3654,Z6902,Z3654,Z3654⟩⟩,⟨⟨Z761,Z4782,Z7515,Z761⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5362 u90 90) u100 100),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2872 u120 120),(R Z5842 u112 112),(R Z2872 u120 120),(R Z2872 u120 120)⟩,⟨Z3873,Z7041,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4119 u78 78),(R Z7183 u40 40),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1047,Z4903,(R Z7689 u28 28),Z1047⟩,⟨(R u71 Z2016 71),(R Z5489 u112 112),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3257,Z6734,Z3257,Z3257⟩⟩,⟨⟨(R u65 Z421 65),(R Z4388 u107 107),Z7287,(R u65 Z421 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5031 u78 78) u109 109),(R Z7780 u52 52),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2407,(R (R Z5601 u102 102) u112 112),Z2407,Z2407⟩,⟨Z3512,(R Z6829 u28 28),Z3512,Z3512⟩⟩,⟨⟨Z596,(R Z4631 u109 109),Z7435,Z596⟩,⟨Z1487,Z5301,Z1487,Z1487⟩,⟨Z2652,(R (R Z5726 u102 102) u109 109),Z2652,Z2652⟩,⟨Z3741,Z6928,Z3741,Z3741⟩⟩,⟨⟨(R Z805 u78 78),(R Z4804 u107 107),(R Z7550 u52 52),(R Z805 u78 78)⟩,⟨(R u65 Z1695 65),(R (R Z5391 u90 90) u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2939 57),Z5871,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3966,(R Z7063 u40 40),Z3966,Z3966⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3985 u90 90),Z7071,(R u65 Z19 65)⟩,⟨(R (R Z810 u78 78) u112 112),Z4813,Z7561,(R (R Z810 u78 78) u112 112)⟩,⟨(R u65 Z1704 65),(R (R Z5397 u90 90) u112 112),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2945 57),Z6059,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z263,Z4203,(R Z7192 u28 28),Z263⟩,⟨Z1056,(R (R Z4930 u78 78) u112 112),(R (R Z7695 u28 28) u52 52),Z1056⟩,⟨(R u71 Z2023 71),Z5495,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z3263 u125 125),Z6742,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u65 Z430 65),Z4403,Z7293,(R u65 Z430 65)⟩,⟨(R u57 Z1239 57),(R (R Z5037 u78 78) u112 112),(R Z7788 u40 40),(R u57 Z1239 57)⟩,⟨Z2418,(R Z5619 u107 107),Z2418,Z2418⟩,⟨Z3522,(R Z6837 u52 52),Z3522,Z3522⟩⟩,⟨⟨Z606,(R Z4644 u109 109),(R Z7442 u52 52),Z606⟩,⟨(R (R Z1498 u94 94) u125 125),Z5308,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2659,(R (R Z5736 u102 102) u112 112),Z2659,Z2659⟩,⟨Z3760,(R Z6936 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4016 u107 107),Z7096,(R u1 Z36 1)⟩,⟨(R u65 Z856 65),Z4834,(R Z7591 u28 28),(R u65 Z856 65)⟩,⟨Z1782,(R Z5423 u109 109),Z1782,Z1782⟩,⟨(R u57 Z3020 57),(R Z6383 u40 40),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4278 u90 90) u107 107),Z7221,(R u7 Z316 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z4958 u78 78) u109 109),Z7719,(R (R Z1101 u30 30) u54 54)⟩,⟨(R u110 (R u106 Z2167 106) 110),(R (R Z5523 u100 100) u107 107),(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨Z3373,Z6760,Z3373,Z3373⟩⟩,⟨⟨Z520,Z4451,(R Z7322 u28 28),Z520⟩,⟨Z1353,(R (R Z5200 u90 90) u109 109),(R Z7826 u40 40),Z1353⟩,⟨(R u57 Z2512 57),Z5641,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3575,(R Z6864 u40 40),Z3575,Z3575⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4704,(R Z7474 u40 40),(R (R Z675 u30 30) u46 46)⟩,⟨Z1577,(R (R Z5329 u90 90) u102 102),Z1577,Z1577⟩,⟨(R Z2741 u54 54),(R (R Z5801 u107 107) u112 112),(R Z2741 u54 54),(R Z2741 u54 54)⟩,⟨Z3801,Z6976,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4060 u78 78) u90 90),(R Z7133 u28 28),(R u65 Z71 65)⟩,⟨Z917,(R Z4854 u102 102),(R Z7613 u40 40),Z917⟩,⟨(R (R Z1844 u40 40) u52 52),(R (R Z5447 u100 100) u112 112),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨Z3071,Z6517,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z333 71),Z4316,(R Z7251 u28 28),(R u71 Z333 71)⟩,⟨(R u7 Z1141 7),(R Z4985 u78 78),(R (R Z7743 u28 28) u40 40),(R u7 Z1141 7)⟩,⟨Z2214,(R Z5562 u109 109),Z2214,Z2214⟩,⟨Z3427,Z6789,Z3427,Z3427⟩⟩,⟨⟨Z559,(R Z4506 u100 100),Z7377,Z559⟩,⟨Z1378,(R Z5239 u109 109),Z7850,Z1378⟩,⟨(R Z2584 u52 52),(R (R Z5676 u100 100) u107 107),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3616,(R Z6883 u52 52),Z3616,Z3616⟩⟩,⟨⟨(R u71 Z736 71),(R Z4745 u78 78),(R Z7496 u40 40),(R u71 Z736 71)⟩,⟨Z1601,(R Z5348 u90 90),Z1601,Z1601⟩,⟨(R u56 Z2833 56),(R Z5824 u109 109),(R u56 Z2833 56),(R u56 Z2833 56)⟩,⟨Z3841,(R Z7022 u40 40),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4094 u78 78) u112 112),(R Z7163 u40 40),(R Z188 u84 84)⟩,⟨(R u20 Z982 20),(R Z4884 u112 112),Z7639,(R u20 Z982 20)⟩,⟨Z1977,(R Z5476 u107 107),Z1977,Z1977⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6713,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z369 71),Z4354,Z7275,(R u71 Z369 71)⟩,⟨(R u56 Z1191 56),(R (R Z5007 u78 78) u102 102),(R Z7763 u28 28),(R u56 Z1191 56)⟩,⟨Z2310,(R (R Z5587 u100 100) u102 102),Z2310,Z2310⟩,⟨Z3456,(R Z6808 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z584,(R Z4608 u107 107),Z7407,Z584⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5283 u107 107),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R Z2638 u52 52),(R Z5697 u100 100),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3675,(R Z6912 u40 40),Z3675,Z3675⟩⟩,⟨⟨Z773,(R (R Z4788 u90 90) u102 102),(R Z7524 u28 28),Z773⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5369 u90 90) u102 102),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2877,(R Z5849 u112 112),Z2877,Z2877⟩,⟨Z3878,(R Z7048 u40 40),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3991,Z7075,(R u65 Z23 65)⟩,⟨(R u1 Z823 1),(R Z4818 u109 109),Z7572,(R u1 Z823 1)⟩,⟨Z1724,(R (R Z5402 u90 90) u112 112),Z1724,Z1724⟩,⟨(R u121 Z2955 121),(R Z6195 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z267,(R Z4227 u112 112),Z7198,Z267⟩,⟨Z1072,(R (R Z4939 u78 78) u90 90),(R Z7700 u40 40),Z1072⟩,⟨(R (R (R Z2080 u102 102) u112 112) u120 120),Z5502,(R (R (R Z2080 u102 102) u112 112) u120 120),(R (R (R Z2080 u102 102) u112 112) u120 120)⟩,⟨Z3326,(R Z6746 u52 52),Z3326,Z3326⟩⟩,⟨⟨Z452,Z4416,Z7298,Z452⟩,⟨(R u57 Z1248 57),(R Z5045 u78 78),(R Z7796 u52 52),(R u57 Z1248 57)⟩,⟨(R (R (R Z2450 u107 107) u109 109) u112 112),(R Z5624 u107 107),(R (R (R Z2450 u107 107) u109 109) u112 112),(R (R (R Z2450 u107 107) u109 109) u112 112)⟩,⟨Z3530,(R (R Z6843 u28 28) u40 40),Z3530,Z3530⟩⟩,⟨⟨Z620,(R Z4650 u112 112),(R Z7449 u28 28),Z620⟩,⟨Z1557,(R (R Z5315 u90 90) u100 100),Z1557,Z1557⟩,⟨Z2663,(R Z5745 u102 102),Z2663,Z2663⟩,⟨Z3764,Z6940,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4022 u112 112),Z7103,(R u1 Z41 1)⟩,⟨(R u20 Z877 20),(R (R Z4840 u100 100) u107 107),(R (R Z7595 u28 28) u52 52),(R u20 Z877 20)⟩,⟨Z1803,Z5429,Z1803,Z1803⟩,⟨(R u57 Z3030 57),Z6427,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4283 u90 90) u109 109),Z7227,(R u71 Z320 71)⟩,⟨Z1108,(R Z4962 u78 78),(R Z7723 u40 40),Z1108⟩,⟨(R u110 (R u106 Z2175 106) 110),(R Z5530 u100 100),(R u110 (R u106 Z2175 106) 110),(R u110 (R u106 Z2175 106) 110)⟩,⟨Z3382,Z6766,Z3382,Z3382⟩⟩,⟨⟨(R Z541 u107 107),Z4466,Z7331,(R Z541 u107 107)⟩,⟨(R Z1363 u28 28),(R Z5206 u90 90),(R Z7830 u52 52),(R Z1363 u28 28)⟩,⟨(R u121 Z2535 121),Z5648,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3591,(R Z6869 u40 40),Z3591,Z3591⟩⟩,⟨⟨Z705,Z4716,(R Z7479 u40 40),Z705⟩,⟨Z1581,(R Z5334 u90 90),Z1581,Z1581⟩,⟨Z2761,(R Z5807 u107 107),Z2761,Z2761⟩,⟨Z3809,Z6985,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4067 u78 78),Z7141,(R u7 (R u1 Z100 1) 7)⟩,⟨Z943,(R Z4870 u107 107),(R Z7618 u40 40),Z943⟩,⟨Z1877,(R Z5452 u100 100),Z1877,Z1877⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z6551 u28 28) u40 40),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4334 u107 107),(R (R Z7255 u28 28) u52 52),(R u7 Z337 7)⟩,⟨(R u7 Z1149 7),(R (R (R Z4991 u78 78) u100 100) u102 102),(R Z7750 u28 28),(R u7 Z1149 7)⟩,⟨Z2249,(R Z5567 u112 112),Z2249,Z2249⟩,⟨Z3434,Z6794,Z3434,Z3434⟩⟩,⟨⟨(R Z570 u28 28),(R Z4539 u102 102),Z7385,(R Z570 u28 28)⟩,⟨Z1388,Z5245,Z1388,Z1388⟩,⟨Z2596,(R (R Z5681 u100 100) u109 109),Z2596,Z2596⟩,⟨Z3620,Z6889,Z3620,Z3620⟩⟩,⟨⟨(R u71 Z745 71),(R Z4750 u78 78),(R Z7502 u28 28),(R u71 Z745 71)⟩,⟨Z1605,(R (R (R Z5354 u90 90) u100 100) u107 107),Z1605,Z1605⟩,⟨Z2862,(R Z5830 u109 109),Z2862,Z2862⟩,⟨Z3860,(R (R Z7029 u40 40) u52 52),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),(R Z4103 u78 78),(R Z7168 u52 52),(R (R Z192 u84 84) u100 100)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),Z4890,Z7654,(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨(R u7 Z1995 7),(R (R Z5481 u109 109) u112 112),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3231,Z6719,Z3231,Z3231⟩⟩,⟨⟨(R u1 Z389 1),Z4366,Z7279,(R u1 Z389 1)⟩,⟨(R u20 Z1199 20),(R (R (R Z5022 u78 78) u107 107) u112 112),(R Z7767 u28 28),(R u20 Z1199 20)⟩,⟨(R Z2320 u46 46),(R Z5592 u100 100),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3471,(R Z6813 u40 40),Z3471,Z3471⟩⟩,⟨⟨Z589,(R Z4618 u107 107),Z7416,Z589⟩,⟨Z1464,(R Z5287 u109 109),Z1464,Z1464⟩,⟨Z2644,(R Z5703 u100 100),Z2644,Z2644⟩,⟨Z3719,Z6921,Z3719,Z3719⟩⟩,⟨⟨Z778,(R Z4793 u90 90),(R (R Z7529 u28 28) u52 52),Z778⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R (R Z5383 u90 90) u107 107) u112 112),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R (R u56 (R (R Z2903 u40 40) u52 52) 56) u64 64),Z5856,(R (R u56 (R (R Z2903 u40 40) u52 52) 56) u64 64),(R (R u56 (R (R Z2903 u40 40) u52 52) 56) u64 64)⟩,⟨Z3882,Z7054,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3996,Z7079,(R u65 Z28 65)⟩,⟨(R u65 Z840 65),Z4822,Z7581,(R u65 Z840 65)⟩,⟨(R u106 Z1758 106),(R Z5408 u90 90),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u121 Z2962 121),Z6281,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4258 u90 90),Z7203,(R Z294 u78 78)⟩,⟨Z1076,(R (R (R Z4944 u78 78) u90 90) u109 109),(R Z7707 u40 40),Z1076⟩,⟨(R u57 Z2095 57),(R Z5509 u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3339,Z6751,Z3339,Z3339⟩⟩,⟨⟨(R u106 Z470 106),(R Z4424 u100 100),(R Z7302 u40 40),(R u106 Z470 106)⟩,⟨(R u121 Z1279 121),(R Z5052 u78 78),(R Z7809 u40 40),(R u121 Z1279 121)⟩,⟨Z2461,(R Z5628 u109 109),Z2461,Z2461⟩,⟨Z3563,Z6850,Z3563,Z3563⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4666 u112 112),(R Z7456 u40 40),(R (R Z647 u78 78) u109 109)⟩,⟨Z1562,(R (R Z5320 u90 90) u112 112),Z1562,Z1562⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R Z5790 u107 107) u109 109),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3780,(R Z6949 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4030,Z7112,(R u65 Z63 65)⟩,⟨Z897,(R Z4844 u100 100),Z7601,Z897⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5436 u112 112),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u57 Z3034 57),(R Z6455 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4291 u90 90),Z7241,(R u71 Z325 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z4968 u78 78) u102 102),(R Z7732 u52 52),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2193,(R Z5536 u102 102),Z2193,Z2193⟩,⟨Z3388,Z6779,Z3388,Z3388⟩⟩,⟨⟨Z546,(R (R Z4482 u100 100) u109 109),Z7347,Z546⟩,⟨Z1369,(R Z5214 u109 109),Z7841,Z1369⟩,⟨(R u121 Z2544 121),(R (R Z5658 u100 100) u102 102),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3596,Z6873,Z3596,Z3596⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4735 u78 78) u90 90),Z7483,(R u7 Z714 7)⟩,⟨Z1588,(R Z5339 u90 90),Z1588,Z1588⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z5813 u107 107),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨Z3828,(R Z6995 u28 28),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4074 u78 78) u100 100),(R Z7153 u40 40),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z964 u84 84),(R Z4875 u107 107),(R Z7623 u40 40),(R Z964 u84 84)⟩,⟨(R (R Z1921 u102 102) u109 109),(R Z5458 u102 102),(R (R Z1921 u102 102) u109 109),(R (R Z1921 u102 102) u109 109)⟩,⟨Z3117,(R Z6633 u40 40),Z3117,Z3117⟩⟩,⟨⟨(R u71 Z361 71),(R Z4339 u109 109),(R Z7260 u40 40),(R u71 Z361 71)⟩,⟨(R u71 Z1165 71),(R (R Z4996 u78 78) u100 100),(R Z7755 u28 28),(R u71 Z1165 71)⟩,⟨Z2259,Z5573,Z2259,Z2259⟩,⟨Z3441,Z6799,Z3441,Z3441⟩⟩,⟨⟨Z574,(R (R Z4592 u107 107) u109 109),(R (R Z7390 u40 40) u52 52),Z574⟩,⟨Z1392,(R (R Z5250 u100 100) u109 109),Z1392,Z1392⟩,⟨(R Z2610 u122 122),(R (R Z5686 u100 100) u109 109),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3645,(R Z6896 u40 40),Z3645,Z3645⟩⟩,⟨⟨(R u71 Z751 71),(R Z4777 u112 112),Z7508,(R u71 Z751 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5358 u90 90) u100 100),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2866,(R Z5837 u109 109),Z2866,Z2866⟩,⟨Z3864,Z7038,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4115 u78 78),Z7175,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1032,Z4896,Z7675,Z1032⟩,⟨(R u71 Z2010 71),(R Z5486 u109 109),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z3235 u64 64),Z6731,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4376 u100 100),(R Z7284 u40 40),(R u1 Z405 1)⟩,⟨Z1222,(R (R Z5028 u78 78) u107 107),(R Z7777 u40 40),Z1222⟩,⟨Z2403,(R Z5597 u100 100),Z2403,Z2403⟩,⟨Z3505,Z6818,Z3505,Z3505⟩⟩,⟨⟨Z593,(R (R Z4623 u109 109) u112 112),Z7422,Z593⟩,⟨(R Z1472 u30 30),(R Z5292 u112 112),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2648,(R (R Z5720 u102 102) u107 107),Z2648,Z2648⟩,⟨Z3737,Z6925,Z3737,Z3737⟩⟩,⟨⟨Z783,(R Z4798 u90 90),(R Z7547 u40 40),Z783⟩,⟨(R u65 Z1689 65),(R (R Z5388 u90 90) u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2936 57),Z5864,(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z3886,Z7060,Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4004 u100 100),Z7088,(R u65 Z32 65)⟩,⟨(R u65 Z849 65),(R Z4829 u107 107),(R Z7586 u52 52),(R u65 Z849 65)⟩,⟨Z1770,(R Z5414 u90 90),Z1770,Z1770⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6337,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4266 u90 90) u100 100),Z7212,(R u7 Z302 7)⟩,⟨Z1088,(R (R Z4951 u78 78) u90 90),Z7714,Z1088⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5515,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3353,Z6755,Z3353,Z3353⟩⟩,⟨⟨Z514,(R Z4436 u107 107),Z7309,Z514⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5195 u90 90),(R Z7818 u40 40),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2479 u40 40) u64 64),(R Z5633 u112 112),(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3569,(R Z6854 u52 52),Z3569,Z3569⟩⟩,⟨⟨Z653,Z4676,Z7470,Z653⟩,⟨Z1566,(R Z5325 u90 90),Z1566,Z1566⟩,⟨Z2719,(R (R Z5795 u107 107) u109 109),Z2719,Z2719⟩,⟨Z3786,Z6955,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4055 u78 78),Z7124,(R u65 Z67 65)⟩,⟨(R Z913 u84 84),(R (R Z4850 u102 102) u107 107),Z7605,(R Z913 u84 84)⟩,⟨Z1827,Z5441,Z1827,Z1827⟩,⟨(R u121 Z3055 121),Z6509,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4308 u90 90),Z7245,(R u71 Z329 71)⟩,⟨(R u7 Z1132 7),(R Z4977 u78 78),(R Z7738 u28 28),(R u7 Z1132 7)⟩,⟨Z2204,(R Z5557 u107 107),Z2204,Z2204⟩,⟨Z3417,(R Z6783 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z551,(R Z4490 u100 100),(R (R Z7360 u28 28) u52 52),Z551⟩,⟨Z1374,Z5229,(R (R Z7846 u40 40) u52 52),Z1374⟩,⟨(R u121 Z2551 121),(R (R (R Z5672 u100 100) u107 107) u109 109),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3611,(R Z6877 u40 40),Z3611,Z3611⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4740 u78 78) u102 102),Z7490,(R u7 Z722 7)⟩,⟨Z1592,(R (R Z5344 u90 90) u109 109),Z1592,Z1592⟩,⟨(R u56 Z2827 56),(R (R Z5819 u109 109) u112 112),(R u56 Z2827 56),(R u56 Z2827 56)⟩,⟨Z3832,Z7003,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z4087 u78 78) u107 107),Z7157,(R u20 Z158 20)⟩,⟨Z969,(R Z4879 u109 109),(R Z7628 u52 52),Z969⟩,⟨(R (R Z1947 u40 40) u54 54),(R Z5463 u102 102),(R (R Z1947 u40 40) u54 54),(R (R Z1947 u40 40) u54 54)⟩,⟨(R Z3121 u122 122),(R (R Z6681 u40 40) u52 52),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4344 u112 112),(R Z7267 u40 40),(R u71 Z365 71)⟩,⟨(R u71 Z1172 71),(R (R (R Z5003 u78 78) u102 102) u107 107),(R (R Z7759 u28 28) u40 40),(R u71 Z1172 71)⟩,⟨(R Z2264 u42 42),Z5580,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3447,Z6803,Z3447,Z3447⟩⟩,⟨⟨Z579,(R Z4600 u107 107),Z7399,Z579⟩,⟨Z1430,(R (R Z5259 u102 102) u107 107),Z1430,Z1430⟩,⟨Z2625,(R (R Z5691 u100 100) u112 112),Z2625,Z2625⟩,⟨Z3656,Z6903,Z3656,Z3656⟩⟩,⟨⟨Z762,(R Z4784 u90 90),Z7516,Z762⟩,⟨Z1637,(R (R (R Z5364 u90 90) u102 102) u107 107),Z1637,Z1637⟩,⟨(R Z2873 u120 120),(R Z5843 u112 112),(R Z2873 u120 120),(R Z2873 u120 120)⟩,⟨Z3874,Z7042,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4120 u78 78),(R Z7186 u52 52),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1049,(R (R Z4921 u78 78) u90 90),(R Z7690 u28 28),Z1049⟩,⟨(R u71 Z2018 71),(R Z5490 u112 112),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3258 u125 125) u128 128),Z6735,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4391 u109 109),(R Z7288 u52 52),(R u65 Z422 65)⟩,⟨(R Z1232 u120 120),(R (R Z5032 u78 78) u109 109),(R Z7782 u40 40),(R Z1232 u120 120)⟩,⟨Z2409,(R Z5604 u102 102),Z2409,Z2409⟩,⟨Z3515,Z6832,Z3515,Z3515⟩⟩,⟨⟨Z597,(R Z4636 u109 109),Z7437,Z597⟩,⟨Z1490,Z5302,Z1490,Z1490⟩,⟨Z2655,(R (R Z5727 u102 102) u109 109),Z2655,Z2655⟩,⟨Z3754,Z6929,Z3754,Z3754⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R Z4805 u109 109),(R Z7552 u40 40),(R (R Z806 u78 78) u112 112)⟩,⟨(R u65 Z1698 65),(R (R Z5392 u90 90) u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2940 57),Z6005,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z3974 u78 78),Z7064,(R Z3974 u78 78),(R Z3974 u78 78)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37002 ok37002)
