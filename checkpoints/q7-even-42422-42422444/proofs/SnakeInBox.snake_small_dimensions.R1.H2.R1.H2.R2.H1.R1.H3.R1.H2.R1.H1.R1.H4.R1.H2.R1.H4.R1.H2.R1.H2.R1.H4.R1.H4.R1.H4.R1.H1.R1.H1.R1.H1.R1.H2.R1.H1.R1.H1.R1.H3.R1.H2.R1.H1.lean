import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s33275 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3211583) (lf 7305649324896429572116) (lf 155653)) (node (lf 4228112411) (lf 136348770959436) (lf 130853695766576) (lf 4228112411)) (node (lf 106115288670369) (lf 864785691555921964) (lf 106115288670369) (lf 106115288670369)) (node (lf 107598678076773038304280612) (lf 675616918174089228) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 84122371432581) (lf 3211631) (lf 91269531746326) (lf 84122371432581)) (node (lf 29139809902627) (lf 837753097467265048) (lf 29139809902627) (lf 29139809902627)) (node (lf 44535120453641) (lf 622644) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315693613) (lf 6493947543058389352456) (lf 7315693613) (lf 7315693613))) (node (node (lf 5435957257) (lf 774704907143184412) (lf 7453340374375221149722) (lf 5435957257)) (node (lf 59926403964965) (lf 85768618180636) (lf 59926403964965) (lf 59926403964965)) (node (lf 14966972619) (lf 1035933474257207360) (lf 14966972619) (lf 14966972619)) (node (lf 206716307161204) (lf 114358336749576) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 13745439023113) (lf 119852807651339) (lf 8781397866791225835556) (lf 13745439023113)) (node (lf 1387172460461703204) (lf 1008900880973791272) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 122610245066907) (lf 15033172044) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293463) (lf 828759097855049740) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1335431) (lf 3293511) (lf 6494019607249497178132) (lf 1335431)) (node (lf 35736342749213) (lf 119853479051275) (lf 999910180299456586) (lf 35736342749213)) (node (lf 15235326147) (lf 11543347244) (lf 15235326147) (lf 15235326147)) (node (lf 131407277777095) (lf 11141079078) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1155085) (lf 3506553) (lf 104463671476246) (lf 1155085)) (node (lf 94569074278532) (lf 10200973336) (lf 94569074278532) (lf 94569074278532)) (node (lf 128107132035209) (lf 1117012562409111604) (lf 128107132035209) (lf 128107132035209)) (node (lf 140203773452495) (lf 6272631650169745866760) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1543675923) (lf 10470121500) (lf 828752502127362080) (lf 1543675923)) (node (lf 1433647) (lf 1035913683047710748) (lf 1433647) (lf 1433647)) (node (lf 123709085524113) (lf 1053947873035321408) (lf 123709085524113) (lf 123709085524113)) (node (lf 14093884496544902398014) (lf 7453151215494289850380) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 828750302635278484) (lf 954865384644313146) (lf 108862657576996) (lf 828750302635278484)) (node (lf 16644513944) (lf 12482723880) (lf 16644513944) (lf 16644513944)) (node (lf 69825364451407) (lf 119860995244116) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244321) (lf 7674755338759085572108) (lf 3244321) (lf 3244321)))) (node (node (node (lf 4630618117) (lf 3490133) (lf 107762072190996) (lf 4630618117)) (node (lf 88521223381137) (lf 126452897726564) (lf 8781560010671462629438) (lf 88521223381137)) (node (lf 55530236715013) (lf 1144008871808630828) (lf 55530236715013) (lf 55530236715013)) (node (lf 66527500754985) (lf 7231754255613330292744) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 774698310208405636) (lf 3506559) (lf 6272613645666841002010) (lf 774698310208405636)) (node (lf 26940786663433) (lf 8043735262827291246616) (lf 26940786663433) (lf 26940786663433)) (node (lf 1053962173196812426) (lf 864793389747929146) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1007667) (lf 6494019600652427411464) (lf 1007667) (lf 1007667))) (node (node (lf 1220629) (lf 119856096297000) (lf 7453277327278972731424) (lf 1220629)) (node (lf 16040452267) (lf 9150485866255372320796) (lf 16040452267) (lf 16040452267)) (node (lf 1728707) (lf 8043735289215570313288) (lf 1728707) (lf 1728707)) (node (lf 3318163) (lf 7010456379322219577356) (lf 3318163) (lf 3318163))) (node (node (lf 120409073885339) (lf 981890281211904064) (lf 936849888703545382) (lf 120409073885339)) (node (lf 104466155389082) (lf 981901273039798312) (lf 104466155389082) (lf 104466155389082)) (node (lf 193520556818464) (lf 1144034160576069722) (lf 193520556818464) (lf 193520556818464)) (node (lf 3162411) (lf 7453160227091591118868) (lf 3162411) (lf 3162411)))) (node (node (node (lf 188423) (lf 3391845) (lf 7453178242589612261398) (lf 188423)) (node (lf 2885984291) (lf 16644137080) (lf 114362765934666) (lf 2885984291)) (node (lf 12027628456416746422278) (lf 981890277923356724) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 109412288176133265261609034) (lf 7674512142180183867400) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1433739) (lf 954846692946640920) (lf 7674593216869081333786) (lf 1433739)) (node (lf 90068884532267570048622602) (lf 1116976278525476888) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1695823) (lf 1053944574500438074) (lf 1695823) (lf 1695823)) (node (lf 2023543) (lf 1044936277747367944) (lf 2023543) (lf 2023543))) (node (node (lf 117108525703317) (lf 981879286095626284) (lf 7453376406470775062560) (lf 117108525703317)) (node (lf 105564995961004) (lf 9150593952646429409308) (lf 105564995961004) (lf 105564995961004)) (node (lf 122059885166742) (lf 136352864600136) (lf 122059885166742) (lf 122059885166742)) (node (lf 3293453) (lf 7674566187574735667212) (lf 3293453) (lf 3293453))) (node (node (lf 88521223397525) (lf 119852807847943) (lf 12349423658) (lf 88521223397525)) (node (lf 140200551866527) (lf 136347495727144) (lf 140200551866527) (lf 140200551866527)) (node (lf 7181459523) (lf 1144040757645852772) (lf 7181459523) (lf 7181459523)) (node (lf 3424565) (lf 6051252713483388846100) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 286731) (lf 3408193) (lf 8191093040436098662420) (lf 286731)) (node (lf 10805829787) (lf 116554944118795) (lf 12752191550) (lf 10805829787)) (node (lf 106115221553312) (lf 105564659515436) (lf 106115221553312) (lf 106115221553312)) (node (lf 1892455) (lf 675621316220600340) (lf 1892455) (lf 1892455))) (node (node (lf 900799099506311300) (lf 3482023) (lf 7453250300183650320406) (lf 900799099506311300)) (node (lf 55528357437477) (lf 1053925882802274328) (lf 55528357437477) (lf 55528357437477)) (node (lf 57729259970569) (lf 1008922871206674484) (lf 57729259970569) (lf 57729259970569)) (node (lf 69826438324303) (lf 84671522357256) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 9731940489) (lf 837755301926486044) (lf 7453376403172240179226) (lf 9731940489)) (node (lf 59926672416781) (lf 1144000075715117084) (lf 59926672416781) (lf 59926672416781)) (node (lf 16040845519) (lf 1144019866924712000) (lf 16040845519) (lf 16040845519)) (node (lf 136905708339384) (lf 127552476479496) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 88520954929301) (lf 9328951348) (lf 8560054952304818077732) (lf 88520954929301)) (node (lf 3422871575) (lf 105557411659816) (lf 3422871575) (lf 3422871575)) (node (lf 1843419) (lf 136347495727180) (lf 1843419) (lf 1843419)) (node (lf 3195163) (lf 8560081960708442816524) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597579) (lf 3244363) (lf 93468420816916) (lf 1597579)) (node (lf 35736342732817) (lf 14630469643) (lf 1044949475108126800) (lf 35736342732817)) (node (lf 14161633475) (lf 8486457131592242069548) (lf 14161633475) (lf 14161633475)) (node (lf 131407143526599) (lf 111063023394890) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 42334217674757) (lf 3375485) (lf 108861718052886) (lf 42334217674757)) (node (lf 6912548903) (lf 102264782405656) (lf 6912548903) (lf 6912548903)) (node (lf 1044945627757707400) (lf 128649974808628) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1076488969238724782) (lf 7453223270889304653832) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 5570224147) (lf 1144000075715018763) (lf 7453223284083444187168) (lf 5570224147)) (node (lf 7449485359) (lf 8486340029205837201436) (lf 7449485359) (lf 7449485359)) (node (lf 123159329751184) (lf 126456722931776) (lf 123159329751184) (lf 123159329751184)) (node (lf 140203773386943) (lf 5682272791614206427148) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1269787) (lf 981886982677020730) (lf 8560226089090658467876) (lf 1269787)) (node (lf 34638576050203) (lf 105559827677224) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101321423) (lf 1035944469373681748) (lf 15101321423) (lf 15101321423)) (node (lf 3227941) (lf 8781559983183671934988) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10000343173) (lf 3440987) (lf 7674755343157132083220) (lf 10000343173)) (node (lf 123708011454621) (lf 1106020) (lf 108864805060676) (lf 123708011454621)) (node (lf 117111478853827) (lf 9371999926323713490988) (lf 117111478853827) (lf 117111478853827)) (node (lf 66527500509225) (lf 8781280757807751200776) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 385041) (lf 9060319243) (lf 7305631313796454940698) (lf 385041)) (node (lf 57727649128485) (lf 116558433779736) (lf 57727649128485) (lf 57727649128485)) (node (lf 44535388921869) (lf 981886979388571706) (lf 44535388921869) (lf 44535388921869)) (node (lf 111830139851395718072385586) (lf 7674611221371986198536) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 29139004497941) (lf 9328951336) (lf 891813892027105312) (lf 29139004497941)) (node (lf 8781505959783715651750) (lf 10469605404) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1531287650685304900) (lf 981894676641169480) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3514795) (lf 7674539165976971395084) (lf 3514795) (lf 3514795))) (node (node (lf 8043492070650799079562) (lf 12885426187) (lf 7305793449980110340134) (lf 8043492070650799079562)) (node (lf 69823350956091) (lf 14227767336) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101321377) (lf 9371999951612480929882) (lf 15101321377) (lf 15101321377)) (node (lf 3309867) (lf 8781325800401094754324) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1237127) (lf 3539301) (lf 7305631311597431685142) (lf 1237127)) (node (lf 6644097059) (lf 702645107438092312) (lf 8781650089261079969866) (lf 6644097059)) (node (lf 113812943986883) (lf 109956263641140) (lf 113812943986883) (lf 113812943986883)) (node (lf 131407411962027) (lf 5682272789415183171592) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1695879) (lf 1008889888475185176) (lf 7010528444612839030810) (lf 1695879)) (node (lf 102815948431523) (lf 9371981900930087698456) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449747535) (lf 126456320278586) (lf 7449747535) (lf 7449747535)) (node (lf 8523800679) (lf 7453367386077380771848) (lf 8523800679) (lf 8523800679))) (node (node (lf 954846693886673028) (lf 11543863340) (lf 111061412429856) (lf 954846693886673028)) (node (lf 1466419) (lf 1116978477548732444) (lf 1466419) (lf 1466419)) (node (lf 1108007568218308758) (lf 116554944118860) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3244303) (lf 90169349013516) (lf 3244303) (lf 3244303))) (node (node (lf 10537361549) (lf 123154362794060) (lf 8191291210914331230250) (lf 10537361549)) (node (lf 9371810785588751483038) (lf 1117021358502264872) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15504007331) (lf 16643981412) (lf 15504007331) (lf 15504007331)) (node (lf 3359031) (lf 828750302298767380) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 548899) (lf 3547567) (lf 7010510426915794632724) (lf 548899)) (node (lf 10671579287) (lf 1053958870366240852) (lf 13154844740) (lf 10671579287)) (node (lf 5570601027) (lf 8633977040986658373676) (lf 5570601027) (lf 5570601027)) (node (lf 61029808136231) (lf 909811795379175450) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 106507) (lf 3473779) (lf 7453277321781414592534) (lf 106507)) (node (lf 55528894341157) (lf 774702705502683160) (lf 55528894341157) (lf 55528894341157)) (node (lf 128106595147973) (lf 14227767348) (lf 128106595147973) (lf 128106595147973)) (node (lf 13503584176538449985582) (lf 6125039683181291503624) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 10805715081) (lf 954848891969896476) (lf 8560199061995336056858) (lf 10805715081)) (node (lf 97318390292621) (lf 8633850931400998748188) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750412361) (lf 981890278594658368) (lf 53331750412361) (lf 53331750412361)) (node (lf 1007707) (lf 5682263784414951669772) (lf 1007707) (lf 1007707))) (node (node (lf 101715631349911) (lf 425995) (lf 8781442902787499622436) (lf 101715631349911)) (node (lf 1396180759832051750) (lf 6711312424) (lf 1396180759832051750) (lf 1396180759832051750)) (node (lf 1843357) (lf 15704342604) (lf 1843357) (lf 1843357)) (node (lf 3326235) (lf 936849886958714892) (lf 3326235) (lf 3326235)))) (node (node (node (lf 7158066364012550996100) (lf 3457357) (lf 855785094202769428) (lf 7158066364012550996100)) (node (lf 53330676293649) (lf 1144034161448697946) (lf 7453367415764194721854) (lf 53330676293649)) (node (lf 42336097181763) (lf 8634058105779951190060) (lf 42336097181763) (lf 42336097181763)) (node (lf 9076870068535266394278) (lf 909831586185822270) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 81000834017446539126980612) (lf 3473789) (lf 8560199059796312801302) (lf 81000834017446539126980612)) (node (lf 95668720124038) (lf 105563317338136) (lf 95668720124038) (lf 95668720124038)) (node (lf 50032947060803) (lf 15435874356) (lf 50032947060803) (lf 50032947060803)) (node (lf 958563) (lf 6272640657369000624136) (lf 958563) (lf 958563))) (node (node (lf 12013707411) (lf 105562176487464) (lf 828753601639006240) (lf 12013707411)) (node (lf 4228243495) (lf 7822284264148849655836) (lf 4228243495) (lf 4228243495)) (node (lf 6107603027) (lf 139650862661696) (lf 6107603027) (lf 6107603027)) (node (lf 140203706269886) (lf 7453160222693544607756) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 50031738724379) (lf 1035930177937129530) (lf 7453250308979743342630) (lf 50031738724379)) (node (lf 11585104751532957843482) (lf 13422362664) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 140202833862815) (lf 126458065109076) (lf 140202833862815) (lf 140202833862815)) (node (lf 3227943) (lf 5903633724897170210836) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11074117765) (lf 3318163) (lf 8781559987581718446100) (lf 11074117765)) (node (lf 123708011454609) (lf 136348770959460) (lf 8560226106682844512324) (lf 123708011454609)) (node (lf 109964384813188) (lf 954865381221548084) (lf 109964384813188) (lf 109964384813188)) (node (lf 15638249672) (lf 6051198663690790535176) (lf 15638249672) (lf 15638249672))) (node (node (lf 647199) (lf 83572212170776) (lf 6125057707475405668378) (lf 647199)) (node (lf 10920940888539839889416) (lf 9150566928849641881624) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 59928820162629) (lf 8043735281518988918842) (lf 59928820162629) (lf 59928820162629)) (node (lf 1859795) (lf 96766150443016) (lf 1859795) (lf 1859795))) (node (node (lf 46731190509573) (lf 327691) (lf 999900283084193824) (lf 46731190509573)) (node (lf 35737416572945) (lf 8634031075386093895708) (lf 35737416572945) (lf 35737416572945)) (node (lf 14295802005) (lf 9150593976835685220424) (lf 14295802005) (lf 14295802005)) (node (lf 3211529) (lf 6051252709085342334988) (lf 3211529) (lf 3211529))) (node (node (lf 18143888236565) (lf 1144019866924613643) (lf 111061815083046) (lf 18143888236565)) (node (lf 8523341883) (lf 14630469672) (lf 8523341883) (lf 8523341883)) (node (lf 1859683) (lf 1035951066443448416) (lf 1859683) (lf 1859683)) (node (lf 3457325) (lf 828747003763834900) (lf 3457325) (lf 3457325)))) (node (node (node (lf 22541666230281) (lf 3457383) (lf 6272631657866327261206) (lf 22541666230281)) (node (lf 12013838499) (lf 702645111464624152) (lf 127558247841886) (lf 12013838499)) (node (lf 15503777987) (lf 1053952271081603124) (lf 15503777987) (lf 15503777987)) (node (lf 130857656139946) (lf 7453160220494521352200) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 7600842271574581133446) (lf 1035911486239457304) (lf 7453277323980437848090) (lf 7600842271574581133446)) (node (lf 6862972516324592599178) (lf 139648178307096) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6375989319) (lf 9372062984415078187066) (lf 6375989319) (lf 6375989319)) (node (lf 16712130791) (lf 7453376393276635529224) (lf 16712130791) (lf 16712130791))) (node (node (lf 2080579607) (lf 102263909990452) (lf 114359947362336) (lf 2080579607)) (node (lf 483379) (lf 128653330300956) (lf 483379) (lf 483379)) (node (lf 12765696389844703002698) (lf 1008926169741606988) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3178773) (lf 91268860657676) (lf 3178773) (lf 3178773))) (node (node (lf 10537312397) (lf 9328951372) (lf 107763951239216) (lf 10537312397)) (node (lf 35738356162593) (lf 94563100688428) (lf 35738356162593) (lf 35738356162593)) (node (lf 59930430972003) (lf 136354877866086) (lf 59930430972003) (lf 59930430972003)) (node (lf 3506487) (lf 7453205263087864905748) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1204357) (lf 3342661) (lf 7674593213570546450452) (lf 1204357)) (node (lf 14966579351) (lf 1144030862645379156) (lf 13289062470) (lf 14966579351)) (node (lf 97322144410151951708749891) (lf 1008900880974053420) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 131407277777123) (lf 909817292534661156) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1155211) (lf 3408249) (lf 909828289865531414) (lf 1155211)) (node (lf 94569074278532) (lf 900803493190074392) (lf 94569074278532) (lf 94569074278532)) (node (lf 128106595147913) (lf 119853479051316) (lf 128106595147913) (lf 128106595147913)) (node (lf 131407411994831) (lf 7453205256490795139080) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14027071633) (lf 981870490002604060) (lf 8781587012478017601562) (lf 14027071633)) (node (lf 792728653582860428) (lf 85767007666204) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 53331750363153) (lf 8634085138372831739968) (lf 53331750363153) (lf 53331750363153)) (node (lf 2089087) (lf 828743704692031500) (lf 2089087) (lf 2089087))) (node (node (lf 101715094446217) (lf 139647037456436) (lf 7453340379872779288612) (lf 101715094446217)) (node (lf 11437512784544167936022) (lf 139646432870440) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 53332690034767) (lf 17046683724) (lf 53332690034767) (lf 53332690034767)) (node (lf 3490077) (lf 107761535320076) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483101701) (lf 3375445) (lf 7453340371076686266388) (lf 2483101701)) (node (lf 88521357631641) (lf 15033171979) (lf 7674755366246876266558) (lf 88521357631641)) (node (lf 46734412161093) (lf 123156845821996) (lf 46734412161093) (lf 46734412161093)) (node (lf 66527500755045) (lf 5682227753418909384712) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 95118293082253) (lf 3383707) (lf 8781587010278994346006) (lf 95118293082253)) (node (lf 1035923583015338118) (lf 83569595219992) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129206509461699) (lf 16643981364) (lf 129206509461699) (lf 129206509461699)) (node (lf 974931) (lf 7453232278088559411208) (lf 974931) (lf 974931))) (node (node (lf 14161207443) (lf 9328754728) (lf 91270202834976) (lf 14161207443)) (node (lf 12819243183) (lf 9150449837458353291292) (lf 12819243183) (lf 12819243183)) (node (lf 6107586579) (lf 109957874286664) (lf 6107586579) (lf 6107586579)) (node (lf 3227907) (lf 6125012663782550487052) (lf 3227907) (lf 3227907))) (node (node (lf 85232590957989897477251082) (lf 1144016569262653498) (lf 7453277330577507614758) (lf 85232590957989897477251082)) (node (lf 105015911211163) (lf 128649974612008) (lf 105015911211163) (lf 105015911211163)) (node (lf 9371954918371161129118) (lf 1008926170010091610) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3408169) (lf 6493929535256949604372) (lf 3408169) (lf 3408169)))) (node (node (node (lf 13221798021) (lf 3440993) (lf 8781587009179482718228) (lf 13221798021)) (node (lf 8265006124671624773776) (lf 15704612970) (lf 114362497499206) (lf 8265006124671624773776)) (node (lf 1630279) (lf 12482723892) (lf 1630279) (lf 1630279)) (node (lf 59930565173323) (lf 828743704423596040) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 1302673) (lf 837753102903230488) (lf 90170288537626) (lf 1302673)) (node (lf 58827831894059) (lf 9150593950447406153752) (lf 58827831894059) (lf 58827831894059)) (node (lf 12249124497688531386436) (lf 8634058113476532584506) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 991349) (lf 891813890416492552) (lf 991349) (lf 991349))) (node (node (lf 83418980732527781374738436) (lf 94561490010123) (lf 104464342564896) (lf 83418980732527781374738436)) (node (lf 11215908654132681310224) (lf 9150566931048665137180) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 16577716423) (lf 1117002666804543560) (lf 16577716423) (lf 16577716423)) (node (lf 3178765) (lf 7010483400919983849484) (lf 3178765) (lf 3178765))) (node (node (lf 1279039888305635348) (lf 13422878792) (lf 7010555475006696325162) (lf 1279039888305635348)) (node (lf 140200686117051) (lf 1117015860944044072) (lf 140200686117051) (lf 140200686117051)) (node (lf 6778806307) (lf 128657893703776) (lf 6778806307) (lf 6778806307)) (node (lf 3244337) (lf 7453178241490100633620) (lf 3244337) (lf 3244337)))) (node (node (node (lf 79791760533807327459983364) (lf 3391851) (lf 6494001593950499291158) (lf 79791760533807327459983364)) (node (lf 15235080355) (lf 9150287705672744402968) (lf 15235080355) (lf 15235080355)) (node (lf 44535120453701) (lf 119852807847988) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315742821) (lf 5903651732698609958920) (lf 7315742821) (lf 7315742821))) (node (node (lf 3288473613) (lf 1143997876691730443) (lf 855785094605422618) (lf 3288473613)) (node (lf 26941055131685) (lf 85767007567900) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448519) (lf 954868679756578880) (lf 14027448519) (lf 14027448519)) (node (lf 2023655) (lf 7674755336560062316552) (lf 2023655) (lf 2023655))) (node (node (lf 10671546515) (lf 116557292929076) (lf 6494001601647080685604) (lf 10671546515)) (node (lf 12550824099) (lf 864785690750451752) (lf 12550824099) (lf 12550824099)) (node (lf 104576584825607806998102042) (lf 14630469708) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3162391) (lf 93467883945996) (lf 3162391) (lf 3162391))) (node (node (lf 2214846487) (lf 1105996) (lf 111062486171696) (lf 2214846487)) (node (lf 175926222913568) (lf 1116987273641361452) (lf 175926222913568) (lf 175926222913568)) (node (lf 59930430971941) (lf 139654620758136) (lf 59930430971941) (lf 59930430971941)) (node (lf 3440955) (lf 6272631656766815633428) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 286725) (lf 3277119) (lf 7453223277486374420500) (lf 286725)) (node (lf 6375596059) (lf 981901273039798283) (lf 8781695110963702595632) (lf 6375596059)) (node (lf 106115624272048) (lf 7822284272944942678060) (lf 106115624272048) (lf 106115624272048)) (node (lf 107598678058756990325784612) (lf 693631316280950796) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 110511187435657) (lf 3285391) (lf 8781397859094644441110) (lf 110511187435657)) (node (lf 29140078338083) (lf 864774695634141208) (lf 29140078338083) (lf 29140078338083)) (node (lf 57729259986953) (lf 136347495530548) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315497005) (lf 7231817306008113594376) (lf 7315497005) (lf 7315497005))) (node (node (lf 3288604689) (lf 85770967089180) (lf 7453367395972985421850) (lf 3288604689)) (node (lf 59926403964941) (lf 1053928081825529884) (lf 59926403964941) (lf 59926403964941)) (node (lf 16040714443) (lf 1053947873035124800) (lf 16040714443) (lf 16040714443)) (node (lf 206716307144808) (lf 8191291192222633558024) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 18143619768329) (lf 119856096297012) (lf 6494019616045590200356) (lf 18143619768329)) (node (lf 1387172460461703188) (lf 11543085096) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 122610245001371) (lf 1117015860944044108) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326231) (lf 7453277316283856453644) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597575) (lf 3342663) (lf 7010528441314304147476) (lf 1597575)) (node (lf 53330676293663) (lf 1053962166686400523) (lf 1044946176573243466) (lf 53330676293663)) (node (lf 13624729795) (lf 1144008871808434220) (lf 13624729795) (lf 13624729795)) (node (lf 131407277777063) (lf 909820591069544490) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 42333143965709) (lf 3539321) (lf 7453367393773962166294) (lf 42333143965709)) (node (lf 11544076420) (lf 1143997876691959832) (lf 11544076420) (lf 11544076420)) (node (lf 1044949476249747652) (lf 123152013983796) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 140203773452463) (lf 6493992579054663139336) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1812111379) (lf 1116978478555529244) (lf 7010501426313609642016) (lf 1812111379)) (node (lf 3288719403) (lf 10469408796) (lf 3288719403) (lf 3288719403)) (node (lf 123159329751240) (lf 12885721152) (lf 123159329751240) (lf 123159329751240)) (node (lf 14093884496544365527102) (lf 7674512144379207122956) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 828746454143238280) (lf 954865381221548043) (lf 7674755351953225105444) (lf 828746454143238280)) (node (lf 136352328261784) (lf 105558217064488) (lf 136352328261784) (lf 136352328261784)) (node (lf 12913153249393756454942) (lf 1008922871475208276) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3277089) (lf 111060070252556) (lf 3277089) (lf 3277089)))) (node (node (node (lf 2483200005) (lf 3539285) (lf 7453376399873705295892) (lf 2483200005)) (node (lf 106113677893785) (lf 128649974808583) (lf 114361960628286) (lf 106113677893785)) (node (lf 55531042086981) (lf 126455380754476) (lf 55531042086981) (lf 55531042086981)) (node (lf 66527500738633) (lf 7453115184498247565320) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 774704907278172292) (lf 3539327) (lf 828750302701420570) (lf 774704907278172292)) (node (lf 57727649128487) (lf 954846690597830680) (lf 57727649128487) (lf 57727649128487)) (node (lf 8634058124478159274122) (lf 105565599039546) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 811091) (lf 7010528434717234380808) (lf 811091) (lf 811091))) (node (node (lf 15944596496403) (lf 123154362794024) (lf 7674638256163890004000) (lf 15944596496403)) (node (lf 12819226791) (lf 85768618475548) (lf 12819226791) (lf 12819226791)) (node (lf 1728659) (lf 954873078876897352) (lf 1728659) (lf 1728659)) (node (lf 3326211) (lf 7231817308207136849932) (lf 3326211) (lf 3326211))) (node (node (lf 120409073901723) (lf 105559827677191) (lf 12349390886) (lf 120409073901723)) (node (lf 102816283967642) (lf 1008922871206674472) (lf 102816283967642) (lf 102816283967642)) (node (lf 1585320401457250336) (lf 126458467762266) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3195179) (lf 7674521155976508391444) (lf 3195179) (lf 3195179)))) (node (node (node (lf 319495) (lf 3424613) (lf 84672461881366) (lf 319495)) (node (lf 6644080675) (lf 17046683659) (lf 122059347443786) (lf 6644080675)) (node (lf 98531217785703672605851654) (lf 105559827677236) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 109412288176133265261609002) (lf 81372987424776) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1695883) (lf 954846693215076376) (lf 91269800181786) (lf 1695883)) (node (lf 90068884532267569981440010) (lf 1143997876692353048) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436465227) (lf 12483067962) (lf 5436465227) (lf 5436465227)) (node (lf 8523817079) (lf 7453340364479616499720) (lf 8523817079) (lf 8523817079))) (node (node (lf 117108257235077) (lf 94564711235595) (lf 7674737335355692335136) (lf 117108257235077)) (node (lf 97318457409680) (lf 1035913683048103964) (lf 97318457409680) (lf 97318457409680)) (node (lf 135254830104726) (lf 139651399532616) (lf 135254830104726) (lf 135254830104726)) (node (lf 3326221) (lf 87970325725196) (lf 3326221) (lf 3326221))) (node (node (lf 88521223397517) (lf 119855827861580) (lf 1044936280029069354) (lf 88521223397517)) (node (lf 864796144299262110) (lf 139646433263656) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 7181459491) (lf 15704342628) (lf 7181459491) (lf 7181459491)) (node (lf 3473717) (lf 6125039689778361270292) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 548875) (lf 3440961) (lf 8781388850795878055956) (lf 548875)) (node (lf 10805829783) (lf 1035944471588290644) (lf 891820490707484740) (lf 10805829783)) (node (lf 1597507) (lf 900814488574951468) (lf 1597507) (lf 1597507)) (node (lf 61029942616103) (lf 101165002874900) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 900803497552822404) (lf 3359091) (lf 7674611229068567592982) (lf 900803497552822404)) (node (lf 55528894308389) (lf 10200875032) (lf 55528894308389) (lf 55528894308389)) (node (lf 57729796874249) (lf 116554944118836) (lf 57729796874249) (lf 57729796874249)) (node (lf 69826438291535) (lf 8191047997842755108872) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10805715085) (lf 864776894657298443) (lf 8191246166121964421146) (lf 10805715085)) (node (lf 11068262641749675245580) (lf 774704901304713244) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1712209) (lf 954868680830386240) (lf 1712209) (lf 1712209)) (node (lf 16712122552) (lf 130851011411976) (lf 16712122552) (lf 16712122552))) (node (node (lf 84122774184073) (lf 126452897726516) (lf 828759099465662500) (lf 84122774184073)) (node (lf 4228177943) (lf 116553870114856) (lf 4228177943) (lf 4228177943)) (node (lf 1794261) (lf 139646433263692) (lf 1794261) (lf 1794261)) (node (lf 3244315) (lf 855785093665898508) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1335443) (lf 3342667) (lf 8781415872393642328084) (lf 1335443)) (node (lf 53330676293661) (lf 1117012563415990362) (lf 15570763880) (lf 53330676293661)) (node (lf 15235375299) (lf 8634031084182186917932) (lf 15235375299) (lf 15235375299)) (node (lf 135805726941383) (lf 111063023444042) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 42334217805837) (lf 3391869) (lf 7674755344256643710998) (lf 42334217805837)) (node (lf 3154436131) (lf 7822284261949826400280) (lf 3154436131) (lf 3154436131)) (node (lf 1044949476249731208) (lf 819252) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1144045712696787118) (lf 90169080578056) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 5570256915) (lf 1144000076588236828) (lf 7674584212968361459744) (lf 5570256915)) (node (lf 3154468903) (lf 102265050841116) (lf 3154468903) (lf 3154468903)) (node (lf 1008921229322158224) (lf 128655746220096) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 140204243271902) (lf 6124994649384040972300) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 32437673631771) (lf 1008908580441292858) (lf 8781695104366632828964) (lf 32437673631771)) (node (lf 32439015923739) (lf 12885426216) (lf 32439015923739) (lf 32439015923739)) (node (lf 17114603743) (lf 1053958868151599188) (lf 17114603743) (lf 17114603743)) (node (lf 3309861) (lf 114358605185036) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074084997) (lf 3473755) (lf 111060607123476) (lf 11074084997)) (node (lf 106113677861009) (lf 819211) (lf 8560181070686570725444) (lf 106113677861009)) (node (lf 117111478853765) (lf 136350985551916) (lf 117111478853765) (lf 117111478853765)) (node (lf 136904835915977) (lf 5534689829625983565832) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 647185) (lf 702645113813434392) (lf 7453205266386399789082) (lf 647185)) (node (lf 57727112224777) (lf 9371900836136794882072) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928551710789) (lf 1035930175722324026) (lf 59928551710789) (lf 59928551710789)) (node (lf 2023651) (lf 828759097586614280) (lf 2023651) (lf 2023651))) (node (node (lf 46731190542357) (lf 126452897726504) (lf 909828290536620064) (lf 46731190542357)) (node (lf 1450033) (lf 1116978477548535836) (lf 1450033) (lf 1450033)) (node (lf 1531287650685304852) (lf 8634058121173113978952) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3547567) (lf 84671790792716) (lf 3547567) (lf 3547567))) (node (node (lf 8043618172539944263818) (lf 12886040640) (lf 107763280150566) (lf 8043618172539944263818)) (node (lf 4362592303) (lf 1008926169741606952) (lf 4362592303) (lf 4362592303)) (node (lf 123710025113761) (lf 136354072559706) (lf 123710025113761) (lf 123710025113761)) (node (lf 3326251) (lf 6051225691885624573972) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1368199) (lf 3359079) (lf 7453205264187376533526) (lf 1368199)) (node (lf 87650737709102135901454371) (lf 702645108243398680) (lf 127557308317776) (lf 87650737709102135901454371)) (node (lf 13490512067) (lf 954873077803057204) (lf 13490512067) (lf 13490512067)) (node (lf 131407411765419) (lf 6272568599774962565128) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1433759) (lf 1008889885857349643) (lf 7453250302382673575962) (lf 1433759)) (node (lf 129204227498147) (lf 128653061865496) (lf 129204227498147) (lf 129204227498147)) (node (lf 5302214727) (lf 128655343566906) (lf 5302214727) (lf 5302214727)) (node (lf 1040503) (lf 7674728314962298044424) (lf 1040503) (lf 1040503))) (node (node (lf 954848892909928580) (lf 1116987274916986924) (lf 8191264183819008819232) (lf 954848892909928580)) (node (lf 434227) (lf 1144000075715608604) (lf 434227) (lf 434227)) (node (lf 1794139) (lf 1035944469373550668) (lf 1794139) (lf 1794139)) (node (lf 3260687) (lf 8560027917512914272268) (lf 3260687) (lf 3260687))) (node (node (lf 88521223348365) (lf 123151745384459) (lf 909828291610361904) (lf 88521223348365)) (node (lf 1144019871287591070) (lf 16643981352) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 15772442819) (lf 17046683748) (lf 15772442819) (lf 15772442819)) (node (lf 3408183) (lf 7010483405318030360596) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457347) (lf 7231871355800711905300) (lf 77978150488493595035746308)) (node (lf 12819095707) (lf 14227767307) (lf 1044942878038360132) (lf 12819095707)) (node (lf 5033746499) (lf 9371846803936382615596) (lf 5033746499) (lf 5033746499)) (node (lf 108203214782563847118798886) (lf 936833392740794394) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 221195) (lf 3539315) (lf 7674638250666331865110) (lf 221195)) (node (lf 55528894275589) (lf 8486276976612030644248) (lf 55528894275589) (lf 55528894275589)) (node (lf 110514274869385) (lf 1117009263874179124) (lf 110514274869385) (lf 110514274869385)) (node (lf 13503584176538181550126) (lf 6493974564656153624584) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 11879456905) (lf 954848888546885643) (lf 8781559990880253329434) (lf 11879456905)) (node (lf 95119232770189) (lf 94568469331996) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750395977) (lf 8634058116775067467840) (lf 53331750395977) (lf 53331750395977)) (node (lf 1007675) (lf 6051198665889813790732) (lf 1007675) (lf 1007675))) (node (node (lf 101715094462601) (lf 1138740) (lf 909828290805055524) (lf 101715094462601)) (node (lf 1396180759832051734) (lf 128649974415400) (lf 1396180759832051734) (lf 1396180759832051734)) (node (lf 1745053) (lf 1117021358502264908) (lf 1745053) (lf 1745053)) (node (lf 3375389) (lf 1044936278015803404) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1089541) (lf 3490125) (lf 909828289731313684) (lf 1089541)) (node (lf 87045020344130017658339344) (lf 123152013983755) (lf 7453376422963449479230) (lf 87045020344130017658339344)) (node (lf 46734143692867) (lf 119858310889516) (lf 46734143692867) (lf 46734143692867)) (node (lf 9076843046387410583718) (lf 909831586588475454) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 81000834017453136398098442) (lf 3506557) (lf 8781559988681230073878) (lf 81000834017453136398098442)) (node (lf 1035923583015338118) (lf 9150449835259330035736) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 58829979623499) (lf 1144040757645852724) (lf 58829979623499) (lf 58829979623499)) (node (lf 958547) (lf 6494001586253917896712) (lf 958547) (lf 958547))) (node (node (lf 14161191059) (lf 109960223064104) (lf 7305658338692754096160) (lf 14161191059)) (node (lf 7449468967) (lf 864776897073512476) (lf 7449468967) (lf 7449468967)) (node (lf 5704933443) (lf 9372062987713613070400) (lf 5704933443) (lf 5704933443)) (node (lf 3162371) (lf 7674521151578461880332) (lf 3162371) (lf 3162371))) (node (node (lf 32437673615379) (lf 12482723851) (lf 7674611237864660615206) (lf 32437673615379)) (node (lf 11585104749883086422042) (lf 116553870311464) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 17114587355) (lf 128657088397396) (lf 17114587355) (lf 17114587355)) (node (lf 3260711) (lf 6051207677487115059220) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221601413) (lf 3342687) (lf 114359142055956) (lf 13221601413)) (node (lf 7084274890716363292816) (lf 15435874315) (lf 122058944790596) (lf 7084274890716363292816)) (node (lf 954873085387358340) (lf 981886979388424244) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 136355080093896) (lf 6124985639985762959368) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 81605370723245044590002182) (lf 774702708119928856) (lf 6272631660065350516762) (lf 81605370723245044590002182)) (node (lf 10920940892388331913224) (lf 1008889886126374936) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 44535388872717) (lf 954865382295502906) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859763) (lf 8560081958509419560968) (lf 1859763) (lf 1859763))) (node (node (lf 46732801187861) (lf 1138728) (lf 1044936279357980704) (lf 46732801187861)) (node (lf 91880723694654925561987088) (lf 116558702215196) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 117112082825364) (lf 1035937872303915080) (lf 117112082825364) (lf 117112082825364)) (node (lf 3227913) (lf 6125039685380314759180) (lf 3227913) (lf 3227913))) (node (node (lf 18143888236557) (lf 1144019867797536832) (lf 114360350015526) (lf 18143888236557)) (node (lf 96114251527134608856825886) (lf 1117012562409111592) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 6913040483) (lf 1053965465221365856) (lf 6913040483) (lf 6913040483)) (node (lf 3506477) (lf 7010456383720266088468) (lf 3506477) (lf 3506477)))) (node (node (node (lf 40134926016521) (lf 3506535) (lf 6493992586751244533782) (lf 40134926016521)) (node (lf 15235063971) (lf 8486204919017992585240) (lf 15235063971) (lf 15235063971)) (node (lf 15503843527) (lf 13422362676) (lf 15503843527) (lf 15503843527)) (node (lf 130857655943338) (lf 7674521149379438624776) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1187857) (lf 10201653272) (lf 7674638252865355120666) (lf 1187857)) (node (lf 8633859947400709554314) (lf 774704900767809564) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449731143) (lf 7822320312737077985344) (lf 7449731143) (lf 7449731143)) (node (lf 2040055) (lf 7674737322161552801800) (lf 2040055) (lf 2040055))) (node (node (lf 10256524826167014998022) (lf 105557411659787) (lf 8191291205416773091360) (lf 10256524826167014998022)) (node (lf 417827) (lf 9150638988642703196188) (lf 417827) (lf 417827)) (node (lf 12765696389844703002650) (lf 119853479051340) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3195157) (lf 7010528436916257636364) (lf 3195157) (lf 3195157))) (node (node (lf 720662262378037388) (lf 128649974611975) (lf 7674737344151785357360) (lf 720662262378037388)) (node (lf 175926223028272) (lf 981879282806980652) (lf 175926223028272) (lf 175926223028272)) (node (lf 59930162520101) (lf 139653412798566) (lf 59930162520101) (lf 59930162520101)) (node (lf 3522871) (lf 7674566191972782178324) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1335429) (lf 3211591) (lf 91269397528596) (lf 1335429)) (node (lf 14966841503) (lf 1144030862041055243) (lf 1044943977549987910) (lf 14966841503)) (node (lf 13356277955) (lf 94564711497772) (lf 13356277955) (lf 13356277955)) (node (lf 128108608643271) (lf 909817292937314340) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1269899) (lf 3424633) (lf 936849887629803542) (lf 1269899)) (node (lf 11544076450) (lf 954846689523826712) (lf 11544076450) (lf 11544076450)) (node (lf 128107132035269) (lf 1035947767908483124) (lf 128107132035269) (lf 128107132035269)) (node (lf 131407411994799) (lf 7674566185375712411656) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14027202705) (lf 1035913685531148316) (lf 6125057710773940551712) (lf 14027202705)) (node (lf 96768634470540) (lf 954848888547082268) (lf 96768634470540) (lf 96768634470540)) (node (lf 12396576851988690042896) (lf 123158187999296) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 69826438225983) (lf 7010429357724455305228) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 101715631349897) (lf 139646432870411) (lf 7453367401470543560740) (lf 101715631349897)) (node (lf 136902151184537) (lf 864793387331960872) (lf 136902151184537) (lf 136902151184537)) (node (lf 69825498701915) (lf 1144050653250650188) (lf 69825498701915) (lf 69825498701915)) (node (lf 3522845) (lf 8191237151226128269324) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630585349) (lf 3391829) (lf 104463537258516) (lf 4630585349)) (node (lf 106113677910169) (lf 1117015862219309152) (lf 111063425695806) (lf 106113677910169)) (node (lf 55530505183301) (lf 1053936877919043628) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731273498697) (lf 5903588682303826657288) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 95118293049477) (lf 3408255) (lf 127553416003606) (lf 95118293049477)) (node (lf 26940786663461) (lf 1035911484024651800) (lf 26940786663461) (lf 26940786663461)) (node (lf 981897982089117834) (lf 17046683700) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 974899) (lf 91268592222216) (lf 974899) (lf 974899))) (node (node (lf 12013756563) (lf 116557292929064) (lf 7305676353091263610912) (lf 12013756563)) (node (lf 16040468655) (lf 9371810766343270563868) (lf 16040468655) (lf 16040468655)) (node (lf 1745107) (lf 1053952271081635912) (lf 1745107) (lf 1745107)) (node (lf 3252619) (lf 6272586616372495335436) (lf 3252619) (lf 3252619))) (node (node (lf 85232590957989897410068490) (lf 105562445021248) (lf 96768163708966) (lf 85232590957989897410068490)) (node (lf 102816351084699) (lf 622632) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843297) (lf 1053962166686482522) (lf 1843297) (lf 1843297)) (node (lf 3424553) (lf 828744804740546580) (lf 3424553) (lf 3424553)))) (node (node (node (lf 7231862348606289805445) (lf 3490145) (lf 127553281785876) (lf 7231862348606289805445)) (node (lf 8265006124671624741008) (lf 16643981319) (lf 8560226107782356140102) (lf 8265006124671624741008)) (node (lf 56629748359235) (lf 1116994970222805044) (lf 56629748359235) (lf 56629748359235)) (node (lf 59930565173291) (lf 7010429355525432049672) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 1433745) (lf 900803497418096664) (lf 6272640667264605274138) (lf 1433745)) (node (lf 58827831861283) (lf 1035911484024848408) (lf 58827831861283) (lf 58827831861283)) (node (lf 12249124497688531386380) (lf 9150566947541339553850) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 958565) (lf 909828288926007304) (lf 958565) (lf 958565))) (node (node (lf 83418980840614172431630340) (lf 94567328743468) (lf 7305793446681575456800) (lf 83418980840614172431630340)) (node (lf 106114751783085) (lf 1008892085149630492) (lf 106114751783085) (lf 106114751783085)) (node (lf 14966907031) (lf 126457259802696) (lf 14966907031) (lf 14966907031)) (node (lf 3195149) (lf 7231844329804901122060) (lf 3195149) (lf 3195149))) (node (node (lf 1279039888305635340) (lf 116557292929100) (lf 7453277332776530870314) (lf 1279039888305635340)) (node (lf 140200686117039) (lf 126450683117608) (lf 140200686117039) (lf 140200686117039)) (node (lf 7181492323) (lf 9150639026026098540640) (lf 7181492323) (lf 7181492323)) (node (lf 3309873) (lf 7674539170375017906196) (lf 3309873) (lf 3309873)))) (node (node (node (lf 79791760605864921497911300) (lf 3441003) (lf 7305658333195195957270) (lf 79791760605864921497911300)) (node (lf 12013887651) (lf 9371648634557661675544) (lf 12013887651) (lf 12013887651)) (node (lf 57729259987013) (lf 6711509044) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315742797) (lf 6051225685288554807304) (lf 7315742797) (lf 7315742797))) (node (node (lf 5435957261) (lf 1143997877564981272) (lf 909828290133966874) (lf 5435957261)) (node (lf 26941055131661) (lf 954848888546983964) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966989007) (lf 981890277923455040) (lf 14966989007) (lf 14966989007)) (node (lf 2039929) (lf 111059801817096) (lf 2039929) (lf 2039929))) (node (node (lf 711652314142883974) (lf 116553870114827) (lf 828753601907441700) (lf 711652314142883974)) (node (lf 12550824083) (lf 94563100622888) (lf 12550824083) (lf 12550824083)) (node (lf 14967070923) (lf 1117012562409111628) (lf 14967070923) (lf 14967070923)) (node (lf 3211543) (lf 8191120057635816423436) (lf 3211543) (lf 3211543))) (node (node (lf 4228128799) (lf 622603) (lf 114361021104176) (lf 4228128799)) (node (lf 106115691389105) (lf 1144008871808237612) (lf 106115691389105) (lf 106115691389105)) (node (lf 57731139018789) (lf 909801899371872264) (lf 57731139018789) (lf 57731139018789)) (node (lf 3473723) (lf 6493992585651732906004) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 548869) (lf 3350935) (lf 7674584206371291693076) (lf 548869)) (node (lf 4228112407) (lf 981901276328181844) (lf 909831590682116158) (lf 4228112407)) (node (lf 106115624272032) (lf 8043645201829859950636) (lf 106115624272032) (lf 106115624272032)) (node (lf 107598678076771388835266596) (lf 693631316683603980) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 684626317392527492) (lf 3309935) (lf 6494019608349008805910) (lf 684626317392527492)) (node (lf 55528894275619) (lf 1008889885857480728) (lf 55528894275619) (lf 55528894275619)) (node (lf 57729796874309) (lf 139646433067060) (lf 57729796874309) (lf 57729796874309)) (node (lf 1957999) (lf 7453178234893030866952) (lf 1957999) (lf 1957999))) (node (node (lf 5436088337) (lf 85765396856843) (lf 8191237158922709663770) (lf 5436088337)) (node (lf 26941055082509) (lf 10469310492) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972615) (lf 12885524544) (lf 14966972615) (lf 14966972615)) (node (lf 136905775456441) (lf 8560226073697495678984) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 18143619751945) (lf 6711312391) (lf 7010528450110397169700) (lf 18143619751945)) (node (lf 11363716796102272647188) (lf 1116987273641295912) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 120410684874907) (lf 128649974808652) (lf 120410684874907) (lf 120410684874907)) (node (lf 3408153) (lf 7674638245168773726220) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1204363) (lf 3490121) (lf 7453250299084138692628) (lf 1204363)) (node (lf 35736342732825) (lf 1053962168901124186) (lf 1071967774337515594) (lf 35736342732825)) (node (lf 14161600707) (lf 8043735273822407524396) (lf 14161600707) (lf 14161600707)) (node (lf 135805324288199) (lf 909820591472197674) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 42334217707533) (lf 3187075) (lf 8781532967083465801750) (lf 42334217707533)) (node (lf 1368103) (lf 837753100285984792) (lf 1368103) (lf 1368103)) (node (lf 936859236700815496) (lf 15033172020) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1144045712696983758) (lf 828752500516749320) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 5570207763) (lf 1116978478823964700) (lf 7231862355198526914592) (lf 5570207763)) (node (lf 3288719399) (lf 1144000075715215388) (lf 3288719399) (lf 3288719399)) (node (lf 1008921229322158224) (lf 1116998268758032448) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 140204310388959) (lf 81373255860236) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 828750302635278472) (lf 954865384912748602) (lf 111061680865316) (lf 828750302635278472)) (node (lf 136352328261784) (lf 954868679756480552) (lf 136352328261784) (lf 136352328261784)) (node (lf 12913288357382577569822) (lf 8634085149367948017748) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3293473) (lf 8191264172823892541452) (lf 3293473) (lf 3293473)))) (node (node (node (lf 4630683653) (lf 3359067) (lf 7674737328758622568468) (lf 4630683653)) (node (lf 123705863938201) (lf 128649974808587) (lf 122058542137406) (lf 123705863938201)) (node (lf 55531042021381) (lf 128654404042796) (lf 55531042021381) (lf 55531042021381)) (node (lf 66527500738601) (lf 7674476113383164837896) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 139275) (lf 83571943604235) (lf 7010483408616565243930) (lf 139275)) (node (lf 57727112241161) (lf 8486457120597125791768) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535388921925) (lf 9150449853951027707962) (lf 44535388921925) (lf 44535388921925)) (node (lf 811059) (lf 7231889363602151653384) (lf 811059) (lf 811059))) (node (node (lf 29139004465171) (lf 9060515880) (lf 855785095008075808) (lf 29139004465171)) (node (lf 16040452263) (lf 1035913683047907356) (lf 16040452263) (lf 16040452263)) (node (lf 1744981) (lf 8634031099575349706824) (lf 1744981) (lf 1744981)) (node (lf 3350935) (lf 7305604284502109274124) (lf 3350935) (lf 3350935))) (node (node (lf 120409073868947) (lf 1053947875249963072) (lf 1044936279760633894) (lf 120409073868947)) (node (lf 1564735) (lf 116554944118824) (lf 1564735) (lf 1564735)) (node (lf 193520556703776) (lf 128657491050586) (lf 193520556703776) (lf 193520556703776)) (node (lf 3244331) (lf 82473304375316) (lf 3244331) (lf 3244331)))) (node (node (node (lf 581639) (lf 3457381) (lf 8781343815899115896854) (lf 581639)) (node (lf 2886000675) (lf 1144050653854679160) (lf 127556905664586) (lf 2886000675)) (node (lf 12027736546106405347334) (lf 12885426228) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 109412288167125515646877738) (lf 8191020976244990836744) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1302663) (lf 981868290710913048) (lf 8781397861293667696666) (lf 1302663)) (node (lf 102816082665643) (lf 8634112137980363456536) (lf 102816082665643) (lf 102816082665643)) (node (lf 5436465223) (lf 1116994970223149114) (lf 5436465223) (lf 5436465223)) (node (lf 8121147495) (lf 104462731952136) (lf 8121147495) (lf 8121147495))) (node (node (lf 702645114753925252) (lf 1053936880133685292) (lf 108862389141536) (lf 702645114753925252)) (node (lf 105564995960976) (lf 1053928081826021404) (lf 105564995960976) (lf 105564995960976)) (node (lf 135254024700054) (lf 9372062992111659581512) (lf 135254024700054) (lf 135254024700054)) (node (lf 3162383) (lf 6272631652368769122316) (lf 3162383) (lf 3162383))) (node (node (lf 10805813403) (lf 119852807847947) (lf 111062083518506) (lf 10805813403)) (node (lf 1144019871287689390) (lf 15435874344) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 15772475619) (lf 1117021358502264932) (lf 15772475619) (lf 15772475619)) (node (lf 3506485) (lf 6272613642368306118676) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 286739) (lf 3506497) (lf 6272640663966070390804) (lf 286739)) (node (lf 12819112095) (lf 1053958870097805396) (lf 909834889216999492) (lf 12819112095)) (node (lf 4765294659) (lf 8043681230626878980140) (lf 4765294659) (lf 4765294659)) (node (lf 57731273252903) (lf 1071939182538899478) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 900803498022609030) (lf 3391859) (lf 93468555034646) (lf 900803498022609030)) (node (lf 55528088969221) (lf 774702702281457688) (lf 55528088969221) (lf 55528088969221)) (node (lf 12101532530700077023240) (lf 1035944469373550644) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 69826438291503) (lf 8781343808202534502408) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 11879456909) (lf 864776899690758172) (lf 7674755346455666966554) (lf 11879456909)) (node (lf 11068532857727317475340) (lf 774704902915325980) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 44535523156041) (lf 8634031095177303195712) (lf 44535523156041) (lf 44535523156041)) (node (lf 1040507) (lf 8781695088973470040072) (lf 1040507) (lf 1040507))) (node (node (lf 101715094462613) (lf 128652189450292) (lf 96768029491236) (lf 101715094462613)) (node (lf 7986274327) (lf 119852807651368) (lf 7986274327) (lf 7986274327)) (node (lf 1794205) (lf 15435874380) (lf 1794205) (lf 1794205)) (node (lf 3277083) (lf 882806691430170636) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597587) (lf 3375437) (lf 7453277320681902964756) (lf 1597587)) (node (lf 35736342700049) (lf 1117012563684425818) (lf 1044957171689521246) (lf 35736342700049)) (node (lf 8338874188302428700867) (lf 116559775957036) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407143297191) (lf 1507451) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 80999653353768227677749252) (lf 3416479) (lf 111060741341206) (lf 80999653353768227677749252)) (node (lf 6912598055) (lf 864774698050256920) (lf 6912598055) (lf 6912598055)) (node (lf 1663051) (lf 136347495727156) (lf 1663051) (lf 1663051)) (node (lf 1144045712428351662) (lf 8560027915313891016712) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 10134659219) (lf 9060122664) (lf 90170691190816) (lf 10134659219)) (node (lf 4228243499) (lf 9371783744745506291740) (lf 4228243499) (lf 4228243499)) (node (lf 123159329702032) (lf 9150639008433912496192) (lf 123159329702032) (lf 123159329702032)) (node (lf 140204243271870) (lf 6272568601973985820684) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 50029859676187) (lf 102261292744711) (lf 6494019617145101828134) (lf 50029859676187)) (node (lf 11585104751532957909034) (lf 1116998268757737512) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15101321375) (lf 14227898452) (lf 15101321375) (lf 15101321375)) (node (lf 3162407) (lf 127552744914956) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221568645) (lf 3490139) (lf 8191264177221939052564) (lf 13221568645)) (node (lf 123705863905425) (lf 1138788) (lf 111063828348996) (lf 123705863905425)) (node (lf 116561655931074) (lf 139649520484396) (lf 116561655931074) (lf 116561655931074)) (node (lf 136355080093896) (lf 5682263782215928414216) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 385035) (lf 702645114081869848) (lf 7674566195271317061658) (lf 385035)) (node (lf 57727649128457) (lf 981868288362102808) (lf 57727649128457) (lf 57727649128457)) (node (lf 42336231399437) (lf 12482871354) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023635) (lf 7453277314084833198088) (lf 2023635) (lf 2023635))) (node (node (lf 46732801155093) (lf 327687) (lf 936849888300892192) (lf 46732801155093)) (node (lf 35737416622121) (lf 1144000075715411996) (lf 35737416622121) (lf 35737416622121)) (node (lf 12544308434414017740820) (lf 119860189937736) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3383707) (lf 8191048000041778364428) (lf 3383707) (lf 3383707))) (node (node (lf 8043618172539877081226) (lf 1116998269764829248) (lf 7674737338654227218470) (lf 8043618172539877081226)) (node (lf 4362592287) (lf 119853479051304) (lf 4362592287) (lf 4362592287)) (node (lf 15101206689) (lf 139652607492186) (lf 15101206689) (lf 15101206689)) (node (lf 3375405) (lf 6125012668180596998164) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1630343) (lf 3408231) (lf 7674566193072293806102) (lf 1630343)) (node (lf 11208532131) (lf 7084252369413516525592) (lf 130855843250256) (lf 11208532131)) (node (lf 13893181639) (lf 981894675969933364) (lf 13893181639) (lf 13893181639)) (node (lf 129207851638955) (lf 6493929528659879837704) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1695903) (lf 83569594793991) (lf 7674611231267590848538) (lf 1695903)) (node (lf 129205167038635) (lf 9150638986443679940632) (lf 129205167038635) (lf 129205167038635)) (node (lf 6375989323) (lf 9150639005135377612858) (lf 6375989323) (lf 6375989323)) (node (lf 974951) (lf 107761266884616) (lf 974951) (lf 974951))) (node (node (lf 954848893111279748) (lf 102263641554996) (lf 8560199065293870940192) (lf 954848893111279748)) (node (lf 3959857203) (lf 126454307012636) (lf 3959857203) (lf 3959857203)) (node (lf 52232909840411) (lf 1053958868151468108) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293455) (lf 7453232280287582666764) (lf 3293455) (lf 3293455))) (node (node (lf 10805813397) (lf 6711508999) (lf 936849889374634032) (lf 10805813397)) (node (lf 1144019321196232862) (lf 17046683688) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 15772442787) (lf 1144050653250650212) (lf 15772442787) (lf 15772442787)) (node (lf 3424567) (lf 7231844334202947633172) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1106053) (lf 3178821) (lf 7305658332095684329492) (lf 1106053)) (node (lf 14966579355) (lf 1117009264881107028) (lf 909835988728627270) (lf 14966579355)) (node (lf 5570650179) (lf 954857684640301100) (lf 5570650179) (lf 5570650179)) (node (lf 108203214755541699262988326) (lf 936833393143447578) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 352267) (lf 3252619) (lf 96767089967126) (lf 352267)) (node (lf 88253503491431971867082756) (lf 8633850929201975492632) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 128107132035271) (lf 1144030862041055284) (lf 128107132035271) (lf 128107132035271)) (node (lf 110621361574202983892762670) (lf 828750301493461000) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 14026940553) (lf 954848892238331932) (lf 114359544709146) (lf 14026940553)) (node (lf 97318390243469) (lf 864776894657495068) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388905489) (lf 119859653066816) (lf 44535388905489) (lf 44535388905489)) (node (lf 1007725) (lf 6124985642184786214924) (lf 1007725) (lf 1007725))) (node (node (lf 88520954912905) (lf 136348502523956) (lf 936849888569327652) (lf 88520954912905)) (node (lf 1396180759026647062) (lf 426024) (lf 1396180759026647062) (lf 1396180759026647062)) (node (lf 123159933780124) (lf 1144042956669141068) (lf 123159933780124) (lf 123159933780124)) (node (lf 3391773) (lf 7453340366678639755276) (lf 3391773) (lf 3391773)))) (node (node (node (lf 872488965) (lf 3178833) (lf 936849887495585812) (lf 872488965)) (node (lf 87046200935750735069642768) (lf 1053965467436007520) (lf 7674737351848366751806) (lf 87046200935750735069642768)) (node (lf 46734412128323) (lf 1008900881242652716) (lf 46734412128323) (lf 46734412128323)) (node (lf 9076870067985174806694) (lf 5460866824533992112136) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 81000834017453136196747268) (lf 3539325) (lf 114359276273686) (lf 81000834017453136196747268)) (node (lf 126455045701766) (lf 7822320290746845429784) (lf 126455045701766) (lf 126455045701766)) (node (lf 99739700883462732043010058) (lf 15704342580) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1007735) (lf 828753600028393480) (lf 1007735) (lf 1007735))) (node (node (lf 10403111059) (lf 9060319272) (lf 7453232291282698944544) (lf 10403111059)) (node (lf 11879702699) (lf 8633941003393546321948) (lf 11879702699) (lf 11879702699)) (node (lf 5704933395) (lf 954873077803089992) (lf 5704933395) (lf 5704933395)) (node (lf 3187075) (lf 8781325796003048243212) (lf 3187075) (lf 3187075))) (node (node (lf 85231410240267290920763402) (lf 12483387450) (lf 93469628776486) (lf 85231410240267290920763402)) (node (lf 105015911276715) (lf 119852807847976) (lf 105015911276715) (lf 105015911276715)) (node (lf 17114587343) (lf 136353669906516) (lf 17114587343) (lf 17114587343)) (node (lf 3309863) (lf 6124994653782087483412) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074183301) (lf 3375457) (lf 8191291198819703324692) (lf 11074183301)) (node (lf 8264866511433774596240) (lf 15436177510) (lf 127556503011396) (lf 8264866511433774596240)) (node (lf 116561454579844) (lf 102261292744756) (lf 116561454579844) (lf 116561454579844)) (node (lf 16644907208) (lf 6272559592575707807752) (lf 16644907208) (lf 16644907208))) (node (node (lf 1187979) (lf 83571943833624) (lf 6493992588950267789338) (lf 1187979)) (node (lf 1400875) (lf 8634085116382599184408) (lf 1400875) (lf 1400875)) (node (lf 59928820162573) (lf 116560715481146) (lf 59928820162573) (lf 59928820162573)) (node (lf 1728691) (lf 8781442887394336833544) (lf 1728691) (lf 1728691))) (node (node (lf 46732801122309) (lf 136348502523944) (lf 7305766425083811184672) (lf 46732801122309)) (node (lf 11215841098488869093392) (lf 9371900838335818137628) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14967005383) (lf 1053952271081832520) (lf 14967005383) (lf 14967005383)) (node (lf 3260681) (lf 6272613637970259607564) (lf 3260681) (lf 3260681))) (node (node (lf 15944730714125) (lf 109957874253831) (lf 8191291208715307974694) (lf 15944730714125)) (node (lf 106115691405487) (lf 123152013983784) (lf 106115691405487) (lf 106115691405487)) (node (lf 7181475939) (lf 15033204832) (lf 7181475939) (lf 7181475939)) (node (lf 3178801) (lf 7231817312605183361044) (lf 3178801) (lf 3178801)))) (node (node (node (lf 40134926082057) (lf 3539303) (lf 7453223278585886048278) (lf 40134926082057)) (node (lf 11476983971) (lf 8633778871607937433624) (lf 11476983971) (lf 11476983971)) (node (lf 8486430125394151096454) (lf 1144024264971190324) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 129207784521898) (lf 82472499068936) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1140957193) (lf 1116976279532273688) (lf 96767358402586) (lf 1140957193)) (node (lf 8633913991695749628042) (lf 85765396955164) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7449862223) (lf 900825485301841984) (lf 7449862223) (lf 7449862223)) (node (lf 17114783975) (lf 108860778528776) (lf 17114783975) (lf 17114783975))) (node (node (lf 10268893331) (lf 5100699659) (lf 127554087092256) (lf 10268893331)) (node (lf 417811) (lf 136349911810076) (lf 417811) (lf 417811)) (node (lf 12765696389844702937114) (lf 1035947767908483148) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3227925) (lf 7453250294686092181516) (lf 3227925) (lf 3227925))) (node (node (lf 1302559) (lf 128649974611979) (lf 108863462883376) (lf 1302559)) (node (lf 175926223028256) (lf 1008900880973856812) (lf 175926223028256) (lf 175926223028256)) (node (lf 55531981545509) (lf 136355146301546) (lf 55531981545509) (lf 55531981545509)) (node (lf 3359035) (lf 87970862596116) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597573) (lf 3227975) (lf 8191102047635353419796) (lf 1597573)) (node (lf 8191210140627843104918) (lf 1008926172627337306) (lf 936859785516154954) (lf 8191210140627843104918)) (node (lf 13624713411) (lf 1035922479140929580) (lf 13624713411) (lf 13624713411)) (node (lf 128108608643239) (lf 882796794684669990) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1400971) (lf 3449251) (lf 12349259798) (lf 1400971)) (node (lf 94569074278532) (lf 1008889885857579032) (lf 94569074278532) (lf 94569074278532)) (node (lf 114912455598217) (lf 1053962166686400564) (lf 114912455598217) (lf 114912455598217)) (node (lf 140203773485263) (lf 87970057289736) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 7674638256168252833928) (lf 1053928084040663068) (lf 6272631663363885400096) (lf 7674638256168252833928)) (node (lf 95119165653132) (lf 1008892084880834588) (lf 95119165653132) (lf 95119165653132)) (node (lf 12396644407632502292496) (lf 9150593972437638709312) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 14093884496544902529118) (lf 7231790286609372577804) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 6789122479188201341064) (lf 102263641702458) (lf 107763145932836) (lf 6789122479188201341064)) (node (lf 12886417560) (lf 102261292744744) (lf 12886417560) (lf 12886417560)) (node (lf 69825498701903) (lf 981901273710936148) (lf 69825498701903) (lf 69825498701903)) (node (lf 3178785) (lf 7453376395475658784780) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1409392645) (lf 3424597) (lf 7453367392674450538516) (lf 1409392645)) (node (lf 123705863954585) (lf 1144037459110920203) (lf 8191264200311683235902) (lf 123705863954585)) (node (lf 42336097181701) (lf 11543543852) (lf 42336097181701) (lf 42336097181701)) (node (lf 57731273498665) (lf 6272523563778688778248) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 6346382602072256233604) (lf 3441023) (lf 6051252716781923729434) (lf 6346382602072256233604)) (node (lf 22542605918217) (lf 10201169944) (lf 22542605918217) (lf 22542605918217)) (node (lf 1053955576127045770) (lf 1144050653250650164) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1007715) (lf 8560036922513145774088) (lf 1007715) (lf 1007715))) (node (node (lf 14161240211) (lf 116553870016523) (lf 828759099197227040) (lf 14161240211)) (node (lf 11745452199) (lf 7822320292945868685340) (lf 11745452199) (lf 11745452199)) (node (lf 14295916739) (lf 13422395464) (lf 14295916739) (lf 14295916739)) (node (lf 3260675) (lf 6493947545257412608012) (lf 3260675) (lf 3260675))) (node (node (lf 102815008792731) (lf 954868679756480523) (lf 8560081975002093977638) (lf 102815008792731)) (node (lf 104466155454634) (lf 136347495530536) (lf 104466155454634) (lf 104466155454634)) (node (lf 53332689952801) (lf 14630551642) (lf 53332689952801) (lf 53332689952801)) (node (lf 3457321) (lf 7010438369321756573716) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1105927) (lf 3514795) (lf 130851816718356) (lf 1105927)) (node (lf 8265006124671490523280) (lf 16644104312) (lf 122059079008326) (lf 8265006124671490523280)) (node (lf 56630151028807) (lf 105558217064500) (lf 56630151028807) (lf 56630151028807)) (node (lf 59930564976683) (lf 7231790284410349322248) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1695889) (lf 83571944030232) (lf 6494001596149522546714) (lf 1695889)) (node (lf 90067113590792198824411146) (lf 1053925882802765848) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12249124496039062568972) (lf 9371927876426256826426) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 958549) (lf 936849886690279432) (lf 958549) (lf 958549))) (node (node (lf 86321931657363) (lf 954857684640038923) (lf 7453367399271520305184) (lf 86321931657363)) (node (lf 106114751766673) (lf 8634085118581622439964) (lf 106114751766673) (lf 106114751766673)) (node (lf 16577519767) (lf 128656283091016) (lf 16577519767) (lf 16577519767)) (node (lf 3244301) (lf 7305631306099873546252) (lf 3244301) (lf 3244301))) (node (node (lf 1279038238836817932) (lf 116553870311435) (lf 96768432144426) (lf 1279038238836817932)) (node (lf 140200686117023) (lf 128649974808616) (lf 140200686117023) (lf 140200686117023)) (node (lf 6913024067) (lf 136354475212896) (lf 6913024067) (lf 6913024067)) (node (lf 3375413) (lf 84672327663636) (lf 3375413) (lf 3375413)))) (node (node (node (lf 79791760605869319544422404) (lf 3457387) (lf 7453232285785140805654) (lf 79791760605869319544422404)) (node (lf 15235113123) (lf 774702701744554008) (lf 15235113123) (lf 15235113123)) (node (lf 40136939708425) (lf 126450682921012) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742765) (lf 6125012661583527231496) (lf 7315742765) (lf 7315742765))) (node (node (lf 2214731785) (lf 85764591550475) (lf 936849887898239002) (lf 2214731785)) (node (lf 59926672416811) (lf 981870486713860124) (lf 59926672416811) (lf 59926672416811)) (node (lf 16040730831) (lf 1008911876090331200) (lf 16040730831) (lf 16040730831)) (node (lf 1693419988264583272) (lf 8191264170624869285896) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1253401) (lf 116557561364532) (lf 91270471270436) (lf 1253401)) (node (lf 102266595197074) (lf 954857684640038952) (lf 102266595197074) (lf 102266595197074)) (node (lf 14967070875) (lf 123152013983820) (lf 14967070875) (lf 14967070875)) (node (lf 3227927) (lf 8560054939110678544396) (lf 3227927) (lf 3227927))) (node (node (lf 6375612447) (lf 1138764) (lf 8191291214212866113584) (lf 6375612447)) (node (lf 106115691389089) (lf 837764093791649836) (lf 106115691389089) (lf 106115691389089)) (node (lf 59930162274341) (lf 909801899774525448) (lf 59930162274341) (lf 59930162274341)) (node (lf 3506491) (lf 7010501419716539875348) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 155659) (lf 3375425) (lf 90169885884436) (lf 155659)) (node (lf 6375596055) (lf 116554944118791) (lf 936853188446388286) (lf 6375596055)) (node (lf 106115624206496) (lf 864785693166534700) (lf 106115624206496) (lf 106115624206496)) (node (lf 107598678076773038304034852) (lf 675621315817947156) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 7379382255801213173892) (lf 3342703) (lf 7231889371298733047830) (lf 7379382255801213173892)) (node (lf 29140078370853) (lf 83569594925080) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535120437257) (lf 981901273039798324) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826438324327) (lf 7674539163777948139528) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 5436219409) (lf 85771235524636) (lf 8781532969282489057306) (lf 5436219409)) (node (lf 59926672416805) (lf 1116978477548240924) (lf 59926672416805) (lf 59926672416805)) (node (lf 16040714439) (lf 1116998268757835840) (lf 16040714439) (lf 16040714439)) (node (lf 16712122600) (lf 122054918258696) (lf 16712122600) (lf 16712122600))) (node (node (lf 1261025489527668744) (lf 6711312395) (lf 93469494558756) (lf 1261025489527668744)) (node (lf 1387172460461588500) (lf 1144008871808172072) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 999919527894007962) (lf 819276) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162395) (lf 96766418878476) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1335435) (lf 3195211) (lf 7674611227969055965204) (lf 1335435)) (node (lf 53328528777241) (lf 14630838362) (lf 13960151120) (lf 53328528777241)) (node (lf 15235342531) (lf 954857685714108460) (lf 15235342531) (lf 15235342531)) (node (lf 128108608413863) (lf 11812167728) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 42333143932933) (lf 3219847) (lf 7674737329858134196246) (lf 42333143932933)) (node (lf 2751782947) (lf 8633913979596758794264) (lf 2751782947) (lf 2751782947)) (node (lf 8560226109437932765320) (lf 126450683117620) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1144045712696983726) (lf 7231862342004387381256) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1812127763) (lf 1144000076319801372) (lf 7305649331493499338784) (lf 1812127763)) (node (lf 4228259887) (lf 7084387479601361141788) (lf 4228259887) (lf 4228259887)) (node (lf 114912791167120) (lf 1144019866924908608) (lf 114912791167120) (lf 114912791167120)) (node (lf 140204310388927) (lf 8781316788803793485836) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 828750302635262088) (lf 981886979388424203) (lf 114360215797796) (lf 828750302635262088)) (node (lf 1531963) (lf 1008911876090232872) (lf 1531963) (lf 1531963)) (node (lf 15101321435) (lf 123159530176596) (lf 15101321435) (lf 15101321435)) (node (lf 3359011) (lf 8560199054298754662412) (lf 3359011) (lf 3359011)))) (node (node (node (lf 9463472261) (lf 3391835) (lf 108861583835156) (lf 9463472261)) (node (lf 106113677893777) (lf 819207) (lf 7674737355146901635140) (lf 106113677893777)) (node (lf 97926090784102505085681668) (lf 9150638997438796218412) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731139051561) (lf 76974940848136) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 253969) (lf 9060024331) (lf 7231844337501482516506) (lf 253969)) (node (lf 26940786647049) (lf 8634031073187070640152) (lf 26940786647049) (lf 26940786647049)) (node (lf 59928820162635) (lf 109963645616186) (lf 59928820162635) (lf 59928820162635)) (node (lf 679987) (lf 7453250292487068925960) (lf 679987) (lf 679987))) (node (node (lf 46732801122323) (lf 6711214091) (lf 882806692772347936) (lf 46732801122323)) (node (lf 16040583343) (lf 1053928081825824796) (lf 16040583343) (lf 16040583343)) (node (lf 46734814781461) (lf 116561655005256) (lf 46734814781461) (lf 46734814781461)) (node (lf 3449251) (lf 7453178237092054122508) (lf 3449251) (lf 3449251))) (node (node (lf 6862900449933387776138) (lf 12886007872) (lf 8560145025396877279270) (lf 6862900449933387776138)) (node (lf 4362592315) (lf 1053958868151468072) (lf 4362592315) (lf 4362592315)) (node (lf 15101321425) (lf 9150639022727563657306) (lf 15101321425) (lf 15101321425)) (node (lf 3260715) (lf 8559964871516177481748) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1122439) (lf 3506533) (lf 828750302432985110) (lf 1122439)) (node (lf 3422871587) (lf 1144050654123114616) (lf 130855440597066) (lf 3422871587)) (node (lf 12027736546106338197510) (lf 1116998268757737524) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407411962059) (lf 8781316786604770230280) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1433735) (lf 981868290979348504) (lf 6494019610548032061466) (lf 1433735)) (node (lf 129204361732267) (lf 126454038577176) (lf 129204361732267) (lf 129204361732267)) (node (lf 6376005711) (lf 1144016568390025274) (lf 6376005711) (lf 6376005711)) (node (lf 991351) (lf 7305793433487435923464) (lf 991351) (lf 991351))) (node (node (lf 954848893111279762) (lf 11543085067) (lf 7674755349754201849888) (lf 954848893111279762)) (node (lf 105564995944592) (lf 10469802012) (lf 105564995944592) (lf 105564995944592)) (node (lf 135254830006422) (lf 1008922871206674508) (lf 135254830006422) (lf 135254830006422)) (node (lf 3211535) (lf 7453223273088327909388) (lf 3211535) (lf 3211535))) (node (node (lf 10537361557) (lf 119856096297036) (lf 114360618450986) (lf 10537361557)) (node (lf 1144019871287689374) (lf 15704342568) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 15504007363) (lf 1144042956669141092) (lf 15504007363) (lf 15504007363)) (node (lf 3522869) (lf 6493974571253223391252) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 548883) (lf 3522881) (lf 6494001592850987663380) (lf 548883)) (node (lf 14966595743) (lf 1053958868151468043) (lf 936856486981271620) (lf 14966595743)) (node (lf 5033730115) (lf 900814490185564204) (lf 5033730115) (lf 5033730115)) (node (lf 61029808365607) (lf 909811794976522266) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1138699) (lf 3424627) (lf 7305703369191469744150) (lf 1138699)) (node (lf 29140078338053) (lf 8043555118842196099096) (lf 29140078338053) (lf 29140078338053)) (node (lf 114912455614661) (lf 1053958868151468084) (lf 114912455614661) (lf 114912455614661)) (node (lf 13503516619794991923246) (lf 6051252706886319079432) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14026940557) (lf 85767007469579) (lf 111061009776666) (lf 14026940557)) (node (lf 97318390292645) (lf 774704904525938716) (lf 97318390292645) (lf 97318390292645)) (node (lf 53331750412365) (lf 116561118134336) (lf 53331750412365) (lf 53331750412365)) (node (lf 1007723) (lf 5534689831825006821388) (lf 1007723) (lf 1007723))) (node (node (lf 88520954929289) (lf 1105972) (lf 8560081973902582349860) (lf 88520954929289)) (node (lf 1396149972701069334) (lf 123151745187880) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 1843413) (lf 1144040757645852748) (lf 1843413) (lf 1843413)) (node (lf 3293467) (lf 909828289194442764) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1597603) (lf 3391821) (lf 96766955749396) (lf 1597603)) (node (lf 53330676293657) (lf 1144034160575987723) (lf 1071984267011932264) (lf 53330676293657)) (node (lf 1613893) (lf 981879283478380588) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266394310) (lf 127555697860712) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 81000833945388945089052676) (lf 3441021) (lf 8191264178321450680342) (lf 81000833945388945089052676)) (node (lf 88859811084653856798556166) (lf 8633941001194523066392) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 50033081294923) (lf 139646433263668) (lf 50033081294923) (lf 50033081294923)) (node (lf 9372022478413690945710) (lf 8781388844198808289288) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10403094675) (lf 9328558120) (lf 6494001599448057430048) (lf 10403094675)) (node (lf 7449468971) (lf 864776895462899740) (lf 7449468971) (lf 7449468971)) (node (lf 1728595) (lf 136352327729216) (lf 1728595) (lf 1728595)) (node (lf 140204243140798) (lf 6493929530858903093260) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 50029725442067) (lf 102261292744715) (lf 7010528451209908797478) (lf 50029725442067)) (node (lf 11585104751532957909018) (lf 109957874253864) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 140202833862863) (lf 1144030862041186388) (lf 140202833862863) (lf 140202833862863)) (node (lf 3211559) (lf 5682272796012252938260) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000375941) (lf 3539291) (lf 8560199058696801173524) (lf 10000375941)) (node (lf 123708011454617) (lf 136348502524004) (lf 114362363281476) (lf 123708011454617)) (node (lf 954873085387358340) (lf 102259682132020) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16644907238) (lf 5903624711100845686792) (lf 16644907238) (lf 16644907238))) (node (node (lf 385055) (lf 83571943735320) (lf 87971265249306) (lf 385055)) (node (lf 10920940892388331929636) (lf 8634058094784834912280) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 59928551710733) (lf 1116994970222952506) (lf 59928551710733) (lf 59928551710733)) (node (lf 2023603) (lf 7674638242969750470664) (lf 2023603) (lf 2023603))) (node (node (lf 29139004465157) (lf 1105960) (lf 12349341728) (lf 29139004465157)) (node (lf 35737416605737) (lf 954848889621086236) (lf 35737416605737) (lf 35737416605737)) (node (lf 1531287650685190164) (lf 9150566955237920948296) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 3178761) (lf 8781343810401557757964) (lf 3178761) (lf 3178761))) (node (node (lf 1286173) (lf 1116998270033264704) (lf 108862791794726) (lf 1286173)) (node (lf 8523358271) (lf 1053962166686400552) (lf 8523358271) (lf 8523358271)) (node (lf 123709957996704) (lf 9372063002007264231514) (lf 123709957996704) (lf 123709957996704)) (node (lf 3391789) (lf 6272586620770541846548) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1122313) (lf 3424615) (lf 87970996813846) (lf 1122313)) (node (lf 11476967587) (lf 7379400274593406222360) (lf 8781650092559614853200) (lf 11476967587)) (node (lf 15503794375) (lf 109957874253876) (lf 15503794375) (lf 15503794375)) (node (lf 130857656139978) (lf 828744803935240200) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1695919) (lf 83571944226840) (lf 93468823470106) (lf 1695919)) (node (lf 129205167055019) (lf 136349643374616) (lf 129205167055019) (lf 129205167055019)) (node (lf 7449731147) (lf 136351925076026) (lf 7449731147) (lf 7449731147)) (node (lf 17114800375) (lf 8560172030501967134728) (lf 17114800375) (lf 17114800375))) (node (node (lf 1237015) (lf 102258474123275) (lf 8781559994178788212768) (lf 1237015)) (node (lf 3557187603) (lf 9371981903129110954012) (lf 3557187603) (lf 3557187603)) (node (lf 50033349713947) (lf 14227767372) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326223) (lf 7674593209172499939340) (lf 3326223) (lf 3326223))) (node (node (lf 10805813389) (lf 6711509003) (lf 7305793455477668479024) (lf 10805813389)) (node (lf 1581121) (lf 864785690750517292) (lf 1581121) (lf 1581121)) (node (lf 1053968771877191842) (lf 128658296356966) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3473719) (lf 7305631310497920057364) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1138821) (lf 3227973) (lf 7453232284685629177876) (lf 1138821)) (node (lf 12819095703) (lf 1117009265149542484) (lf 936857586492899398) (lf 12819095703)) (node (lf 6644392003) (lf 981879282807177260) (lf 6644392003) (lf 6644392003)) (node (lf 108203214782563847118569510) (lf 101166076616740) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 614411) (lf 3375481) (lf 8781442895090918227990) (lf 614411)) (node (lf 88255274378863047984037892) (lf 94568200896536) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 114912455614601) (lf 1008926169741606964) (lf 114912455614601) (lf 114912455614601)) (node (lf 140203773485287) (lf 7231844327605877866504) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 11879587985) (lf 981870486713761803) (lf 8191291202118238208026) (lf 11879587985)) (node (lf 96768634470564) (lf 900805692213329948) (lf 96768634470564) (lf 96768634470564)) (node (lf 53331750395921) (lf 1008911876358930496) (lf 53331750395921) (lf 53331750395921)) (node (lf 208915397509228) (lf 6272559594774731063308) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 101715631349909) (lf 136348770959412) (lf 1044936279626416164) (lf 101715631349909)) (node (lf 1396180759831953430) (lf 136347495333928) (lf 1396180759831953430) (lf 1396180759831953430)) (node (lf 1826911) (lf 16643981388) (lf 1826911) (lf 1826911)) (node (lf 3440925) (lf 7453367388276404027404) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1409359877) (lf 3342673) (lf 12349243412) (lf 1409359877)) (node (lf 87046201075363972919820304) (lf 15033491552) (lf 108864402407486) (lf 87046201075363972919820304)) (node (lf 55530505150531) (lf 8634085127377715462188) (lf 55530505150531) (lf 55530505150531)) (node (lf 1908841) (lf 5534653800828964536328) (lf 1908841) (lf 1908841))) (node (node (lf 95117487743109) (lf 3359103) (lf 8191291199919214952470) (lf 95117487743109)) (node (lf 126455515504774) (lf 8043681219631762702360) (lf 126455515504774) (lf 126455515504774)) (node (lf 99740291179273090748661770) (lf 1144042956669141044) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974947) (lf 7231871349203642138632) (lf 974947) (lf 974947))) (node (node (lf 12013723795) (lf 5100601355) (lf 7674593220167616217120) (lf 12013723795)) (node (lf 11879702695) (lf 105563585773596) (lf 11879702695) (lf 11879702695)) (node (lf 6107586627) (lf 981894675969966152) (lf 6107586627) (lf 6107586627)) (node (lf 3195139) (lf 6051225687487578062860) (lf 3195139) (lf 3195139))) (node (node (lf 85232590831888008332066826) (lf 1144016568389681163) (lf 828759099599880230) (lf 85232590831888008332066826)) (node (lf 105015911276699) (lf 6711509032) (lf 105015911276699) (lf 105015911276699)) (node (lf 17114587295) (lf 139652204838996) (lf 17114587295) (lf 17114587295)) (node (lf 3326247) (lf 6272568606372032331796) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221666949) (lf 3408225) (lf 8560226080294565445652) (lf 13221666949)) (node (lf 8265006124671624773784) (lf 1144040758250029158) (lf 111063962566726) (lf 8265006124671624773784)) (node (lf 116561655931012) (lf 1035930175722176564) (lf 116561655931012) (lf 116561655931012)) (node (lf 1925227) (lf 6493920521460625080328) (lf 1925227) (lf 1925227))) (node (node (lf 1187975) (lf 83572212269080) (lf 7453223280784909303834) (lf 1187975)) (node (lf 58827831877675) (lf 123155503644696) (lf 58827831877675) (lf 58827831877675)) (node (lf 59928551661581) (lf 981886980059775034) (lf 59928551661581) (lf 59928551661581)) (node (lf 135255098540210) (lf 882806691161735176) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 83417800140907063963435012) (lf 136348770959400) (lf 7453340377673756033056) (lf 83417800140907063963435012)) (node (lf 11215908654132681342992) (lf 981870487385358364) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14967005335) (lf 13422592072) (lf 14967005335) (lf 14967005335)) (node (lf 3293449) (lf 828750301761896460) (lf 3293449) (lf 3293449))) (node (node (lf 18143888187405) (lf 109957874253835) (lf 8781695105466144456742) (lf 18143888187405)) (node (lf 106115691405471) (lf 15033172008) (lf 106115691405471) (lf 106115691405471)) (node (lf 6778806339) (lf 1117015860944076896) (lf 6778806339) (lf 6778806339)) (node (lf 3211569) (lf 7305604288900155785236) (lf 3211569) (lf 3211569)))) (node (node (node (lf 79790579942186610048679940) (lf 3359083) (lf 90170020102166) (lf 79790579942186610048679940)) (node (lf 12013854883) (lf 85772107743256) (lf 12013854883) (lf 12013854883)) (node (lf 1646665) (lf 116553870311476) (lf 1646665) (lf 1646665)) (node (lf 1071985919098699946) (lf 8781325793804024987656) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 2214731789) (lf 1143997877296545816) (lf 8781442897289941483546) (lf 2214731789)) (node (lf 1417261) (lf 864776894657396764) (lf 1417261) (lf 1417261)) (node (lf 14027448523) (lf 9150485886046581620800) (lf 14027448523) (lf 14027448523)) (node (lf 2089207) (lf 8560181037701221892104) (lf 2089207) (lf 2089207))) (node (node (lf 10671562903) (lf 9328754740) (lf 6272640672762163413028) (lf 10671562903)) (node (lf 3959840803) (lf 139648446742556) (lf 3959840803) (lf 3959840803)) (node (lf 12765696388194831515674) (lf 1053962166686400588) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3277077) (lf 7674611223571009454092) (lf 3277077) (lf 3277077))) (node (node (lf 2214846491) (lf 128652189450316) (lf 7674755358550294872112) (lf 2214846491)) (node (lf 1441187619047604256) (lf 11543150636) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 59930430971973) (lf 9372063010803357253738) (lf 59930430971973) (lf 59930430971973)) (node (lf 3391803) (lf 6125057704176870785044) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204359) (lf 3260743) (lf 8781397857995132813332) (lf 1204359)) (node (lf 1318945) (lf 119853479051271) (lf 13557497930) (lf 1318945)) (node (lf 14161584323) (lf 1053936877918847020) (lf 14161584323) (lf 14161584323)) (node (lf 135805726957799) (lf 11141029926) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1663115) (lf 3473785) (lf 7453340372176197894166) (lf 1663115)) (node (lf 11074289796) (lf 83569595023384) (lf 11074289796) (lf 11074289796)) (node (lf 128106595131529) (lf 14630469684) (lf 128106595131529) (lf 128106595131529)) (node (lf 140203773485231) (lf 6125057697579801018376) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1204243) (lf 10469212171) (lf 6493992592248802672672) (lf 1204243)) (node (lf 96768634421388) (lf 85768618278940) (lf 96768634421388) (lf 96768634421388)) (node (lf 123709085573321) (lf 1035933474257403968) (lf 123709085573321) (lf 123709085573321)) (node (lf 14093884496544902529086) (lf 7305577262904345001996) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 720660063086346376) (lf 102259682131979) (lf 7453376408669798318116) (lf 720660063086346376)) (node (lf 16644571321) (lf 1053944574500093992) (lf 16644571321) (lf 16644571321)) (node (lf 69825498701855) (lf 8634058127770183745620) (lf 69825498701855) (lf 69825498701855)) (node (lf 3211553) (lf 108861046964236) (lf 3211553) (lf 3211553)))) (node (node (node (lf 2483134469) (lf 3473749) (lf 7674728321559367811092) (lf 2483134469)) (node (lf 123708011454623) (lf 1144037459983581280) (lf 8560199081786545356862) (lf 123708011454623)) (node (lf 55531042054213) (lf 1116987273641754668) (lf 55531042054213) (lf 55531042054213)) (node (lf 66527500755017) (lf 6493884492663606050824) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 702640716170477700) (lf 3473791) (lf 6125039693076896153626) (lf 702640716170477700)) (node (lf 57727112241189) (lf 1116976278525280280) (lf 57727112241189) (lf 57727112241189)) (node (lf 1053962173398212746) (lf 864793388137316410) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1007699) (lf 8781397851398063046664) (lf 1007699) (lf 1007699))) (node (node (lf 7748434236364146507923) (lf 116557561364520) (lf 7305703374689027883040) (lf 7748434236364146507923)) (node (lf 12819226795) (lf 109961632350236) (lf 12819226795) (lf 12819226795)) (node (lf 1794259) (lf 1117002666804346952) (lf 1794259) (lf 1794259)) (node (lf 3293443) (lf 828747003226963980) (lf 3293443) (lf 3293443))) (node (node (lf 102814874558611) (lf 981890277923356683) (lf 909828290939273254) (lf 102814874558611)) (node (lf 104466155454618) (lf 139646433067048) (lf 104466155454618) (lf 104466155454618)) (node (lf 193520556818512) (lf 1117012562409193562) (lf 193520556818512) (lf 193520556818512)) (node (lf 3522857) (lf 7231799298206673846292) (lf 3522857) (lf 3522857)))) (node (node (node (lf 73735) (lf 3375461) (lf 6272586621870053474326) (lf 73735)) (node (lf 2617548835) (lf 16643981323) (lf 127556637229126) (lf 2617548835)) (node (lf 56630151012419) (lf 954868679756480564) (lf 56630151012419) (lf 56630151012419)) (node (lf 61030076604459) (lf 7453151213295266594824) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1302667) (lf 83572212465688) (lf 7453232287984164061210) (lf 1302667)) (node (lf 90068884478223274941366282) (lf 10201366552) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12249124497688531337228) (lf 123157785346106) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 958517) (lf 12349145096) (lf 958517) (lf 958517))) (node (node (lf 117108257235091) (lf 954857688331354156) (lf 8191237162221244547104) (lf 117108257235091)) (node (lf 864788446912544912) (lf 123155772080156) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 135254830104774) (lf 9150639012831959007304) (lf 135254830104774) (lf 135254830104774)) (node (lf 3260685) (lf 7453205258689818394636) (lf 3260685) (lf 3260685))) (node (node (lf 1279039888305586188) (lf 116557561364556) (lf 8560081977201117233194) (lf 1279039888305586188)) (node (lf 140200551866543) (lf 819240) (lf 140200551866543) (lf 140200551866543)) (node (lf 6913024035) (lf 15435874404) (lf 6913024035) (lf 6913024035)) (node (lf 3391797) (lf 8781343814799604269076) (lf 3391797) (lf 3391797)))) (node (node (node (lf 79791760605869320014209030) (lf 3162479) (lf 7674593214670058078230) (lf 79791760605869320014209030)) (node (lf 1351717) (lf 83566373699608) (lf 1351717) (lf 1351717)) (node (lf 57729796874311) (lf 128649974612020) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315693645) (lf 6272586614173472079880) (lf 7315693645) (lf 7315693645))) (node (node (lf 3288473609) (lf 85771235426332) (lf 12349292570) (lf 3288473609)) (node (lf 24741897609229) (lf 1008892084880736284) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893198023) (lf 105559827775552) (lf 13893198023) (lf 13893198023)) (node (lf 1693419988264583272) (lf 8781559980984648679432) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 18143619768341) (lf 119855827861556) (lf 8560036937906308562980) (lf 18143619768341)) (node (lf 29140480991253) (lf 981879282806915112) (lf 29140480991253) (lf 29140480991253)) (node (lf 122610245066955) (lf 1053965465221333068) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277079) (lf 8781415867995595816972) (lf 3277079) (lf 3277079))) (node (node (lf 2080595991) (lf 136348502523980) (lf 8781587024572645507120) (lf 2080595991)) (node (lf 106115691323553) (lf 8633913990591875072044) (lf 106115691323553) (lf 106115691323553)) (node (lf 107598678076773038304280644) (lf 675616917771436044) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3522875) (lf 7231862348601457147924) (lf 3522875) (lf 3522875)))))))
set_option maxRecDepth 524288 in
private def p33275 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e2a9f2c40d09ca4d6600980d326b21cda9f1c8510f914d7604e935c902f225440b53e184de0c6a9efc12d2741208e402882286270144189826f05314f763b380d2a6b7034c9ad81b4a7b7073c1195391a72208ca9ecc05f01ea02b403c93d7a71e1d7299fc06b267d0b7604a82dca7671b649d953d5869e0fe29e9c141033d1fde45687f6a7a3220c3e353cf822e0d929e6c0ad27971f244288760a79303cc1b253c7821a0c541af48218132043418a8820906f226c40547358e6a20da9e2c5b90a0a15929e1c7c90026214439f53c1862a0d8a158c33705611bfe37f93bf8e2e226445688aaa77b0b3c9ddc7e30f7b22243de53b991021a529bcc0d901ca4de29dbc18d03121012380c6d90a621c023a4c74910814cfe19b933ea76b14b42e053b38dc61bfa39dc73b0f894ec645d8847915a211a98fc5970ac51fd698f87f49137227444d476d8eda034a41dc8ad10754b3e36f836d07051f063e092cf06a54c961f993250fe94ebe1b68380a75b0dc41e883aea6eb042c9ba48b7917222dc99853ab8db20db41d787f51172225c37f53a98222063c04253a789fa03c29d2c5090b714e8e10983ec8e8304243a0534581b2037c9a2538b8dbe4e2a9d0c069042e05ea9cfc19b07fa0444129533983364ce29c5c36d27154e7616f939b81a64d643e15399914a1f029cbc10901094e561f78358a72722543d853918f424e3e44a8752a50f018c1609286a71b01840b9538b87024c341d7538991721fd29c3c0ed07d94e163e1937b06a94b1602492c4a50f00dc03b475b914e1d6a3eac7d506a91d363648717250e222a390c74d0e414e0e36c874d2661208602880bc8f5f0254031826527020b7c3d787b5914e1f0a3d6c06327011d1607c830506a91d0604c804701791cd606987450edd118e3d687b50e6a1d043a7882108c51da63b480d288c7118c03d481d912a20729c0c265055d2bc65738af10d0e2baa9bfc04b25554df605683530eb64dee45387d6a6f301240425377813e13dc078477d912a1df21abc0d30eda0d5c3edc7410fb5118e0028462a6eb02640f593448ef322943bc537385162fda9a8c06126a14dc60be8084a68f01dc06993470e9d4dbe1a1936d80d60ac29b5c8830f194da62478450a6cf0fbc11953658e6a1de40b95363914a1eb29b0c06701094d7e4538788a6bb09bc17a535b8f124d664538766a6af1e7411a535587de138411980d3268e1e720e5c09b03954d4e1f6833908114d46093934f81a61da439dc73b0efa05ca9a6c12d02f51dfe3bf88830f651dce4538772a6971d043da5349808e021243cc8bb115a21e2151c7b501a61d043b6429b8536006c15141cd813604d40e647d581a61f549a3c8a50ec94d1602780bca687036406d83eca68301ac1a1933f84da0ac299ec06701151276026849ca6771c7c3a6c8b70e9a22a64548716a6730444042527f813607323f9c4590ac90f9e371927e87cb0f9c07583e48e971d2c3f9530da61a1fd299bc27704f21b5a99ac64b0e0d1c062a588410e021d263a488a0a66706c40ec53318dc64c4297ed2fd0fe94cbe44c87df915a1f7a3a3c89b0e8e202c1f9532d86960fca995c11904b14c5638b85c3262a22aa994c85b0e9220341fa5327a56e00c2992c74d100d4c8e3758720a64308bc1fa531f8e9a201c1fa531d87ea0e4c98dc8070fd322e43f453198b7e4c5e41d9315915a215a989c22b07e94c4638687208fc31f841fa874710154c3e45b930d91721f72985c38325731c5c95c87e0a6131b64380530786d60aa41c8488f911e1b22982c797107b227441e4845908a22e43c953038dde1cb2980c83925ff22e442252fd9172225a97dc7470fda0e4a97cc6c91092227444752f7877e0f041bc82f2a5eb1e5c979c89d0fc14bc6015802d0bdd4bbe13e834105e54bb62238013102a229439952eb8b7e14b644d889d10b1148e29180dd0a594ba637583cf07213e667cc830523e14b9e138826f07854b961df83c3013a09bc19f82f2a5c70f641df52e180ce044c04245678846159a96fc09f09fe108c26152dd83124b6e0968164a5b3186c36b52d79b0e365c31c8d8ca5ab3c0423f8ef4a5a70594015829ea5a30d543d692cf914a1f52966c0d901ba16e437b8564a59703740768254a5934afc2b252c780da1be423a52c580ce04440ca8086a587220c3bf52c188ea189630d86250dad4afe10786f70b714af636d860725771c5c43192b9913a22ba95bc27104e61b5a95ac6f30e0d4ace088820b031e094a958c50901e14abe36586d10ac54ab62cd85c284bb0444033819b0109095e12e80d904ad4aae03384a101114aa6377870aa54f172c952c4fb0a554a8e1b292a181d6096294fc0670226022294ec067093e022294dc11708020d9294cc33b0d59159e04f84ff097515862b386cd0ac14a4604f841d25214a5e27c806d091e106c23a449d80ce045424e8088a52b083c2e584fb0b714a4e0338115093a021a948c4f709754a3e38b83f3115622b4404528d8e2212cc33d928b8ae24a2638b8845250f22e445452858db21bfc300889910c322b443052838e2212cc2bb451f8a3e148407852818db21b8c38686330c6a18dc342927f8dfe1c7c93ec89724f722e445b5279827a072293bc6d90dce1c0293ac71306e20f1c1d642b984ea0cf415c527385520b3a37ec6d90df9) (ReplayFast.packedGroup 6 0xbec0e9807b280611dc286852722cd405e03180770066059275cc3271d32516472147b185f651421a9c093064e46c475c91351eda0ea407f81d3006a0bec9e64143a3ca3e0c105832700d202543d88fd921be3a147a3803704ca03fc16082fb05be1f143e187c9112a229c42887530fae1d848dc8353015a05f40a183cd02f600b48a047b1812a3e0c105832700d208041d4901704ca0b8c3e288950f6205ec0be819123b51ec619380950752099417187c3114e1d9c3e288950f621d4c39c8063040200b408f9405237e03fc16080d327021384304904303aa00dc009807b08be11dc23a8f9ca08718242708f21006a004c03d845f08ee11d482151bf9cbe07547215017812a3db480b82fb0246075417093d103693e0e105806903124d3205fc0bf23f12006049812303a206d23ecc069041606440bd8019023e43c205fc0bf23c91f462f580308f1f1f8c44487d0817f0214a1d8f83017e1f641ac8e8521961e3c7ec818d21f50d661328095064e01a41d4939705c61f0c45387d7100206348a58edb286203f41ac4801864e4b6a3ecc3271d72437c89a80ff04020ea41f891eb202e06348df40bfa3a202fc74290cb0f1e3f6409681f128691e3e16080ff064e06149438753112a1f641ac40bf84ca018c04a832700d208041d482e30f8a1f0c3e48895114e21443d887670fae20043c7939726f204b40bd8219017e03fc16080d3270249a41f89168a4d3182407680eb04020c9c1e983530e321a2c17b93450d5a073c93485a1037102fe10c80d9009e080419380991d323bf408183f101a60f4c2d080bf03714e5e193809504ca0ea417187c3114e1d9c3e288950f621d4c39c820100c6048ca0281d11d3203fc160803701a64e04009807b09c21824205845b08ee11d48b05379864e025413283a905c61f0c45387d725b7397c7f880ff05820d628f5c18503a240b63c482329f0702541938085287640b41328f8302fa06440c491db112a1f1417183a921f5476e3a98edb206646e607f9286a283099403180950f8a1f0c44a88a70e721d4c3d88767002601ec9c080d308b611dc30484e108ea4422878c10b0132501405fc1cf017d40b6a1d8f83032246fa7c1c20b00d205ec00c81ef0f1b042c11bc099017d0216a1d8069010a43c48dc91db012608041d4833104ca0b8c3e488510f1e1e347c191eb25b645040e99405024640b40c58236a5b701a4105818f02f547ae049811f025a06d40ea902c8f1b4e5c8f54085a8761e3404291e4846f4de40bd408b83e629a2042c063064e01a404a8265282608dc96d8f47219603e417d81fb05be1f0c45387670fae034ca2282bb058643ec86b91110326012c042808b28b7045424c910d09ca442296dc265064e4b6c7c7914b28b303e417d81d328a1515e17d8f8ea5b70c9c132945500d2064c96d82bb02f603649bc808528a6012ca0281232005515608f812d280a514ea2981d303a23c82a29cf5f03aa3fc296dc327012a09941d482e30f86229c3eb92db05f63d7c0818358a5b7064c193809507520b8c3e188a70fae51147af80f928a2075496d80491fe1514604a83a905c61f244288761280a00040565445864e511296dc1cf1ebe075496d8ff0846f08dc9cb90fa846f099404a8063064e08041d482e30f861f2445388510ece1e7c3c79451280a06e408f8123272e0c9c03490332296062c08183f1046e05ec06982190b324882a28c10900d24e5ca08944ba2960744819544582060fc41a9541380d2082c0c79412a8670bec17c8f66a80b025410083a9286606d23c6c3272362437c04a820107521e3489a8103280a3db417d81d305c21f2442887610f1e5112a02d397237d1e2604a87a30f3e220c45387c70f1250129cbc04700d24e5a9bdd37b0f851e3604a80690416063c0bd80250032047c09690170f1a3db407c82fb007a07549e6d3cd05c11e3608880bf022202540e781b50f1a220c3e3944b05c1513e0238109289b0264a25c2f7018151268cc804b288f09749025445815a00040da544387de0e72a20c39d22954dc6023810900ce4dc299cc04700ce4ce487d543f824e50f6030873aa87750ec91d5365824e07fc07f806326ca4a1aa1dd1d1071642b2a1cc093039e07ac0da943782463f02a1ac04f02c950ce17193d1a7a21e32a18d1eb05823b6aa17d1bf285b0e2c84c482b900a20aa970c04b25c150460249410a8571d643c3c8a50f0d50a60868364a84f00b422a542585164a12a11c20b01e150860bb8564a83f11bc2b2539ba7360b8a949c04d25255076033804b0111506e023825c8ed71dac069539783264e5aa0cc04b04b9505e08d84f901e1505608d84fb01e12c9e1e78b26a82705ec00c93a8a823062c042540f86760d923bbc8830eed209e4538826a81b027419a80f0897f027c25f540b822e0952a04c33907d9130e04f84c2a80f03740778362a80b0b8c00681b4a7ef4fdc1e95403806a02c2a00c0dd06c920d69c787c48a3720d428d53c380be00e413093c305c51dbe3b780d2a7ff0bdc1b1417380be060c0b953fd81b203ac1b147658eca034a9fdc2f706a90a8e15182ae911b22b444686c8a7f3017c15e803900ed4d969b2874e86b30fc41ac53f787de0d92401c88310054fd606c93f381d60d929f8c3ef27df0bdc1af53eda6ce0d7a9f5c40127d30c541b353e78efa)) (q (ReplayFast.packedGroup 6 0x51a417b945ea8d301ec8e8943b020e3be406380f304ca0c8c16f87c50efa3b6c10683fd24f2397c091946928fb173412d547b84ca51ec93c8e5ea8f70c8c75482f905be1f143be80c702463b6c9c2946983224e34738543b81e6011ca1d81eb046d50eea1d946923a151e637b872aa8d3099419182df0f8a1df406391db031e066c8199099282f048c9c65411a3a20994191809500f65044a0b8f5f1d320bec16f835327c60fbc3b0946728d25102a3bc12d02f5519e7af945328ce3fc2a0bc2650646505c72182fb05be1f149f1877d0ec251c47c18e7128eb07fca39c127271951c672191bf28ce397aa2bc80f0e2d505e969811128de5064a0b947128ae099404a835307de51b2a0bc18f1f1e0bec1328323282d51c6a0c8111041a099404a825307de515c1a9546f84ca50cca28546d841a51ae2c8825aa82f0b7c3e2877d282d519e01e80aca823474403d941128ce3a648ed94698332452aa33c265012a0834085937503d60bdc1a983ef04a606540cb8edaa823474413294111d3204240239465a89a5142a31c29928c309cc33a541da2c2125ca0e538184ca0c8c17c9380a8234744a08810b28b20bdc17c8ea900a2517e0f780bca8bb1ca41a383eaa8b30994a28c32327015046a1d9410a88b4aec302543b85ee07bc3a05435868e03c2a08d1d104ca0c8c16f87c50efa506c023903302464504a089098a82f40cc84c8123282307fc9c65367806e07dc03c87550f464d9c1ce48b3892222caa02c0512807043c11b53df815a000c16f53d9a5fe16642b853cd83ee074401b80d282e71de40b953cba8860d4a9e1c26100724ebe16f883500ed4eb6288823491730bec19180951172000c1a953ab863629f29d4c03f04c24e7e0569397a7960b7a9c8d43d05bd4e2e3be938ca70b0ff41ce5383823209529c0d38505bd4dfe38b880f07e9107e210841f0dad4df60f7937b80a21e329bcd3a1026e0f0c1f183e5068e4d3637b93498b561caa9a2c74f266b1de49c6532387024bbe1c892db8fd21f723d4c7a90f894b4e0888195258301249b052a783aa49a2951c89310b616fa94fc4d91066224a943c5cd0a5549e602781eb0f1949a609188ae8e77081c39d435386460d4a8f5c32d28a122e6048937c8547018c15147218e1a1c8245ac6e7275522ce03692c0916302549e1446380ca118a457c32d280922b63869382915702449ec43e78e1a0f9a453c05525a5229608b92a2913b044c9a4489580da505a0b9c1f902e5224604894028f5f0cac3d7488f8e264e2a444c7132759221e02a8298910b1c34991407780be01da03ec05f00f901e602f807880ff017c03f46658e1e1992331c70f0cc5198638786608af31c442bc45758e2215d22b8c7110ae1180e36d86028c0b1b6c30241b5812606d2058c091016102d604880b485bf025416f41b7812606da0ddc093037502b604880ac896f025c25b446180ca1182233c06508cd119603284648373024c0dc42af80c60aba25ac097096902be04880ae8167024405943858dbe0e121c1c6df07050e1e36f83868a9f1b742a7454d8dba15322a5c6dd0a950e0636f838085c70254171471d8e1a1c721d6c713075915de38885768ae71c442b943b38e260eca1d8c71307610ebe38983ae8e071b6438145498dba152238fc70d0e3d1c8e386872285c3025417046078db6181a2ffc6db0bfd180636d8600910701a4a08487f913a223a437c89d10dd1fb644e87ec8f7722743dd4863913a218a42ec8ad112120be456882e8f9f22b43e74795915a1e5239cc8950e711ea644a87a88eeb22543ba4765914a1d92399c8a50e652046452887e901f204440747ff90221ffa3f3c8110fcd1efe40887be8f3720443cd485b90ba216a426c85d1099210642e884090672174419482590ba20923ccc85d0f311066444841890fb222443e4871911221c2418c8891061219644488648e8722e43a1426b917209aa43bc8b910ed21ae45c886a900b20144434853900a214a40cc8051031214642888848f5721443d547a391061e8a39bc8a70e6d1c5e45a8716912722cc38b489191561c5a445c8b10e2d204e45787168d93224c36447a791221b223a1c88b0d911066409841884d71e9c13540138e86004a39fc73f00251cf639e80128e731ce400947378e6e004a399c7330025034e07e805f01a520060fb8800a3b704240239360856301ac15851b18dbe4eba8a0c067275144d6106939ea0871bc499a4eb98de61c2a3e4c09d25dd1f0e02c929c8f83046495344bb813e12ea061c0990185030604c80c0897b027c25e44c1813e130215ac06b05690ace03582b2856f01ac15b42f5813a0bd2178c09d05e10bce04e82f288eb01b423a417b80d205ea043c067010d0236033808c817b026405e408980ce02223d8c09b24f1072604d81c8838f026c0e34767831a4f7a3a9c04b253d143608a937e857301ac15c4359868e4e9a03dc07b24750d4e3e082de817f064c902408580d2011c9d4407ba876021405f807b23f1050e034820b032205ea03dc327028601ec86f8e851e8e43ac86582c101220bec13282df26f6511203dc35300f64792069d39100ed01ee031820101260c9c03483a904ca0d64a2a82e302f61f143e187c901b203b444a88a710a21d4c3b387611d7203fc069807b0f623e8a03dc2c101fe018c0498fa3006a) (ReplayFast.packedGroup 6 0x994a3252d182fa4744132832321be01ec1e2878d1d0a432ca3781970322435c7ec906126ca014401b91b902420bdc3a78751017a4e643b981cf25a1513e8e890df289e525e1608efaa89f474413290df00f60f14a188103289e3a14a4a8fd9009e1d9c830818328de514486b82f70f8552561328323030a00dc8dc946f0e9e1d4486b936327321dcc02887ad05be0b8c37682f7111e0dc405e83af039e1fe40ab87ed02420e4aa27d43123a201ec3d2944f0032013c02893a10f6e06140c18fc0a89f513c3b394832927060c8565483a9062a24a2c90b0a90751bc8d2544fa87a07dc08182650646025404c87b7119e2a24a2782df28b30bdca31544f80c61f143da938f27ba46e482647b7a8de1edc0e89002a87b06148255431a3a2099419190df00f60f143c68e85219608341fe825b04a649e40e78fd926f200dc8308181024251bc8dc874f0ea24e643b992d185c6223c0ab50dfa3f2437c8f242afa5a20aba86fc04702120c8c8e8826521be506c865936102fa06640c98fd9289e418409082df03f250f286fd1d121be011c084806f0f4a0b0c04484a124c9437e8fc90df23c94d5e3b293568a371d9428d50df808e042404a83232862437c886806304ca041c8ed808904ba064c865906103f2513c16f94830f6a0b0ca2c5483820e5142a2cd3dd2222139424c9108a8630c8c04a80470212019c04c807b23a21ecc03182650206476c0be8199032642cc0fb87c50f8e1ed43be936b0f4650c49ee5395868e1ab2858c10328b11e969ca807b23a21ecc3d281f72162520c0be87671ce2049c027938104ca0c8c9c8548380f647443d987a503e201ec8e887b30f4a09940278103012a02f417b93caa7030bdc8aec1f1017942c60278ea983324d823d2c1f704ca0c8c8ae817d1d52042472f81d10246520c3d24ea9a2ba05f408181f704ca018c19180952162397c0e8812329024e041d38ea900a251c48595485a71a4f9c0db547183ee1f143e387b50efa4dac3d193dd036e08d4119859907de3bf41f287291dfe13cc9c68ef1286b156c73850b182fa02641328323008e064c85890b3a89a0b7a858c067020607dc0318323012a1f143e387b50efa4e4c9b587a327ba1eb42709431286a07440918235036e16649c090b104364e3485750b180ce03c41a3938d20ea42cc286860b216150d6a398fc0a86307dc82681d1024608d40db85992862086c931543189c203c41a3943109d2499aa18d38d21554136270904909ce13a48269051043650d29cac1091df51e9606c80db020607dc1f183ef0466036406d83230f4a1e743ed9395291145768ed8efa8eef1ddc39e47c3a8c62a223d9d1d104ca0c8c03d878d05760b0416187b30f863d7c74c9129229645b417d80f900960b7c9f1876128ce0664453933d039e127c056804122b91f0e16182c1057609943e192d328620ff49f2c19707391f0e19187c31f1e40cc17d80f903aa00f49cf47c386464f9416f93e30ec251c408380f90f86390c7b3850d1f4d51c6a38825d283244d401994851ecd4f9617d94332832390a3e1cef92832468a3d9c2c305820aec1328063064602543d98e992252452c8b68109008e476c0448199032614343e184991fe241ac8b3915d22c2048c0ff93e48f671ecc08582c3057609940318323012a50c48c99223008e4b4c8a080890a1a1f0c819909909324874906812303fe48549f2c107008a4f92a48c1eb291f065c129546984b6173477c47b3a8d2066c3d95487a90e52029bec02105311ece15d82c126fa3aa23c6c78d0f6647441328fa301fe523617d9450a91701dc01a8f8ea91309949cc82e3290f0e9c1f153af85f600d49d7536584ca0c8c16f87c5271e4d92a42c1cf01591e363c69168a9070e9ca40c1b527a20b8aa3fd16709d2139c8b7872922d51e363d991d100f61e34a3f921e85434adc150547f82fa042c10683fd04b6094c0f5947ba6f2517e8259441830242b2a1dc5071c57106c23a478d8f1a38ac90f534b82ae51040ac4e2b9c5601440cb819128764d2c3ab9364a87751bc085826500c60c8c04a87ad0dda4d943a7875127321dcc16f82e305ee1c4c1d580bd039e517c091803702ae1ccc0ac86df23621774a1d545f8ef251d47e05365a372412a715d46f232651bc0cb819120064d9483a478da8d251ec028946f04ca018c19180951c5238ac93c878d2066073ca2f547ba8d2464ca37c0ff06460be49e15469821608341fe8e1b84b638662c882528f6f09940318323012a1edc17c90031c32386ca2fc123237200dc3a7875126c64e6439987730f5a0b8c2ee815702b21bb41d59441a36250ee29994118e861f723dbc0ff04ca0c8c9e182df20061f149c791b88f674744132809500f61ecc0be94110f6e3d7c17d80f906a60fbca2047b782fa1edc07c93851f1d1ede0be8265012a50ec72182fb0f6d50ee0be811128de50760259360a82f49943069256a8231ecc9b88efa8f6f0d4c1f7839d1db51ecea0880f90f663d7c72187b728323e3a3dbc0f9063250cc7c7819b152d1ecea0881070196031c07991d1064601ec04c943b1d32459c0339417225250743d687b30f6e4b0c402868f22de0d1c27e80f1042e51cc835541d8a1a45b4306941ca82f099419182f905be1f148a5877d23b606640c98ff1282e41aaa1dc0f323a201eca1d947b00a2))) (q (q (ReplayFast.packedGroup 6 0x48c8194aa7808a47440e78aa7289e33ac7218e9903a2397ca19c04f046d33ae67594331f2933aea2881cf0656099404a80630e820bdc16f83c10f6a4f746758364a8b7019c0cc889c99d7099419581cf0e820bdc16f87c7100651441f791db19d6455c0e8903928b306649024ceb89c20cac1d483d30e321aac3398ceaa89f2a9c0e791d10656099404a806322823b8c72183a90402026417187b527ba0e2c2708e71284701a4a115141a3a20cac132809500c6019c8a08f950752080417187b527ba0e2c2708f310416063c07883c111b145061958265012a018c3a0804705ee0b7c3da914125660974a26d42d24094506023809900ce476c8a0823b01e213849ee93cb840207fc84f4aa7839e4744022833b27564f2c7718e990752074472f83c10ce62a9c1c58e71031a3b6a9e5d45106760cac132809500c64f2ca268f951f52514c1d4804905c61ed49ee838b09e63cc47ce818b092e021aa26c1cf28794f2e19d832b04ca018ca2693cb1f415136a28833b039e0cac132809500c61d0417b82df078219cc3da93dd289e5132a28c20103ee455aa27c4e924820ea4675544da472459c1c581d12156220c8245433a8a6220ca195431839e1d0405e8e99009e074472f53ab808a0cec075832b04ca0254031943104b24eac2e5944d1dc63bfc77e83a9040213d49cd544da56650f4a21cf9528670e2c79853ab81d6094c022833b012a50cc9e5943d1dc64eac77f543d808e08daa19d2391df24acc0cd942ea8630d6c2008f8f0e823b6a9e5c0951f2a3ea49d5c3a9040213a49cd53a9865e1da29c8c1170a4d4e062e58258a6f310047c1942ea6cb0ce49a2c3ff06c94cd62e688a4a5cb086c1f1528b80be1d949e1859906024a2a968c00d0e9e01dc0008003115d00361d4832d0f0e4e64949800d05c54ac61ff8339278d4a4e1d4820103694a1e19c86aaa4cb0fec926c33906c943ae1eb80f0a14719d4139829ea09f0ce410d94148f530ce408993c0852f098416f87a9052d1aae35686ab205b179433a502583ee40b21acc21700d20d623cfc75b0f3d1e9e20f845281a700d40e980d2883310643d34e25868e4ac2022c045243d388e93384f524c522e64419098808b01148fc47b381ee1d543d1928f04651e3617f93a8861300d407a939e80f70754091803501ea0994049832b00c601dc3a7875126c64e6439987730f5a0b7c17186ed0bba0bfc1d5934a808b1e3403d91d100c60c943d98103008a43ac7a3809504ca0bec16f87c50f6a4e3c1848fd90ece41840fc93dd11723a141608035030601da45cc32521d63d1c13283091fb20bec04a8103009206649e582c326c24cf4a2d91108613040c0eb803d250d011602288b91eea0c240c28183204a1d9c8444309806a074c7118e25058207dc08183c501a601dc3a787510f0e1d6c3b980ad06121c5c3ff904f204a1d9c844812724ea06d2827c1231002055c7d3c36d075922e619282651f4600d4972408ba3624c341d64045a3ca022c02243538ece3c82045c08b1df600cc0be8fa303a601041a982c3267a499424f924c86a7040ca2188b881170c941328352808b09940fb809302060c94031808b05860d4c01992d1266a011417d81d3007a010416f87c70f6a4f8c3d193dd0ec208d4059850f1f4e1d9c0cc90a3252642aa7d3d049209e0454955404580663e9c79881930ece4cf4790849f008a3e5a968c32504ca0d4c00081f71f460bec9c84353a5ca3e8a045c26506a6022c96893359c8639c401e87671cbd4b46968876703323cc417d93aaa5a3087ca2981f3266a00f4798819314d1022e1a98265043e0c949728e431e62064c3b3945301150d4e132832500c64b441a9812703ee024c0818e4305f6074c16f9481074e51c21a9c03304ca024c081934503320d4c18c943314f90d4e0cc8352a68b099499a803d1f454cd6081948d1e414b46132809302060c949728e4325a209940248199266a3d9c1a9c39d15120fbca2c8352a66b09fc17c831914f94b9608181d3250d4b461328103043e0c94a298fa3250f0bec9cf47b3a3a20c943c6807b0f6643ac7a390cb04ca0bec07c92871d0a0b04a285287a83244d486b81cf27511ece3d991e48f1b1e348fc4771a66a1dc43ce8157046646961c087df10120fca86fd2b7053d42c69c68e0fa5861cf25cfc10b250d1e363c691e497274d149fc47b787fa042c10687a583224de412d478da1be4744a4b878c83e3043c0f882368f1b1e3408791d121be01ec1e28b930f4a3a14a4a8fd9009e1d9c830818303f251345cf47a58f1a043c5c991d100f61e943db87672926013c0fb810f27022e7e081810f04ca018c191809505be1f143da938f27ba01fc27084770a4d1edea1e87b700a24d9417b946317cd2e4e96894308f1b474486f94970f191f0e39486ac8f1b513c08580f323a2099486f807b078a1e343e18e0f1c223a148588fd90ece41840c1946f28a2435c17b888704e209cc33a92e51726223c5cf50b184ca0c8c1e2818523721d3c9cc82df05c60bf41b883af271222a23e1d44f02161e348e8807b0f4a1f0c0be946f21620bdc14d91a482e705cc3a747c38f861d9ca4987c3009e520aa32c02f08a11f0ea1e80f304ca1edca2882f700a21f0a3c6c78d2195513e8e890df292e443ca2792d102fa47443d29465009e01443db54658206) (ReplayFast.packedGroup 6 0x3403d832b04ca025403180b300fe0b8c38983a9075638c47ca803500ee1d3c3a8875526c61d943ad87730f461eb427086ed083240e47c1915703a602bc11a85bb0a1e14a491c44198f0e106203fc32b012a018c3e287b5271e4e4c9ee807700fe1eb4270803b006a11dc22e86091f2e38ac7ce40b3808a4744006807b22ba48148ae832b0f3a117c8ab8e331c6202cc0b7834b202e40e40c68a83233e466444394611511467e195826527f21d3c9b193990f5a0b8c37683ab0726466e98d83f2a02f0cac132809500c6048c01b81d100ee52043a787510eaa0eac3c393630e661dcc3d181b70f5a177411a85370dda4a2c9a5445f813201a41958265012a018c10593752072048c01b80770e9e4d8c3b287330f5a138422f80f124660cec920855b09ea48f2059c3ef0166466c80b8f9501a6455a80bc32b04ca0ea4968945505c6073ca2987c5271e01dc01a8f8f031a405a8cdd23b22bb0cac132809500c60ea496882e3039e1f143da8821271e4e4c9ee93f900ee01fc3d684e1007611dc22e8609233638ac8cf40b3880202cc8ae92048833048c0ea8733036e02bc0ac85dd08be14dc21a8418a2bb09947c78f8317274a9c81940b3880202cc3d9c31500a20302059d205065609941d482e323261f149c793f880f70cac132807b213e0ea496882e3039e1f149c793f900ee41d401a915c80f74f2c195826506960e2c7188e3300f6455c0598f95006a074c03b830906061eca059d3cb0716049c5c9919901664fa203dd3cb071648140938b93233238cc71880b327d23e5403d93c3a7ca40e2059c3ef06560994059909f07524b4417181cf285a1f14200938f20d64fe4069907522bb208479840b387de0cac1c592050802455c9e6903901a63e54059879d85ee0c549e191988167013c8ae400da3a2011400680b31d0a044c19c879d06c94fc69b290caa7b343ec9d5c1131d511e761fd90fa81670cac13280b301b2044c08681171c863a640e981f70f3a4d567388edb0ece37f472f83a7024652023cec1f706720cac132812729020e9c1f183fb1db502ce059879ca44339c476d891d842e0fec3b38dfd1cbe0e9c17187c726d620043d28e988f3b499476d474187f608343c481cf291e46fa05fc74106bd02ce19c80bf01424d9405982172166488444181f30f3a07dc8a5479d86561e340338265012a018c8c9804b22964d543ce823307de0d7c17b90a305be24743da80f109c24f729aad399226948863b890b383264e8400c936081674d94195826500c637ec059921e8ee3074c8a540b381420ce404a83fb1d520d7ca2982f705be1f1c3da93e30f464f743b09467015a02cc11a803d0082143c81e849d20911cee0e781d504a6065481940bf865609943b8873b017e3d7c0fb888328a63c840919481074e3e3c6fec21706720fec1f140bf842e019c19c832b04ca0254031809928c603c4270914b03ee02fc3b6876b039e4f8c3d1823327e20b7a39dc32b04ca018c6fd8dfd1e623e3c093833907f60d7c17b82df1d52514ca40873b074e4b947d24ea980923aa26fecdfb24ca42cc84c809900ce0ce4195826500c6049ca4083a71bfa086c910873b226b4ffc16f4dfd865602540318dfd229542ce9328dfb06560994a1882f705be1f143be9473213137f6078935507c51cee093873a9bf707dc0ff906a8ee31dc40428f8f031e097400c93a08ee31dc40e787891e62011c12e90988f1308341ff8339065609940ff8127290d1dc61068339226a4264195826500c607fc05f8f8e8e830bdc16f40bf80ce025404c874101e20bdc270939c801b47441958265012a018c02280bf0226043408b811b1d0a3b8c74c8e4328a23be41d481d30f125204171800d046a00043da875927ba143c05740bfa3a20cac02280bf22023a143b890cb154e3d1c1c590611bf61e3486b92e1032643ea6fdc1d711063f62553c38b20c2518c87d477186561dc40e793391e8e0e2c3c6906121ae063c970477187164184959840121f502fe8e8832b04ca02540318045154e42cca2893ab017e37ec6fe8ee31d320ea445791eb0f120b8c0958303046a1f1c3da936b27ba22a49ec81b8817f0cac3c6834b287e466497080bf06561e34a288265213e049ca4083ab28b2427c093915728a240e401e8770a87f0cac3c68265254e0e2ca1f88832066400c0c992e0a87f3f0483a92e1033242629d5c0a103a6514c74c91570716220c83550b384ca06248598ee3254e0e2c72f8f831ce142ce195878d28920994953838b2166063c97092d32005062605081cf03aa450477191bf07164de4738820b0312094a8a0d14120720124a235141871642cc959840126f240ca859d2d31f812a9e8e8832b04ca02540318045154e4504a2890b31dc6390c74c83a9071602643c482e31ce208d43e387b500d24dac9ee81b909c2166477e82190ab603c4778833b09e63bfa859d1d104ca4eac8e88045289e42cca319204a167513c84f832b04ca5144023943f2165513e13288af0716048ca279463110640caa31c06703262272a27cfc128b642628a0caa723a2099402291411dc6390c457838b024639c472f820b031207ac9bc8252a2832a9c8e8826522824eae7ca88af0716048c79888831e41450655391d1008e09749d5944f22814eae023825d154e47449d5944f83d633ae9028265115e)) (q (ReplayFast.packedGroup 6 0x1e968a581052439030602380c0810b0fec19c93c880f700348e8804500f602143d28e250f66390c07b8e988f674eac3d947a580f6474400680451df6516c3d247b381e60e2c45c408580f601148e8800d01e602143d98e29a5a63b6a3d9c0f3275610040cb8e430f4603ec1059468810b050405081eb01091e960798883289902168a087a51db501ee8e88265001a03cc02280850b4201ec58187b319d52c0e5818123115e38967ca80f722ad2c0e7f880f71e411ecea31923b04ca0e2ca1b88ae80f74744022800d01e6021403d8cea88c74814132878680f747441328045001a03cc04285a1080201ec0cd8463041651aa2d0cee324d2397a03dc40101e61e8ca0d94190336023403d944301f616848cc9239057e128491f45a184ca0e2c0d5446381e6066c0c4c40127e6094a03dc07b063a0d7a042c08528a6118c1c585a10ee2518ca254085839e06243d2944d1f1e021476d47a583661e8ca0d94428f473b8c1c58e708ee3397c0e88e988b4341ac0e88fc088c740e40e8915686a74b9c14f40d38b2605a203fc10d0f65003600691e480f74eac08980eb067601ec0f98673160501ee0cd8e1a801b4744022800d00f601fc88740b382360d9203fc33900fe07dc059914b022e4d12059c07f03ee07fc1a982bd01a60ce4195826507f6118c7af80b3202d118e1fd807f03ee07fc1a982bd01a607d419c811706be0bdc3d2826506563cc4715830903aa3f02069c0d323264ac48a5435380fe080c0fb81f506720cac132846306a637ec7af916b006a01dc3a7936327321eb417183a707da1ca48b786110ab645821a9c46306a601fc0fa833906560ffc7b3446386a601fc2d08771021a026410181f701a207d419c832b1bf645ac03490251c4a413c282916f22ce4584308848108c61eb22d0c1f703ea0ce419593f90e9e52241ff914a86a701fc0ff81f703ea0ce419583fb29121d3c9fc8077006a00dc06983531e61034e1fd8339278e41d43db912880ff0cac132809500c61e8c03f82bd058a034c7c79193244600d471480dd022e046c8a5921d03a61684184920d05ee016414e802f1c621da49c7807908ee1142718c4e909ca489490a8621092211d2714c33906ca0ce41ff914b03a64ffc18440d381a60fec19c80950eda4f8c71882de81a7499408d80dd07f60ce40698e2903a6405e1848e3185ee0d82714c11b022e037419c916d22ce51fc27484e522de458431086ac81a73e8427484e71f523e94394928680ff1e8c80b8265065601fc16f8e3105c60f14389834b1f1e452c06983031c524a3a80bc7a31c620ce419583ff041a3d9ea44874f291538c6132832b00fe0b7c17b82e3074e0ce41fd835f172703641f147a386722e4c71887550f463d9c15e942907de0fec8c9914b27b620827b3c32b1c621d3c132939905be0bdc17187130eaa1e8c7b3914b22ba40cc7149016a2bb0ce4086804f017a073c9f6502580d2085c0784f679c621d3c195826527320b7c17b810d06720fec1af4e31821a0ce49fc942907f64f048c94b9387fe0ce4a144771a562464a03dc07b221d06e637b85ab0e5d01ee00691d1008a01ec0868117023606e491d45a1806a121c269807927ae02ba0dcd4510656099404a806307520b8c3e287c70f6a01fc9c7936b0f46200c9ee82bd071602cc94981b9023e000409180790ee22e4c2d083ef1ece452c9d6921c972741ac9d690aa8ee33fc49d690488167514c3b88f3103a641aa03dc00d23a20cac132804500f60af4059820128a24f2c8cc9205080206cc9f581cf1c623e52059c00d23a201ec15e832b04ca01140598b93233248147ca902522ae074c18482f70535409620093c31c670754718c30905ee0d9a5c9c04523a2003403d82bd01660cac132809500c60ea417187c50f8e1ed49f1938f26d61e8c40193dd0ec20e2c2708b931c6238cc0968771252606e400085a100f20fbc23b8f671f1e452c05782350a2616ec292921c9ecf06341ce4771839e3d9c81287711f1d409602a8f97825a06340b24f679ece074c8944e3389c23cc4835803503a608d403c85bb0a2211dc29290aa9c63514c9498001024601e47908ff108ee02bc11a85130b7614948244b93a3a209941c58045001a01ec15e80b317264de47c18e2ba7ca42625c9c1ab04161e1c2008191110f51ac0d9478797263e3a0d9c20b036510667b392a7200506ae79892a71f8102ce05987b3233102ce1958265012a018c1d482e30f8a1f1c3da938f26d61e8c40193dd071606ac20c8787252606e408f8001024601e405985a107de4fa423b84e1225208d42dd85110a56468a2d0c3a9204a0f4c8a585a1031a45ac3cec21902f502ce7f8900304660c540594787839e208489481d12866400a20cc06909c2026410580f1067610640e792930002048c03c847703d6138482884e9173e412220cc20b1042464c0d9c4010322094a0d5c3a920ea208418a81cf287241ac11980b387de0d9a03dc00d23a20cac132809500c6011403d816f01660804a2884191f2a00d403b874f0ea24e643ad877305c60b7c0d581b305fe3e0c0578733233240e420581590a8a10d4918845f80b2115220cc2011c6638c4a28832b04ca0254031879d26ea40e4091803700ee1d3c3a8936327321ccc3b987ad05c6177437683ab0356056429986c90e960e4a059c04523a2) (q (ReplayFast.packedGroup 6 0x125c3c341ab80fe045c0be840103560834a3d825a8357100408b817d28fa082ca20903907163f0203fc11702fa01fc1ff81aa8833106484c407f80fe0994902878702fa01fc902849784ca0caca169033041605ec091801921e110660c0903280ff045c0be840100fe06ae1068e1a80ff100408b832b04ca01fc0d590391c663e520d5c401022e05f420c81ab08c7082c44344198302412a03fc401022e05f403f8019083240e40c0909f041605ea20cc32b04ca05f41d4820108320b8c07587c704a64dac1c5860d287101fe200811706560994031807f24761066195826500c605f41d4820100fa0b8c27087c726d60e2c20c820b041e42ac27390ae8833026412980f100d250e203fc33b2476080403e90f102464124274905080f747441958265001a011403f807b1d0a3a641af8edb1d0a106408d846324ca3b8a231c41902360cac0fb826500c605f41d4807d07160b8c73887c7025a200c21284631c86074c9ff91ea88c70cac096842500d2138408d809901e2086477e84f51dfe1aac38c93f6884b03ac0bd44199db63be420c8ee306720cac0fb826507f61d9c738812724ca03640868e4303a6521a20cc1f704ca018c03e84e709ca3bf4778838b28690d7e74c81f71cbe1dc40bf93550b4101ee8e8832b001a011403d835f27b2118a1afc17d02264b040be92e1065609941af817d25c2044c033889d26c20234a298017092e106421290b3209e158203dc045001a01ec8e841f582fa4b0203dc1f502fa01ea0fac32b03ea118a3c4d1db03e5118e0be92e121963f6486b817f20c243eca318f4703ae1e320fac17d25c20cac132806303ea0d7e9b894530f5107d60be92e10226019c04a889d26c2514c00b80330832109419c83fb21660d7c6fd82f705be1ed49f193dd0ec24134a3380ad02fe3cc203fd1d1001a05f4022811700fe07d496987b303da083410587a283eb3bec195817d25c207d486b8463039e1e3499c8f4688c705f40c490fa83eb05f49708117065609940fa81cf08c633ac1ff820d28f9118e08b941b26ca1e220fac117031207d4129820d287a118a0fac3ff23b6118a03fc045022e47441328063001a05f40fa92d31d0a3be403f87b303db07b412947b387fe4de477147a99f1e1e348c941f5808a474400681f51db6011400691d103ea43ec022800d02fa47440fa81170f521ecc23183ff28d91ece9b8800c8f5305f408b937108c60ffc106825283eb0cac0be81f51d0a4b84a0d818921ae3d1c0e7878c83eb0cac132817d0f523bea03fc1f5041a083c771807f1df91ea608b92e128364d940c481cf0f131064212cf950f1a466220cc8af0832048c3c68f208313045c0c4432d84ca3be48869049243a045ca0d93651f424a9c91c41b3884e109436b407f89ce01f604a832d07524e6a03dc113258100368f2910f001a01ec07a810101fa03cc8e8804500fa3d7c7d0807f03663e547c7820d07fe1d9c0cb8f3104a6073c3c441b387163e0c798407f9e42048c03f8f9507fe02fe19c80b280ff099445781cf071606ac0d9878680fb003403d810101fa03cc8e8804500fa01fc05f87a907fe1cec90f407f857a01fc9ba81eb062a464c8d18401266902fe03e800d00f6040407e91d1008a02fc8ab83a9071641ac8a5818d07822a0205fc1eb1f0602fc3d7942f24091ebe20081970b9a095a05fd239071642aa03ec00d00f6011405f807c80ff01fc89440bf820203f405f87a9a2ce1d068a5849d867203261fd80b2817f03cc9b2407d801a01ec08080fd23a2099406280c70192018c02280bf22ae3fc48b383a9024600dc17194810f8a073c9c793930e7220842059129057a01f43d6847708b618240f89160817f01ec8e88265001a031c06480f3008a02fc15e849d240a40cc8c983a9024620840e79480893b1274091874100fe46623a0c265071622bc0e78821036641d224ec07f200502fe006807b0202031406480f323a2011405f849d2066048c01b920504ca018c1d482e30f8a4e3c9c9873900fa1eb4205847708b618240f892148c1b09943ec449d81e6040405f840101e617341b2829781de14a20f8c4f908e902fe13292392092048c45781cf071642ac0d9921c80f7003407991d1008a01ec74280bf220207c47a380f727e107c69ec80bf22021ea486b804701e64ce48658105221a07c415f92ab222107c68658105221a02fc88087a921ae3f6402190fb0f52435c0238339019203cc1fd92ab093a0d7c888910305ee17ec14b40bf81e62a9c7a380fb01ee443486590fb010b50640cd808d21ae125c25082ff2212444430682bf0f5d01ee00680f323a2011403d8085017e07c472180f71d323b6c3b387411ce107c69d592d30f6502fe04281f11db61d9c738812706720fec13280c7017d1cee106949083e303cc9b2945b2296041490e80c1809e07c2042c265019203cc0608085237e390c07b8e990f124882042c0850e761eca44ac89501ee04147d048959ebe03ec8b347b39f1e03dc8a5473b810a03cc1ff820d0e76063ca3592b28e7708341ff80f31f1e1cec3c490988183030472f8edb01e60324063812304ca0ce41fd891d1ce202fe9c580c901e61f1405f446590fe21242b840c181320ce413280cb019203cc0239365010a476c04484770342085c3d288950182128417b82df0f8a207492b941708c9) (ReplayFast.packedGroup 6 0x3f1485a908d05c300f419182fb1ce20b843e293e3271e1d8476780ad03aa39a2738c2fb0cae4b7c7b78e770cbe39c27b7c03d1d9e1d443ad8891015a13240ea906086ab0d5476480911efe409c7ed905906460bec0ff8127271a400c3bd84ef0f6a3dbc8244f7f81223dfc7e7902b03fe049c19487d69eff024419182fb1fba07fc093938d20061dec27484e30f6a41447b7c2e10cae4b7a764cf171e4e3c447918095064607fc09387d789d2400a1aac12106aa1f5c7bf8f771e760ca4274809303fe400a3ebc121012a0c8c3eb81ff271a400c9618755106a39142748e48906b00dc8dc8ecf26da3dba3ebc3231c723d247a780371d9e13a43a788110d221a4e32b865f25be3d1a1aac8351d923e8473f8e8d06460bec27490170f961ed440287d70d260d5430482a9056639f280bc2dd04ca4db473e500380c24d3a764c03d02423b2480b8e86906b400c41a501783aa07fc17d81b5285602b241acfa1223243b480b832905f609948dc883505b9405e9b690e0a00700f40908ecf0e9e1d5c9cc87790fb64e3406781ff04c13fc617d826505b9098687782fb04c20d5486c82c12682438a767d1b900f201dc24382c726da45f48e58e6d80b20a7a71fd02f1c7e017c900909523ba3e1c8fd90f509d20cbc090809503aa07fc9ad4e3f9d0238fc7678e6d1daa3b0404981d5024607fc03084e9065e4d6a7d0c12103aa3e760ff938b0f1606d2130c26105fe0b7222bc3e307ca0d1c9a4436789fe115a1b0c36701b60d827c2d2f310153d9e65c8f5f972a19146554eff8a124a6277ec5d30c013bc6435885e82db216c460416782da00640b34ee3867e0faa76dc39b0e15115e2118474889b113400e84569c670dac3f383809c6321044494e2b8b361702355c6790d5538a641d88610bfe1b0c2a44e25888613721d8c3c90761388e29d85529c370dac1e783929bf7222c43e866499d71fe497992ce96070bb41e14aa7878a0efa540c59b0ae9247642088a1261122e6424889d907a152a1d9c6c7076522563719308910f2264984481b90ae216441d889b0a961ae49844803843e142c2e247d9906e0fd23e8c15303b91f1e1e283f48f6f4e243c947b385da19c23d7c7170d6a4c223d4c8a906da4e241d947a585da0ef23d1c36d07651aae04b80950d551e7e9df93088f0f024c04887418456076a39dc84911364c22355c5d50cc918ae29885768c1b0cfc1dc93a28b43025c277876489e3026408580f0892f0df400c829888c708cc3cf80ac87a7014c11b438980aa0a7a1afc11927010cb63ad881a84a7040407a80ff1f0908b62f2866e843b47d423e91f083eb3ea43088f9c83db084409a81c683d716043d841ab8dee1cb20c4c0ad0f3e08d20adc113009a4a72064c265065646e43a7939905c61c4c3a88773006e02fc09086dd0dbe056a063c211031a05ea05fc2c128de0cac132805f012a00dc8dc81210e9e1d44399936327321dcc3d682e30dda0e241c585dd111e0ebc0ad87f90a6621fa042c0ff05820cac13293ae80ff0cac132939e80fb03ec02084d3016101ee3ad87b527bd01168f2800d008a474403d807d01fa040407a916924c2487c887807f1f4607ac3d7407fa8be3e8c19587b70c1a48ea03ec07b001a05f4022807f00fa3a14865806701ee22747a3407d80fe01ec8e8800d008a01f404280bf1db601ec07981f5001902fe063832b04ca05f49d58e99045a02fc7388767025a3b8c1d482e30f8e200c1e9871902f603ac07682191dfa1c6c3558efe817f4eac1c5849d1dc50216195826506be487c0be806701e62274a299265160501f603f807b001a05f4022807d0f4a22540649463020a3be203fd21f00f6474403f80f31d0a506c7a380fb010a443203fc045080201ec079800d02fa118c03e807b01e64744132800d008a100403f92d31ce202fc0f6407f80fe3f040d59365254e427a03fc17d024e01fc4579365247501fe0e7818880fb01ec006817d008a01f410f8105112a01fc77c407d80f600340be8045019201f403d91d1043a011203ec07b001a05f402280c900f64744006804500fa3b6c9b8825280fb03cc20093f301e64d9403e421d843a38a2129d21d01f63e3a10ec0f3275610047388ef901f6390c39d81ed87163b8a0d5ce7128363cc2064ce99112a01fe033889c80fb03cc132817d065a03ec2008253039e1684a0d8f2124d23e5203dd10f00fe01ec8e8800d008a07b4315807d0f0e0ce43a081830192426203ec00d23a201ec03f81ab247607b424b80eb01da0874a28826500c601f49318e2309e2495c2ae872f0d55125e0be9477092d06ae03f8045001a474403d862b0356086424b47718bda1f420d5d45106560994031817d0ee2156c91d925700fa06ac2799267067602ca315c62b03da1dc43c3c767243d18ae0f6832b04ca018c04a94510f0e03ac06c8497043218ac91c923d09ce1db49f191348c570994031807d24c2139c9314497892e524c3d146298c5218ac36b47a3871641aa3c3c17d28ee1dc6a499168892f455c0c1909e83db412c0c29168835701a403e84e102f6009400c811f28aa22bc08681cf01e20d6c05e407fa21e011400691d100f601fc0d5811727e6045c0be81ec83570ffc0d544198bde1b5a0d5c40126f2481203fc11702fa01fc0d584190416125c1ff947c892f06ac0be920504ca))))) (q (q (q (ReplayFast.packedGroup 6 0xd4369820d07fa5174282806d03de0d540c881970d9e0da436a83c506420d0c19c80d11f72425c848909320f242140ea92950cbe0f7c3c6807f092e41ca068c17d01a20d7c0e780cf1f8242240ab907c81a33f0c845907f03aa055a067c0f5006a05f40e780cf0eba4e3c03b8079058211dc3e0907e819f03d401a8505015e02b426682fb210e021484540bf832208341fe86d50d9e158c205906280f700ec07a8035041a1b3c36a81910aca158c282806d01e607bc1fe840b032e05f408c807b017e1324064832106860ce4067874f0ea21d5c9cc875b0fb602bc0e7825908ae0e9c13090f4819f01dc87a82c121c503261fe86d50d9e06442b1820d0c1e159403685050b2e087c1e283eb01e216ac12c859313be26ec4f385310ae60fd4407884e817f0464369820d07fa5174282806d03de102c3078355221d01ee0be81970daa1b3c0c885630aca03cc01d81190da608341fe945d0a0a01b40f7840b0c1e0d542d080cf01a21b240e782450d2616e41f1871906860ce405f807b2226104400640bf8a0a439c87680c9010b123c05f407b81ea00d4042807b1fbe43dc87282fb23721d569eb80ac80f703d401a86cf0daa197c3c6807b21ba435403f8497a56e0bdc24b407b81ea032417d929700f618249dc4085a2324384879865f01091b26106945d04b20d7c2d5910d21da44641f5865f06860ce4870808521e51a4e10683fd28ba141403681ef0da60d5433b8597043e09142dc83df01e214a488690ed22323854709865f146a27dc2e184cf0d23216c449460f841a1a4a2d0c0f500be024430786910eba1d643be938d02423f7c7e78fd9065e1682348c35f039e03d401a8505017e11dc24780af00f21d3c3bc938d02423f542668fd88c1f3f6c88690ed22320484197860e823303d401a805f01220834282806d03de0ff4a2e86d30d9e07fc093938d0ef64b0c9af875504a601e42b5847706aa02fc08c86910d920fac1f185ab074e09640e78f9c8d930c8419c876b23ee13bc8ff4691823200d407a812703fe4e343bd875b01221a447d081d5074e02bc1f184c9067247e208cc12703fe024408c86c90d23412c814905d065e1a42364c03501ea049c0ff938d25861d5403b82c10ef61d6c7d081d5074e02b41f182fb068646d208cc03501ea049c0ff938d25861d5403b82c705821dec3ad81191f4207541d380ad07c60bec1a191b2823340649a09004817f172c292403b841a1b3c36a81910aca158c282806d01e607bc1fe840b032e066c3698119017e1ca401d46918202138c801460f89de400a129c20d037606dc1d381cf08ae09620f7c09d067e03c201dc17d024e07fc9c6878110a21dec9af8093041a517412981cf1f3a06dc1d3856b07c60f94190834306721c647c381ef0076392471e83551c86197c277869086ab19c496f403b824e07fc9c6877b26be06dc2b592c30eaa024c07f900306aa00ec01b8f271e3a13bc9488f2086ab03fc03c84770f81094e106945d04b20d7c2d583eb06420d0c19c8f8703df4e34961875503de392472281070fad07be1298ec923723dc205fc11907fa1b5436781910ac603cc2b281970336183c1bc936f0c1e0ed4106840b28ba01b4282817d06aa1a4c05f834b067207ba349c5a70b1a0962307c20d081651740be83e307ca0d0c19c833f0b661ca405f40c99fba43bc09090e323721d3c01b8061012a099406484110e66444c20791068823197c88740bf9e763cf47888e391e9e38147018f390d2602fa205c13b076e49fc2d983e483df0834a2e86d306d20f141f583e301e216ac2d983a7076a0edc04f82590cee073c2058f9d03de38e2205c121024e3c420f7c09f1f3a3cec7a78f47065e104208cc20d07fa1b5436781910ac65174079856500da14140cb819b0da60da41e2811903de102c71b8f351e5e0ce41f583e301e216cc1d383b5076e027c7968f290cee3cc419781230823197c51289c5131a27dc25888b12349102e07986cf0daa06442b183fd06ab083439441ef841a3ee4787833909e1046610683fd0daa1b3c0c8856301e6065c08c87291e1d04ae03b8751012a09940318e071c1201dc3a793630f5a1824376860f0c160e4c7e387eb111a04ac39b840b082211d42488fbe8233064436a86cf0ac61594282806d01e60d2c08c833f06860c8410683fd28ba066c0be83c506aa0f9422b85b304b207bc20ac13b24fd07be0e786cf0daa15941b481ef1c6e3cb47958157806e017c16091b904ca1d3c3a8939926c61dcc3d686ed07261fac3a587df0fee1054a3782e32362055c09183ae882b025432b870f0bb64b7c856865f1c1a41943648123082a1cca1aac1910daa1b3c2b1820d07fa51741aa4119841a0ff4a2e86d307c60ed408c4355876a0e9c1a586cf0daa06442b2806d0ac614140cd817d0da60ff4106811906420d0c3948354906b46e484047298b921ca2408c40f0e6e1d42394c1ef04b10d5671b8f351e5a3cac8dc82650e9e4e6417186570cbe3cc42bd92de82330ff4106821f078a13c40788f351c0237fc796809f0cee3cc432f89c5063627dc4b2868326fd03ce36a86cf0322158c2b28197033605f41fe820d01b603cc08c810b022e0fac1f187190b661ca41d383b5076e0de471f83551cd23c3c7968e371e663cd4191883509d21d3c40886910cae197c96f8f309cd3) (ReplayFast.packedGroup 6 0x27404c831d072f005c1c6c027053d01162678921136a05bc02281410eaa264a022c9b5008a0dc40b786d90e2621743f583968603027c04d853f0b66161a17ec71310b9011617e89b50d2605bc070809f0132027404d865d0636204433a85e50ce61b442e8838d0b0e0384013936d013e026c04e87c1008a1b9c1b886d90e260e5c4c987eb0fbe1fdc4468381075e0eb42b7830112c1204652c87c18cfa25a232ec9b505fa1a4c1b8816f01c2035404f8099002e02746fe83ff06c60c7413f90a3072e20443f594530fbe1fdc1c083ad0cba2632349c02501be05ec9db802508ae050c1fbc09901360fda1cbc6e707250bf636c84cf136a1c4c0b78099013a0dc43738397121a0e4c3f587ed0fee2174405927507e60d2c17e831b12010e5e06f80e107c6133c4da802502f6035404c87c1072e162412c8457031a102c04d90f888af026404d8417882e115a1cbc3970d251f06373837102de1f023ebc6e70fad227604c809d07523de40ea9028882f105c7f581d51eb11a4e4da84cf12321b9c1b8816f01c2037c04c83e313820f1c3498393082e0ebc3fb87ea906b4bec45e445788ae4312413c7c30725123e3f3848e8f6b026404d87b51fb9204604c809b21863cfc0eb8fd08faf0e4c98487c38e96228a3e0c1b1075e4bec3fc47b5a19e075c7a547a7804a005c0b5478d8a62152c42088a124ed1e061b6930a872f3e0c01280df02f606342678919072e2702364c59b0ae5197e01a807927ae2242267c9b5004a037c0bd865f0d92133c01280df02f6164c4da816f01c2026404d83c507c6090c0f981410b1a1b64389809f013a0dc4373875512fa25dc4c185310a9620e442087430f02174433a898c8f031c4c33d88928eab1b9c1b8838325b60e4a364c09d013643fc8f083a924111a4e3738371078e4c7232fc099013606440c681f2899f009406f817b0b2626d438980e1013e026432f821f0486050c1f18eb91402285c4e786dd078e3e2c90283f5099e515a32fc02501be05ec2c98099013607cc0a0818d0b1a3ae45008a2d142e265c29892cf0fca21042a6844314a1183e0eb81d11e91168607080d506c513be29884b7913a204a24bce310a91123e45186fc88af3f4c0eb8f40882f07440e98f1a882307547b143f7a1f23e2c0ea9030872f02641cb840b078e0fda205cf8b03a645121fbc3cf137206e44d5822b229d0e5e04d90c321f208ac1e383cf135606e44dc438f866e0d5213ec27b04fa1b5a1c6c5090f850d5613682b28647046c294430380c6097c3994295857a097c14a42e384260ee40e342e1841a03c2130c11704a7083c0784157a422121c913412b866a0d8a08cc20d06720ffc1f140f98c86356a079c63f0c72355a068c8b7112d01ee034807a819f175430240cb80b21e9a064c1ef01e2026c1e140b58992131478e40b1810a0e8a054c6d9014b4efc93b40858de60e74385407b80da158201dc38f0d760e5a001c3fd00060e72008c05502d100360ff81270369000e36986cf0daa0ff4106819b032e06442b185650a0a01b4079945d081607bc01d860f06aa01ec0018e851c9a39fc746803d065e197c00680c906860ce473e8e8104ca03e417d93970161003628284c9099a3a1c0428e82800705f40cd819703221b5436785630aca03cc10683fd28ba102c01d860f0da6141403681ef06aa01ec73a836903fe049c9c6877b0f6a4d7c129800d000600f472a8e671cbe0cbc32f801101520b7a006c71103fe049c9c6877b0eb60284106850500da07bc1fe945d014a032c72f8ec7237e3e8405a83a705ae0f8c1a1800c819707fc093938d0ef61dcc3ad882700223e840ea8159074e02bc05a86dd07c6032c07c834306723b0475982ff05ae0e3425b8417269500460ff8127271a1dec41387b501223954733832f0cbe13bc25b9003002203e41718e57074e02fe19c83e2814b0834282806d03de029472f84c9099a39840428e5c814b049c0ff80911f4207541d383e306420d0c19c80a51d823b1c07c84af200502969c6877b0eb61ed404880a5015a400c17d84af1d99029605280f91d9a3acc259826505bd01ee36786d50322159410683fd0ac6141403680f303de065c01d860f033605f403d80bf019e0344926909481a3423407a86d50d9e158ca2e85650a0a0da41e28119068609dc068411985f60c8c07a803502323f247da82c10255046607a803503aa1d5441a40d18daa1b3c2b1840b28ba15941f183a705c23f12067c0f3007601ec05f820d07fa1b5436781910ac651742b2850500da07bc369840b0142183c1aa86770b2e03441f583e301e216ac1bc82590b2604641a5831b019e0bec4b0896512be256c36e85312519033e12c85052112422c067852508de0aca08cc20d01e61b5436781910ac6159403d806d0a0a07bc08c9085093a422a08cc20d01e60ff436a86cf0322158c2b2840b0076065c307807b017e03441f585ab04b20f8c2c981cf06f201b428280f128ba07bc36983550cee05f41b4821f078a04641c787ed1016055c130865f21220ac483e4261a12e0ac4841415787ee271208cc0f5006a02441fe83c50232055c7e4865f1f81055e13286cf0daa15942b185050246055c848849d2155055e02f865f212e42e49c88477091e01e440890a4823303d401a807f144a271450883030e221b7494740d181ea)) (q (ReplayFast.packedGroup 6 0x245434948d98dbe236248ac95314aa0aa404c809d06360c744c9834b04fe4ef48d8490d85524712384c25d0c6e243448a870912a629543208a60922b24344a98a550c821bcc530490d922a1bc448649158c6e0974384890d87562982483c81325e60e02480c85d0d7e152a349c6931369238e37685db0e991a4e34988e314c123fe209935891cf009c9b648e384ba3ae246fc6910b81234e42085488d2725a437386d90e261e7c341869291a31a1438f43019fd23f440e98f1884bb0c04530825d136a23444b4489d913a0e0a468c099013a1b9c18e827f132646c444ec7e711464c22421c099013a0c6a408c6010f4f21943f1475586d605241c144ef86d60e0a12ec25d1369102e37c941e853b21443b642999fc2074c789425d860229840228099013a026c277829d053223fc12e88110f4e162c4a08939036202ac79d425d91fe0384013936d002e10041fe825d11ce06c44a0858b0f4e227446f4299804e0bdc00b829910860384013936d002e027404d90d322ee1d5420591828eab0274070802726da0fec3aa484381c2009c9b682f701aa0274143884311a23ac416383632359234604e82bd11c639ac1fd838b1d85210e06a801704ba3aa4408890688170b04750825d10850eae4a9864514990a7607082f701aa0d8c1808a61004e0bdc00b83ab11a60a7420543ab875623444808909913249da480c7df0702264a47dc58904a9239e070802726da027404d905f21b60e2c87448e3857a0aec76048df8132027481191d9235e3dcc76181d5058223fa46cd2b92361210e421892091af22643ef91b091a7026404d82ff05f23cf2468c8d1050e0a444a448d1925e0a244c448cd8baa1802408c09d102223340e981d51fc923364088099013a3c5c0e88f549087026404e8f6503a64472349c68113e113be04c809b0742090c0f9814102c2163427792cf0fca1f9c420869313be1ed44f346938e261b6442144ef8e261b644bb897d13061a0c2774301808a0384013936d0602264c1cd80d307fa10042c986928eab4614838838b22ed1a4e04c8025002e027401381690b1a0c6c14c8755128228144738961029a1a4a3aac36b0eaa23644d288b3829a0e0c447c4c70f691d561b58755111d22c60a687b4911f4b3c1c0888f029a234414388d2911f24fc143895e8eab1c4436f87e70eaa223c0a689df1086257a447c7e70e22237c46988438d061c5a3aac7e510821ed449f895f0d270a1c4808fb28603009c012837d073601141808025002e0594071802908af14ec3798e230aca22cc383430187360c0422b869311ae054c4714693829605244be4457919a241c0a6891486030c04012839b002e0594070802726da011406f80d5134a245422b82550b121a4a22bc93f0736238c06a801726c2026404d88fb1086060c7314301804a0e6c00b816501c2009c9b680d526c2011406f809d0136115c48488cd120e23fc1b883830fba1f943f488410eaa210c4478e531c960e2c72d854b07da14c41808918911f0dc40c1888f07261ae42a548439fc6393c7d8838b05823fac1fd8fe68eab0e6c012801702ca027404d83fd120222c222bc0250736005c0b2845712e20dac1c187e51082210c3aa4901a0760e2c80d48438b1226a43dac5310a951d5646c80df01aa26ac12a875488af00941cd801702ca0384013936d01aa011406f845710861a4c12a87b503621d5450e48fb9f5e3c3c0e98fb08d270114070802726da1bcc07180290e0e1a4c0dc934d0b560ff42b085cf0c42125423a4693808a038406f809d01360fb434988b1911e3ef2349c09b20760e2c34981b11f99223e7db83a91f5d210e1b8809b11ae239c1c181b10fba3ebc7e6938907160eba22bc39b004a005c0b280df01aa162412a88430602038406f83ed08ae28fa421c0e101be1d5418083ed11f6115e1e884568eab089c7fa45578a96133e1c184c78fce210a069c099004a005c04d80d303e5102e04c809d01363cdc86982fb21a90fde12183a0808b038406f8099004a02740bd89b5099e01143aa84c707ee0fb4180840b1bfa0e6c4ab8997124a28b40d8888f04fe0a1c18c896a8817011475c8a6087ef009406f817b0aae3ae4492809901360fdc87c8f830815155e1cd88b11249131e3aa8045099e26d401280df02f605bc07080d50132027401383e306e2131c458892511fe0df4483855707261fac3ef838104fe0a1c480861986ca0c622abc6f30dd61bb4495891b26061cbc38385570b87186436b44c79d7224344e7892506e21c4c06f80d5013e026c4dc87ff075e06c4516853f0b1225942c382591476280445d88c10b2e08ac42e885b0b86131c8ab49b98136230c4b28a2d036243e24b2c09f013614fc180858714ce165c442490d8dbe265a458c191031a115a3aac045099e26d401280df02f603541e28965116224340d889b90eaa06e412c89bb1d7206343da49bb878e273a3fdc87d0ff526e606f802502f6256c0228a60921b24941e3895b1219259601280df02f60c043aa895b07a2299a4adc39b1d7122c651683c71d720e6c4e04045936a01142b788b1078e272a458c0df004a0f140bd80e101aa0d8c45848b7911621942ff48b18806064420348118132027404d8f3b2182075c7e747c190fa198a3aac3c707a2274a349c3d114611976070809d01320c6c06a83648adf) (q (ReplayFast.packedGroup 6 0x1ac0349217239a429c4dd83fb1c413b3e40f81cf03ae01b47678f9e82e705cc8dc4ecf81ae005411b4ecd8eb602b2764c4771c8b03a406b8e450a553b1e00a937c9d87025413287369d8300f40ea81589d7b05643ba878a9d63008c00a858f089d384e23f8e128e6b0c943ea451d8e6a147216bc2d724e93a863a487029d1b1f9c1c34e878daa1b3c2b44e858456171240fc81f1cff165c03d4e778dfa4cbc1c14e5f80da397c90c8e6f8902489a734d2490912497a724c47d090649524aac481090649aa40fc477103e25547248e6f090211f473492530b8e493a739d0e303a63dc2738c7a70c0d39be40f8e491cde01b423b9259090e39a49244e6f92aa171c73747ad86561eb2737c06d24b9392640f806d00ce392477a806708ee3c0423c8e691dd939ae06893b29cd3008c00a8551089d397e0338ede85470aec1514e4992aa39162e3807a9c7f1bbc383436381ce035c1b14e3d9df213347224e39a29a12048a4495592aa28da71bc6bb070538d644c87df09dd38861c592349c3f4964245925e903f01b4823881f12aa11dc70f89ab090238844da90049c4301ac80c82bd1285387e23b881f08fa163c0118015089e410240fc0671cc509a613482670e85001e40f881d25861da4003938c92ab16ec4aa4e158fc61ef41684e1388f63baa702c5d50cf218024aac95508ee03a406b852b1c09383636886cb0ac9272e4e58ebc9c0b27e40338f0092ab381431b89f91c022552701c5d30bfd255670189f908ee04a407480d700d6008429591d30712469c15e89549c131be450b4e0593f211dc07480d700da381429592589c0b120c4fc847701d2035c295926a9c0727e423b80e901ae380c70284830a56415a703c7df070d38164fc847701d2035c036852b2089380e23b81290ca9380697587029bff11f49074dfd88ee26aa6adc023002a114a561cac3219207547ae4ac383ae07447a24a6783063f1252ac06d00d241a40c08fee94a31b8c38e4a3f80ce01b477a49f98a2627e251dc1ff26a128c637b8a16944b226450ec7df0701284614591b0940b28147278e3503a63932502ca051c76075473c4a0583ae074471c49c185221a04303493391b63b62498c2a9126524b6508893a91b71204243920a865b0cb40574129a56a04a45028931125a236a498ca050c9624b44e08a1c925b253c498892d00d600540108eb9053e28c4512917d08020b1c8dd4a31857a0b045188401231924c65028084925b281407380e501ae01ac033801500423aec75c86f3125a096c74e83651da20a7c75582bb1262233a496c067003e005451d88cf125a285c0b4893b029a398a51dc06b00ce3aec0348e75002a008414f8eab05763b441fd8a3587163b92094ca0500ce04a40368023002a11dc75c8a3b146a3bd423c84511dd928d6036806b00d2120451a90a9239e0ff41c592369477039406b825b146a23cc07280d704b6019c74e80691cea007c00a817f147e398a51ac8f300da01a424090a903064592502ceb90736252e4a780e701ae01ac033801500420a7c4a58ebb1d560aec51d494b81ce035c035801500420a7c4a5917d058e29424a5c0e701ae0af41608365231925161b591a4918f50441c04129946a05f43798707140a039c06b8067002a0084533864b06ca0a7c094894f14aa1cce15d82bd1da117d63d3838082530054010829f01ae039c1b2847700da01ac034806700ba3aec71091d32102473c70f917d2376126c01c82c701fe472c03c88c7125a252c4a2840d0bea17f43a786ed06d60a1439981290e9929560338eab234e0b0452a4a6781d2039c06b806b00ce0d942958f0123a647ec160894e940303a4072806d00d228042dc4a5581ce005401080b3053e4632528c365237528fe516816894770d947684a35940a0212518c06900ce41dc7558183225928b63798a16944b01ac03480671d7642040c19138943b2354467806b002a008414f88ef051645f250bc06d00d214ec2b24a118552282a502c067142228147804a119d720e6c0368069003e005450290b50de6159429d816920a606044794a0581d2035c29449c19382233a500c53f0ac927de0bf8e6e93e327c40c181851f7527c67f4818120cd279e739817f1cc124c64a1822f1261277e1e7888513a70fcc4e7c80f1185272e15d8ed2938b060c0c28fc293830aa447849bb81ce035c1b2491187b2101a481c903122126e616082bd231526d600a8021053d26ae07480d70a550a8e19282a2840307fc100931c93530edc1be4829808e0424043481789c6131425a8447102e20a24d2c50708e9265e2f286769327107425d45818b0249fa4c4d33726d9260e03082070ed910ae2a0842b0dad25f60ff812703a205fca424977821202223e5c2df0f9620143474971853a1a3a4b4c5030cce10ac25e4965911621f4330484b90fa212a4b0c96112ca29c40a68b4e92cb05240a98ac292c32a7c58f814b1915257e0348067049e067a488c8cb11c2054c46a490392be240c0a6891092bf052c0a48978908b226443085fe83b721140ed49498dea1caa4a0c68309b1248633f8920927f012499e49398ca21c1a497c6c5070924ae21f89258baa17fa2abc6b90d76155a490c43b0c8617fa26fc88b1062137a48dc59b0ae1246600c9426922b0f3c1fa40c380a6030a384c09f013a40b2349c709136a) (ReplayFast.packedGroup 6 0x34ba587c26f053d2bce33c8b6694ab19e46d649f98e1e19e44fc4a3f8d0e32ea518c54b0d8e0e0a3d4c7130f5127e62ea8dfa93d31c34371879e93774efc38149ab995619e465a418981ee062245ac7131169205e2078816921b1904486481d822e20723bcc6790ef11d76285875c83cb08240f2497782463b024aac4831c25250e7248e68925719e4495429580720a5207cc63901f11ca61078728926b049c7ce48ab806a22aa1f3c6d907cd09de13b82b489cb08542724173842a05ca039c58f00e5033e33c80ce92070f3c44248fb84365172063c135018d0d7e107835e8b0308542c048f7808e25da0f5c21503d51f2633487c891d31b0c2bb48cf812602543d148c98d9e0ef2462c63d05121a0477e4891866e0ada41cc02b00320a7a40fc019005a114240ec40104b109b613682b48f8b140c1a0866b0d511e0e37b853f0b66157a3bdc05502d51de622180ce8eeb10446f1867f1b21104633d86791b0d0c0e1818411219d1dce56f8abd08862b223b0c11b022e173a3aec48104691cde39b92d48ea3044c1b2474f9e121cde4aa8e1e8d4f35640798d528b0304f42c046a5821250f2348c2eb0639172e2f480308a3318844d24515827a161493f44e58a02160c2dc446788ce1394585828b161d13961438289163d119e5798b0105222bd20f2c1e511f60722231c6f90c5d117610b83ea86ef1a9407786a686c70bb418b42e3a7ce06ea03ec40d09ca01f43ae881d08c10aae33f85fe82b30dac3a6402380d2008c0ac82ab08ee120472290b4855701a40338e7483c7078c11b42a38a621522134c25f0545067634885c482e7160c0e4405d83f20aaa01bc0f708c5008e23b817302b2008c240847d006e3ac4927403782e6207c011818102b211f401b8121028201ac034806700ba06740cf88c51cfe0b8c2c785ab0b4e238447b88e50dba14c4386854910724bfc2b8857309d6104c0ff938d0ef61e0c9af87371046119c37485df04d21d0c89c837710010c0e0eb81d11e950b8e23b815908fa3ac4929419d85c605ce23b80e901ae14ac0118159090211f423b924f1ab601ce034806d0ac203a4072858b146216e2011c81f02b2050423b806900ce05cc0ce819f00e6139422e84eb1e0223c477d8e0900462384776843911b901ce0b98067103e0504034819d033e231474e806b1d7601cc1c58ee50606019c40f814100d2067c0ac84771e0211e44fc8eed1d6223a2181c1f900d6019c75d8121093a3b4419282ab8206400a0cec06706063c040ac819d08ee11e47588eec833b01cc0ac83030a2a207c090817300ce3c04272819d01ca035c12c82ab06c6400c072806700e6067406b825903fe0794744451580d6019c75d80e7064a4a6c76843638a3214544f442ab8122024c72381e31d1106760358067033a3aea0b9c06702b2207c23b817f1d3a05cc776847906c63c020b9c067103e05fc74e817d00d63aec03980e501ae05cc12d819d87fa28d20b9c4771d6101ce40f806700e605cc0c08ede82e701a484e407380ce3b7c0ce80fd01fe03d40ac848108ee01cc8f68f8102e644f2039c47701d2035c293806d02b212040ce80f51f2203f471c807301ce035c00a88cf06ca090c11b419d82b21204035819d1d9247049fc89b52329067672f85cb06061d3c3a8881f006e05640a0847700d601a4033805d033a23143b0914f213a470c01181f90242487c275841305551d8640f80690e9e1de40ac8481229a426c0fc812127190aae15587368eb7081c9c642ab85561d922e5c15908fa48421b1c2e3135505661b181588047008c00a9291089f162c227436388ee008c00a845082e703a45cf415982b228fc0368173060737f4171c5cb00f50b761248902846b08d4243848924b508d6923848b249505ce924848724b1056651f881f00da01ac0b99149226608d489f815906c60c5489382bd01ae005411b806d08ee03a449a85910a4a250c289916282b301b40349069024201ac899814114aa00dc23b805d004600547ae809101ea0b74171875d015a02bc17b8ec7224e4fe412f87510e6e1dcc218815922b6151422742e385ba01b40349069024201ac899814114aa00dc23b877502b20e2c2a291551ab612748ad848722c50b760368f5d00d241a4090806b226600dc0e78ac305ba0e2c8aa42dd803e03940e383a701ce035c03683fb05c644ec9f7806b00da44cc132832b01ea024423b805d0046005416e87c527c61ce43b08891086211448ad4235903e01b4034817320d201ac8998141147e2954072801f23720c943a793990716455411a81cf06063d7456182e3038e44ec1d38ff08607207c51f817300da08d40e7814114aa01ac89991b90eae1f6c19282c101fe035c00a93fb017908d6036806920d204840a08a5500d644cc8dc874f0ea21dcc3ad80ff006e11dc02e81590a8a356c8ad8439086602bc7618f5d22760c4c89388c9060505ce03680691d923b3c4dd817303f242a20b9ca3f103e0614036806b00d208d48e690a723e604840b94235947e207c0c280fd006e11dc036806b00d2121c4fc82350f424e3c3ba8ed3237241ec71091c89da701b403491ef211e38866ad81210a8a05624ddc9bb13f228fc2438ecf103e061407e803708ee01b401180151c4204840fc82350f421dd40ac8545089e4922710c06d00d242a24ddcec900da)))) (q (q (ReplayFast.packedGroup 6 0xdac449884d02b2178c388928d10fe4a0c10185e10246444a88ec6f71b29446619a8406907f14c425984390a26152426c8831107d25de38790d2923b1b9c48e47778dbe1c5c3f390e507020a0c17f86b102461ddc4bb491d923a0a8a889c1b526d61cf2888c4390545443e9759308a21b4434341867b185544366b6867d182944269448dc8991331dc6358c87191e215464451078b2632426e4c5310ae530de41d885d0e221afc38791070a911ebe259873a8f3f1c3c6e446bb8f5e1f9c1c086c10d761e7a364c5310d91306661b867b0cfa306261bcd7f0d0630da883cd770872352a881c7110e1e367a880c36b0dce0e4287fc34f07e543ee93591750b7a49c287cd0e7077932de65b859b19392156259851310a943de25f90f58a02140c81850f38e221c3c64e48558b7e21542ba49bb8db226ea878c3bf0782027487350ef813602741e050ed8a763e82069c0d501be096c06950e9a2b2490c2de9244a1cf0de41bd8030a1bb0f041df809d0d9e4372872c6df26153dce96f84bf1ee615a2871c7110e1e371a870c7110e1e344a3d7c8a30f5d0bce19a82f2a1bb0f6497b83c121b70d0439647c9877a1f2436b4d9587b21cba332c4b30cc93126624867b0cfa308a624cc490d0636524e9c9d30e3d424614383808ccb1c3c45492ff111621f42cd8a81123606a436186b90cca1c8416a9090a19f1b7c8674dc98e1a1c446e450d7850e409a869c6e71f79418e3889062a19f217440483f8a19342a40ef50c5844e237a860c41d0981416629d8f1c8f8b1f1482c4a1da50a22643628a1ca1731aec2fa50b38cfe224a857c2911c6542ae11381d8a1531b7c3cb879b25e61c5c360838297030a441458b80a14f4bcc49750a585224212851c291213f0a2c5c25099821a02f284bc075030d425636c879ea127144c2df46ff8db21bfa848c3c5078120de1158836a11f1b4c1de508da76a4c22845c2891f71422602b8450a10f0a1c5ea4aa7a66206a455350858dbe38ca6d4c3cf251d30a636f8da920be30a2838d2f3204d41966138b7d1fe319e48384f5d8dbe21723a3c7470df925161e7894491a73d742af48799fe221e4832486791a6219a841c59103920f0a83fc29105162de283ec4290abd41ee95d89249a77110c21f8d3aa0f305342a55077887e152283ac6dd251141ce2218c68a0e317541458600a0d701642295069843e173a833c1a905aa0f0a832c6870dd21c72831c531092d221e1b5888d110d41860a685569e5b08ac79650019fee402c3089000a0bf0a447dc505d821602f2551c14b1545241e36f8906a0b30f6446444cf899e153a067c1531f92033a82bc28b170d41461b586ed0e8541361e2932ca0971e9c1c35047845e06722c2c5850dad125e36e849694df05345375045944a49da81cc0a103bd40ce37c846f0abd2a761158225153940c6377872aa05b17d4302502b8d0a19827e0c6e51f8140a6148902786d60e02811c4430cf61b74449881313f220cc43184dd05fe1de280bcfbf070d3a367468716a00b222c43e8ff09fcb19e47f24ff18bb61a1c3304e339c661c5a7f5cfeb0d0219fc60f4feb98761a0c6c24fe785221de27f2c67d0cf6306a7efc0ab112620cc26e4fd982a6155a7e9c051046d3f46115937e9f9f0f3c9bf4fc990ce21a43f388411f920e12518c34b062d155e2ab8a309e5b0f3c7964fc98d8e15327e3c67b0cf236227e2c27f07013f0e352831e9f8318e437e4fbf8fca1f9c42087170d7e15327dec6df0f3d3c5e33d8f1689ff108c27f84bc919323243974fbb877a084c0e44fb98e1e175433c8fb7a5761802512c36b1449259638785d50cf225925edc6f90dad18fe324863f17b53ed6115822515a53ece3218c729c3f387c5994fb181da0faa7d7c22b14e93e8637b86d690f721ec43189249f3f1b6436d8cac9f3b08ac7c5c3c71d613e061e78eb09eff1b6436f89949ee703b40bd4f6f866a0bd27b2c33f04260fa27b1c14d07053d76368862e8e0305343804f598dd60f3c38f4f4b8d6e1bf27a4c6f90abd37ee37c863491d34c347d347818e261b7c3c0484b9082219a359d2cf265e4eca358c8e90d621acc332884b0aed23a64548dfb25fe23a2787c6f50c691cee371873b1e1d3d160ba80309e7b1b44365855e9e6b13bc987871e9e67084409a81c894634c2444c87df107628c2797ca250e053cb63f084ee8f8b0f643e24f2b91321c0a71bc85d102622649798e370df93ca60a9822b03bd38c6718854c9e4f0da41df4f1d8de6157a78dc7dd07013c660a9814d14f53c5e2ed8dfa9e27381c44c4f1184562dca787c53112353b460a98ed09df300c41bd874f8a861b5a39bc7370e9d3b66298862b26021522536c153029a29b2769c59b1cd53b4611584ef1f0a0fe228dc1070a353b3e3229424906f0fe441b86fc82af055c76f4855a5fe2152764c01d053d3b1e10484068043008407382f49d870d7418f4ec186d6238a296c52d0e05034606893089c6b38d493b4eb18fb249da744cb7502a636d2649c6d90dba324a734d2f309dd397e02c831e9bf71c3c6fd4e498e1a217444c93b29c8b1bcc36b4e39866a0d92710c8990df9387e1138aac9c274bd41c34e09853e0c7a6fec54f098e0e1a6c8c6db13f1356e11581d894d708bc53547c58e621cbc37a87c49ab3054c1158ff49aa71bbc3974b9f8456) (ReplayFast.packedGroup 6 0x16343cf8779119a21542cd86db1203217445d890290ab004c8ca858d10a9233600987790db646546988d050cca34aa3bcc58d186616346e2858d002646546bc86db0f3e222c4328c9f0522164c3bc914490ff12cc81148778d7215ca42ac6db0f3e313438b87e7205232ea41fc90310674c3c813482d8baa198a3e0c28b0c251dde387907a8d570a2453f4613a04e1e9c46645f58e221c3c618450f8bea233226dc7110e1e36ea26cc341260511a644585d50f8110f6388870f1b8910c61548612851f4c0c2848d5283cb11a4216419d88da1aa2009c6ef232a079400990dd07b236540d481c12606165c342895b0b26067421886df087a0a3c6a2910309b50a3e21e9195120245541478d3b1aa910f68ca8d851aee417c6b6443198e2327463f9155191d06768ca870f033a10c421e84d91ad221546ce44d98dbe136c7608d72887b1b7c3878d391a9244fc4544431991631ec63791551931067636d870f033a10c4644843d0a2610ec26c90af18491366259913f105a136221ec6db215e3052218c6db1a8234d42598964833b1b6c387819d087e0a3c218843d09b7144c951443d8db642bc60b44318db631e428985bf186e215a147d1491b91067636d870f051e10c4221819d156e30340a68291202d10c68848d36851f31a4636819d888612cc76c4013a32a0a3c0098ca9187610c4388819c88631b7c40992f3204e0a1c5ee4013851e004c0f2870f0a1e4654355883f10ee10c42c9858d1b3910c636f870f0a26411c4498833115212cc89f84d909b6024c21e84310b261c3c6138a0706d61dda43bc6df232a275241fc5931a151aae2c98c8a8a1f46546378c0f0dbe21fa1ccce3f070218dc408428f802607948ca828f07321aac41f850f0d7a1b04630843b0b1a30c4148902c8a1f1b6c287483f8b1a3272355c6db0e2213b4287c81325e6218c287843b0d56164c61546aba0ca27022d2d0291529143e8148c1e89db164c64743998db63044388858d1a950a3e0099195051e0e6421d870f0db6204c4318924851f0794009828f0b2616346a0428f8e1e1b6c8ca828f0732144c21d84b3253d0e6638786db10264bcc2c98c7720523052147c28f0ad643dc38786db232a073c1d388a910261fa443b92f30d56302c2598c03227e27e44b2836906f606a416a8685065e0f0481883c507c2165c94686b90a7213b40be89350732217442b85bf11be0414287822326b50e66031839889db1b6c4b286852062165c4fc832f0e1e22a443b86ab02f6217442b85bf11be0414287822f147642b2147c28f09da1c3c36d91951126204c41992f30b4a144c21d84b309b116968148c0089db164c62f428f8b2633ca009c1e5232a24ac0098d851aaa10e4831819d8b1a36ea009c92b180a1b748ca8719039e0e9c387883f13ae2ebc2c686dd10264bcc449883310ba215c5108c2f143e35cc1b590270a2610e41c1828f050606742df84971282051c11184ed0b4a14cc4298012975f163464c49d7a32a31bc607887f90264bcc8138287175d20fe38786dd0a6221fc41f8c7b13ab2edc60d487f8e1e31bc69c89d713aa12cc1b5928d115243942cb887710fe40c435b902a980b465467a858d1a2124ae8ca8f17180a24ac2c686dd227a30c2630c58d1aed24ae630870f0dba204c43190651255318638786dd10264bcc4318c0b088624968328924980b465478b8c050b1a344a602c6dd0e1e419c6308c870b1a3012630c58d18c1419e8c290658c6e38fa82fcd3b20c5304660890af18e13c5e78b87110dba204c9798c0b0886418a605cc0b205231a278bc43f20c53b068b58ab899eb33fc67a883f1a41321e1489176988b05348994c2982220232601c6db09661c4445489f920ce44fa0f2c6ef180643741ec8d95037e4c0c284895b256a192c35480db067607942034c039c7e18dc32585930b1a300c6e28c29190e30948cc8d9c98531b748ca870f185246946de870f233d30a664c8bf321162e32601ce3f0c6e31146d98711232a300c64886df185246944098f1710c64192622c711232a1b747608c4519693b0629886dd0e2243dc71f8637232a468c8d284b31d82217494688090b2e354c81883c507be1aa41fa84fd0b7a4982760c6dd20be3b0468f505f8dba417c60451a5a32a308482f8bb790262edc97990d6a3471c446408cab233f1b74221907a9807342c62f8c0323331b6c82f51959fca3faa8c2ccff1802417c62e51838db63ee289fd2ff10ee44fa8bbd2bb0ef145be9e28562a2db0d144c4516b86d622ca8b4d30924fa1c7a8b3c0ed0a49458e0768528a2c315047d0515d804627628adc54108d610b28acd27b11a127a636c89e8a28b45146b751578a0212fa6cfc4f7097d2b3e97f857292031b7c6a58d9f159e144c0a68900a2ab10e4289931905454526424883d054545166db86651b4145062898d46a27f12cc94185750d86165c3308685206144f66bb8c371a96202442b85130b7e165c6a983c521fe2f3a78bc4b30dbe1c3c45488771126213438b87e70bb63c5c330868520624c0c2cb83c50ae24a3c36382f90701311638b87e7188a435c5f34ee387863b8c1df50dd87b2437289dc70d0e1e37da480c5bf10ae20ec480472390ba22ec39151358e1e2172899c36b21c90bce13782f2a24f11bc23151138b2e1cba43fc6df0e22204c97990270086)) (q (ReplayFast.packedGroup 6 0x22c608383f881d300044e38a370dee1b8498488a110b6225c93d8ecb01d2039403680691206249c2b0858d0b71206e256866e8f43054c27746b386da0eba2a7c371072101ce23e9250800301cc00042338b1616e203cd2bb0555000637b86f30dc228dc07480e500d2019c00f801500f6165c2dc8001132a266403c88d502d2299c06bc21f211901e637086cf00d2019c00f8015211a034410f83c507a2067c119896c800303a437b80e500f616e42cb86f90dc21b3c51b806900ce007c00a807901ae000452b88f1211a034410f83c507a2067c4d88233916205aa000c8f3004608cc03d85970dee0fbc37086cf00da01a4033801f002a067c0a0816b039e1acc40d9309000216fc44c850b1076153c21784a512611ace50c893b0c8239ac35983c511622682119c07b043e165c370908c81af03a437b80e500f616e406b806900ce007c00a817d02d2299c2c6825480f31bcc52e400180d601a403390811d7644e407e81f904661e849c7877d00f200049c6502382a6153a80bc6f700da01a429f85b30ad13fae1b883c707213f9e3d982ed211d3f9636a85648e53042c3944cdd8e1a33727cfc6df1f3d3ee60e8936682b31b7c0ac48e38e1e238a100c1f70401001e030800682db16fc0b693109f330d741ad80f09f0f16ac2e74f798dde1cac1a38d529ee71bd4351872c9ec7054c9674f45a6663cae97a92ce931b1cb41a0898d078204ec0e447d98fb21bf2793c1491139152e298814b0a964c149994f178676098276cc3dd07b603c2765c22b0b813b0e7e38df49d8340dc76f8181213939662cd88849c3702e47614c8f809a4cf24a1c9431dda323c7844d9d8d9a1b3c09f415da1ce00c40ae81bf0a8635a2699c0450349149627b8524992f325c6994d71841a07ca6b4c175027d1d1e1e7874693ef083477149f193e23a544fb8e589aab0be41f94cdd8e221c4c66e4d4b85aa3e9a3a7c6f90e9d352604d809d0785344604f8d109a8b086c1df4d419a8247747c382ff231935066a082f9060a3de26a0cf6905f6461a69dc335067619c2178c33505e134de06c91669a6b084409a817a9a27084c93f4d11883a00c2685c6d91c91299e67a8ff514ce398a67accf51cea06148374cf582fe060474e4cf3833e01a47a24cf1867e0bd2662c429097532de1e287e18fc20e02649c6df19252806500807a99530d0c15946af868e1aba64ec50508e932663758e1a992f0f1c6784c8f88f63bd2638d02725b6386a413c6e3104e225262fcc5f207531361e78c709373313475289b922f5322e14382ce99130a1c8d84c878436158263fc0db01b20fa2637c39f034d31366378c4c98f31b8c8b44c7187a23312637c2c705763ad23d4c6df0f51317e62f90a098c30f241d64c5f83023b92626d1b713723b2a623c37d083d31163f688bc826704c409986d698770374076825a986f235c9d9483390663d62619c2a925d130c620e8c2f8a0612ea613c6d7183f04dc2b24c1b8a26306a512ca250df9306e21c924e982b0f548754c1181720d7418d4c0f8c8a2e0a605c6f90c6130162c88012980739c41c04bb78aca1e742af4baf8c7232c255bc0db01b20faa553c63b1be12a3e3218645176129fe23784a894770ce41f54a1f879e0fca4fcc6451755275e6258291197127567cc919c931b0f7c86d83bc92cb1c348524941a2ae3dca480c67912ed233685c8600918f1be436b85cb8bce172a458c1c1077d221e363857290ff14c444c8897108e49ec553857281a31b8c06840138b26004a43dc05905411d363228bec8beb15042f38bda814b166c36493b11109004e00985f50b1a136c36c91950149004e2fa80131bd117d62c6874d10f621fc2fa8bf7110e46542fdc6db0d76217483185fb1e55221e2fa8c310cf2434a43fc87b0b1a21fa231c6d308c521fe34086db10fe0a4435d487fa1e6029243dc58d0db6004c871887b17f2311c33c881325e621fa43dc0130b1a438c36d868110264bcc43d487fa13e409a43dd0291971212e42582a290ab16d4395474d8b1a30b4881874d0db6204c9799029192120b643d882c907b1b9c443474d8d0219e461544c7898e1532332cacf0fb91696221843f1a79004e0098dd5002637642c680130b2630e436d870f0cf2222c4328da70cca16946c04665992e3f9c6b845a58e1e21fa276c36b118d004e332895b002613b46548add06d616342c98dbb116636aa276c0130cca256c7f2858d0b2632ac38786df102620f42768dad11622b7a276cacd188a3672009c665002616343cf885509da1d347f586db12b6204c979883d120216942c988cc8b4b22c42d248cda05230aa3a6c5d50cf21b6c4ad85931152204c97f88cd0b361d3436d867910264bcc8148c2c919b4bcc466907105222a3c495c36b1ec523364668c2489db2154009858d0f3e1b6c332892b193a32dc4c68feb0dd61c841e284ed11524bfc36481a911be0f0497b821f223124ae2ea867910aa004c2c6879f0db6164c45492ff1256166c648874d8a621b240d4885d11761bac442874d078a3c9a495cbf312560a245c6492b8db624aa3bcc2910ef124ae7dc89258c6e4ad2480d0291861233614890708ef3415c5fd4665802616343cf91950ef223346de8deb0b36361c3328ca90dbe2402332c6650dbe32aa466cd211a4e33fc68886650dbe318a3bcd1950026) (q (ReplayFast.packedGroup 6 0x447e097820903912a9e618867481f303e4553863f8c8618fa553caa71bd13a4e1458f89070d3a3e747911f1d260af4897511f858e0aec7484e8fa23e3a3c160911aa34b012c99e518185da0c72497c8610fbe24bc30044698cf211a275fc6df251d29a653491d723560af47864a6994d23afc1659180a3470f64147519f88860aaa8c7c6bd250912de35c86b5096d3e263d386029efb052c25b4f6b805a00740b242fb85f6052c0a68b2285f72d4c0a48c9084a7027c280825285f30bec7c48f6b05f23df28c4cb75029232e287fcd790cfe36f2785cf071e161c6c77250479d46121c77a4fdf8bca19326b8c11b25492806823914e90571a0c7ef478f86161e3c1c04791a572435a16fc1030fa906de846888905be4f440db4769879e43fa3afc2ed0ce9139e0008a0085c30d1c17044b582061da2002c4e701f613242b681b70f224dac415875f096a001405742fb85f6477c17f918e85f70c1417d91888d4f084c6b840f98d4e03e46b0517b86ee1ab4281867482570434188812aa093067c1ce503f8afa07223d5c275267e0c723abc7ab0ead1da619487689e7f140c19d86b29d67106c7594f1982363c62791c7270cd21b5a790c72b0d9619ba78cc33b274d001e00384609d6b09f417a403981fe00e2643c217190d33ae15c831c8f97045ca1146b380ce044c078432f865e1f2a214c5010851187e67586b28b87187c2e14eb38922146226fc68309bd3a9687f8f8521213a8e7518eed0902493a751c47908fa3c0266cc70f19b1308e340867f18450c0679f83009d3f349c1e38ce6992f0f3c1e88cc0989b313464b4acb950a2b2a66cc7110e26336205ac0b5207d2e9e5d39049099a3c8a5d3c4d3098a3c8232fc0f50cbd2bfe027816a801f400c003800f08c10b161629197238a0af477042c595fe0b1415f8ea495ff45ec1658eb495470f0c10983bc847b08f42e74a859e322a8c5924a69857e0b1475749cb94d2272a541c6d7076a19d245cc531117215c2534ca69045e089c57b4a69974e089457f49cb950a2a0c1158a68838f04ec0e348ff93963acc47f8e9f13963acc47f8ea2a3332e2483f8ba89d67272c16482cb057e3aca74fc2c31d3d3bbe24084791ddd461e0268088a30b121492c4e0f822602325edc57b1c1d249629d8bda89db1b9c27643ab875624928bfc15321c945de93b92fd24e93f761818fdca2d31b8c99d49cf939e240a7f0c2ff05f63fea4cbc3c92675120e04f809d132d08d631b8483046924964928a6085330a647e54f539ea242f40ea8fe091ff0b1416682cb22f113ae27588fe9e3f07547a94ac395863c7a317c6f50bca18ba8b3c53f0b0d385670a83849e2719141458f1327654556017802d06f945260af817503454516387867b10b91f0633c87c080430c7418f80212819429632290a4838b071417490f8838b00c40e290f0a27f0bb41b1913d863a44660868236a22716cca3c436f86de05141c150878a064e52651cbaf19552fd6236856484cf097c133838096132dac1458b08944b1b9c5124b8f971e328c1448bf4986b1854879803a97032e048438c34a2131b141c050f38e9621d2714c6811c51104e22c855e865b03ec20984c9065943ae2e988b68eef19e43bb50dd9b5a18e46d850db8bca19c2863c28b186d10c63768430a1734eec6454a318bca1a5c338457f878e49d41f982d51461022e1b6808a885310a42bf84c29c530a444664e219c523882857c2e9078518be34b862ea15b006ca3250a585162332850c11104a93c5e2848f16a13f1bdc2db872e8f870f4437386410a9e1f0c9d9509d8a1214041164d45842a3512318c6f50d2e18c2756c53f1989153e154854e939742744e58eaca13b427416082bd231d42768bf82c72379413e818904f260529462cd8a50831307dc0c4508d87a20dc41d645858b0a0f0a82bc2ed07820ef4369813b02e619d279fd08d20ae3cfa846c1d71e7d3ce60eb81d11e71422e1bb86a90a121cba840c34105e941ee37682a91fd521de93a83c726491c762cd927b25fe21dc38e4fd79db21cba4e7c9cf12293d6e36e885c9e873d0c0ea81d11eb53d0e7a181d7218d3c7e7eb8f1e9e2b3f3478a4fdd9e4a3f740e98ff4a0e33f540e98fec9faf3fbc0e98fd69f9b3f340e98fe29e7f3d5c0e88f3ea0af07548614b97a0be415c5f54b8597c22e5c1488b84a0cf0a1c1448caca0bf417c5ef863917c941961e88416a0bf19043228ddea0af37a431e8df091cf191c6f4407791ce03c201cc03900ed411e76f8183213940ee0158164a06f00a4228502d82660592815d2b70711383e2808992988f15ac0e447658df6195203bc2c700ed0cc6198876490330dc41d74763812a024c79d4425805e00b4623433d90321d8a12dc1110416096a13ac275067a4db209cc8f1056e04e42124c718222096a532c4f509d216fa52bc06100c60e5250ec395139a01847074a19868a0ada466ca190d6e233250cca1d0df920f636f883c939b0e441ca8205271912b6256868505aa19ca4e3c501097526c636a86cf0ac526662a1856488d31b6c234496d8dd631c249dc6110c16486a41ac6eb106a2212498cfc70cde3794493c67f1b2523c699b82b4882713ac209846081d30f1488940e78bca1eca000c00101d223c409480e701ca1bdc53283eb079e0e7c90448f18de62732074ce7f01d1) (ReplayFast.packedGroup 6 0x1a403392cf0282035c0cf4557944e05ac4a582450b2a090c27380011efe252c036806900ce15840cf8565207e050429786d525c6155c3c689a08aaf4b3c2ab928d0fce28344518f0524ae282a0b5c3a1048a00040b5817d00d2019c00a801f142e3efa0b5c2450002285c0b588d511c223d47ec88cb0b1a23744729277113220ec151844311dd05ae4a580691ea6090c0b540e581ca007c80b81c90dee252c03680691fca4b8a4afd00f1cae0af47fd4245848a252c1d0895f0282297450088990fbe13bc4c74a018dce1bf43228a48849328d473a4245848a23cc4a5801500d2019c760801f048a0924500406b80d6406a124c24902c946162b584ba9aab0f1c6aa9274a2db1c444094803833e200c25249218cfe248203cc67f0ba601e2122c58f00d2019c12281a49f7f05a47604f5380d2019c0d24245848a05aa782c06d00d63bde2f286971e1d3bbe1638eba8ebb0f6487791de8c673b6444340738eba3c14039925a88c71b4c36786d50c6645b423147ad867e1eb23aec75d1dde3bda718cfbf07061b043638e309e6f18f49394b8fa5b60e525c0cb81171d0a6679b829883ab3d4c0ea81d31fe53d4e79281d11ec13cde7a981d703a23cda473c8e7151e355c3248bde91cf35844738bea88f71cac1f6400f88f64612005d25524be11e49354007801e002c0034f478122025c7a3529d877a49fa94dc34f189522e625988b899870f446615297a23e154a837d0b50b7a41ba94ac20d04b127e669189f91a5d4a4e025829ea44348848ff52918ebe140c3d9528b80a20a7a944cf631b591ea633f87a89d1b17b4175867098170bb418d4b3b8dbe054c7464b2da55e302a0e3c213076e071a0d1c1a316762cb2932c5d305164992943d2850a7619d413e915b223d4a162f585ed223d49f693b927d1eb1492e92592ae8ef31de45cc8bfb85120a2c5fd4a7785f629dc0a98aa08a3713a428d4fe19fc23c9278bc72d1e2e1cba938c1f30b1a344a295c11b0a5549a67df8382a43f487c6fc52678d0219fc61052658c7a180a931c6e90b364c428f2d1e507e9152e113854a98a71c443898c52a3370f1c8cd907aa4c3064412b47778db61dda92ec21503951fd61e387f51ef938de36c8e36a4b3083484f48638c8619fc4315037802e40da92bc6e50c821bf283bca551b65215e42b8809045e495c9904ea18c863a8483b525781d21702218c5db08612ac659b8c6502922ac2929c39f0341494604c8318992b0d1c1f44acb8cf63202542ca8515962d540a48c94a49b333433f8ce282d7005400f806702d5492e64e8e0c9cd306c40a98e68a4431a6c1164665836219949674b278ace33142b241a396762c9a0b5c16b03453cae24a851896770f1c1e88b3a83b306c40a48f2b03b1486e29f8562a31346245774f7d878e2062796cfb319713ad60a48f7d0d8e4392287c28b0a1d39a679592209c4339a43cb4d1982a63cb25aecadf0cf22baa56ace211a322d741128ad4973f37745cf8b74865f13d41974e9f96ce32ac6d68fd91bd1325e64b8e9e8f5b1b3c36a8eb48eff20641d694750efe1eb279ac3d11e6946d61e88884a23f057c0b18030a18f04b48da4eef88fe3bba79fc645218d1d8e08d921a8c63027c79f425b8bca18c20c7c18f04b507860f0911e842302443b141cd8422073283ec10f07a53f3e3868fce931b1c3484246b187be26320c2c7110d6101f623c807c81fb03f40c2450f8cf2143a35dc6df0d7517ee38885fa8847108c83e4fbf8dba3efa4d4c13b1351184e33c8612a1071624841482d8cf220b2923c29b27c20a7a922c10b07a549062c9858b0391078e08581e2a42f015499351b18b16059a849c4f70a4d411e10981eea07f085409781e7207d3a8e7519047249124ce49992169f5f0d0c15b4f4b88364da2710ce21044e08bc59a4e219f5e2aba490c4431c41218e36c88130dfe218c35b892090b3424c42b885910c2226c7a58920a0c714c44499063109a46c42b8523f8fda0e4291ec6210d51067637b872f2066157c1ed819ca473091c204416d8b3605b2422c6ff0dfa1af442252358456273a919c1630896154a918c1eb0ac9234e37c846f11a53df636e8f7ca44b11bc37c853b0abd488e2e98430a08f411c92c4ca999520ae41de522182a6076290fcdf10d0e37d290dc4fd0a55485637c8564a4170a1c1448caaa4031a5c1164d438db61b746a145e98bca17a417a51ff8cea19bc8fcc3410d5947de04a939ca3eb45540d951f38aca04b45db51f1856e0d0c1de51ef86da0e128f6d04b1df947ae2e9919e9db71bbc76d4887910e1cba8f2d31b0721478629f88f0a3bf0f644438d94a3bb0a2c30051d98e260dc4446433d90de10c2057c041088e0cf405746018dbe222c38b88650fce1802468c681052221843ef8601a21218022e8c5d10d6e234433848d791ae22528e6d2b5073d3ee62d28d47087635ba598c149029a2cc2601c36d180506160c28fb8a393188c50c51bf8dea16bc8dec6a10e55221e20284031e2e1cb21d7c8bb0fee211c44383ae9dd73bac2648ee898d331a42218c6aa3731bd439751b78ace46cc25251b5831a1d9c84f817aa36713dc25d51b1898a132c95144eb812e13aa8d7c05f05820c949a347fb81aa037c12c45ff90261af42ff454f8a9e43cc21846638cc61fec1d651ad825e0722897c04f2805)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17fe36d85fe8a9f1bb42a744eb80ca13aa796c0ff235d146e194851a8d6303ac35849658d022592234c70f08d1080e38a918e800b080c0024ce18dbe414246cc71311b1108e3798422838b43bc0e248e5a1de23925a8cd5519c10b5e16b8c4e963b2ccc538822f16b529ae5358b1c968f2d745a3892116a13c7e66c89ba9e37015c22a4f198df211bc29d8bb69e2f2d7437f45e78bce458271ec02d08e238f278acb5d13753c1623786f90a7647cc7114ef9835616d446e4ef387b228aa775cce90c72338a76ccba10c8a338a364c7b51c5620043644d5d9bc6357465542e18db20b8484a4b5d9db21c3c76049779dd62d74575897715413bae36c927720c2226465a89ab22693b9e10d94089db3378c3228be68b4f14fc2d390329d9714fc819424f849e069a760c775015111ee27d84fd08f53a7e57183cf155939fe33f8d6c9ceb1bdc07890250b6e158a721cf151e723c7c85f4e41805a38f62a08bb69c731be423794209c5b07ac2b04e178fce385c38b48c78816118c0ba88c69bdf0dac0a9844324d1305660a8316899f054c2674de7a0fa0c7a6b1c36b22fd289e085831a92ab1bec51347c9842a1f2211ac23512aa3b9c2428ef28e931b8c38f46bf8dce4c243a48497892e152635f85489abb1b9c38784111f7922e60a688b885bf49dc451880f24fa13d47c08a1f03fa0b7a6a6c4391b0d351e2778c9902fe3e025ffc7130e1e2ffa6a1c10d286534e66f7867b1b190a5e06d82969a23086c2dc4cf58cf632d264ac2131929331e69b932a982b3f4c18d4c0d81ba03b412c4b3f8cf612cc80240e99d9603a49894b2d8cfe217244ec713113907b62c681ed22cd2a6606c80dd0b712a0e8c3819e94df0c5c945831a896f1b8c2cd910e85c3052c25b424d849a0b8252ec59b149f16346de46a38d461a840784a499c5a3ef2520c70d0e1e379a44ec70f19c1198e1e28662911311bc31748198df63a7a3bfc541118d17e62cd858b181917c63f49100875f0f4472c859b03620eba045c2d504fe022a079c0f31ac113b62cd8720854b166c4e740f391ce13b40798633198e358c1e8870311321fdc40c858b054913b62c980f286cf06c444442a5967e06c46a640f39ac2351c6638a411aae0a9479680f306cd0a9666382a514820dc43718b3f18e6054c73b42a59a8e163415243678c8a0f441b886e3261222744138899112e05343fb87e90efe4402152ccc714820f441b88d571a86035c1b3863701f23cb46a68531054a17c42fc84ec86cf29041b38d0a948318cc6b1488991524e2444442a58dd6217439087eb1176165c1c883930e3e0a940b7868516591a6634c869b01e128de18d92b7251528d636d88b689cf18e42734a2d885e050471141db83b615da515d08b0e5918ce5158e3f0c6e035c6ab8c73176218cc8ee4a2b9ac2289e6ab88e701ae1b9c31986fe942f14ec4634a1581b64a821b3c3670c6634e2506c1bd11c1282e2da80f092f30ffc4bc4a01823a23724ffc9ff0993280426484c51f19280690684d31f1d005600a8e3d098a134c72149ff9f224874266920e93c71bdc2da91bc93b70e8420449d99a26427c93f40359f2600d407a807e936b109422849a58f1a29ba4d0c6f707421d723e4c1eb03920dec3e4499d8f4e49924cac289118a0d3c43487bf1e6d000600092868ebb00043ae498f80024a5a4c5c001250925fe000921692f3000478b494f8002447a4a5c001208d094e00082528b9700042e548c78002231a496c00126ed248e0008f1885c3000417041c58002071247ac0011df123ce0008fd691df000482748e5800243e203bc00100ed23860008f9891bb000476c415d8002057246ac0011a21232e0008c14910f00048734867800243c2130c00104c107be00081ee8193000406444f1800213c2401c001282903c600080f08a3f000428f4031800200c23c6c15302962a623b8c5eb22c11b9612287b28c6719fc69e4497892e1ae484a42ab8886248435b86b910ce0aaa2fec28b0ba60dac8288f1a8bef17f42fb8f2e8ae30bd4840833f0e59155e000888707ba18cc7cc923889cf1b9437f43678cfe355a094c2ed211e1d7a06bc70d1ac6035c3878d5c81af04a42d9812901ae045c29f86f70f06444c3978367134a109c54142dd8dae0916000877082d71a5c073416987be1a7c39641298e22353208bc697129103962d98d5281af1c4c663406b8b66158a034d3290b89019e3288e3e80470ee40e5401f822e38e200aceeb1c8100064a7802313b201a403380e5002a252c000895b003e28b40b489b5208624b44c58a41029a0a2c80340698552019e0728015129600044ad801f145a05a406b806900ce01ac16e8cf481cb00044a5895b11e5035e094800080f709fc82240018002253a036c67f22d900068ae824509ce405c122816b000228dc50b807b132a25e44bf92771132228441d885b0f6a0a8c0a0842f00da01a4033880280f705ac7bf894b00d2019c06b8a15145603943ee87e525e64bfc420807b0282054c4918243033d01ee3888a150a62153403d85970ae2204c26589fe81cb035c1b580e5070a0a2c52740e581ae252c0b58a150f42248c121806900ce4f4a06bce7f0aae49dc4f1824502d639fc2ab84e7113220ec072899d0dce035a072c94b00d2019c072824313b6067c0a087b481af22643ef8e7f146e) (ReplayFast.packedGroup 6 0x470252aca550ac518d606c83ec8b971be42e5863495970aa455d4941928200b426040058246001219bc337131129ee1e88a7a9493292450246598cb22fa2563c6f925b247ca558c41b258d1dfe2f2877e955f0aa45394a9d9586281423e8f431e4a2a740e98fd48eff1d3c3bf8030816b2e9c05a903c953b3fb423e8fee952b17944924a779ca20aec7294a5581da51da245c02d08a512269388406890b122c2448485090e3c22244cf01091249aa524c299057a390a1b3ccd91bee37945b98ced06ce371a23cc47901e5290e751863286cf1b6c1b349ef8da619c23abd2191cde3b7a14ac757052927b68bd867092fb1cdc07949338ce219cc04f824492430aa4721448ba4aa493c2458eec923b0ac49b784068e6724743998eab0582463248ed1bb1dde45f246dceab234e12048d047d7889a3a8a3a1c5cd2705178e2f1914c8cfb19f475d46a99d76473c24091d28cfb472c23e91ce8cb7036c075825485e7134c32f4235861e0bca039c23500e5132e265865b0916121476b465b9dc2121c9094479926611e46ff8edc8cb32ef42598bd28a9b153490845ff8a26365a23cc8db08f23b5a2fbc0ef270d178e24391468bc30cec354454d9dbe11f490c44cba4523b74244920e865f2d9c0d88dbc85c318cc63a4263898a134c7d142018cfe342a074c58b179d004e373820116ba1bf444c87df04c603a465a801305c20cbc5b287a10b1e36aa197cb5d0dce1bf444c87df1c522c443d0858f18550b8660282e0802703a41318cb504024654170801309950b868ca8b5d144a1b9c37e88a3101e22643fb87df168e2d745ff89ba85af165c834406b8a7e1bdc03542638dce2d7437e88990fbe03a465a826305ae15343d090770dce2d7437e88990fbe32d43d089bb0b12440a16bc58f04c72d740748cb50dce1bf444c87df05ae098c2a687a120ed098e0748b5d196a1b9c37e88990fbe13bc0a08e230a9a3764373832f16ba1bf444c80e9196a289413f87df09de050413182e10df620dc1a5831f0d4a4914637454d81d2098c5b844cb8dce2d7437e88990fbe32d4277814109962b743d08db289971b9c5ae86fd1132218444d858b1c4610bc4dd85ff09b510d6361854c865f03a46818d2101d219fc1318b350dce32d41b58b5d1cee1bfc0a990e10b163432131c59104c50b5e37380e90df632d41cf8a4884c7164c07482631ada0b5c65a8d8506d617dc48e832e85af03a413185930bc235b2131c59301d21b9c5ae86fd1132218444d82631ba6369433f84430bfd098e10080e905ae164c5588cb50cfe290c52287150dce2d7437e88a3101e228442d8899108e1fdc3ef8a2509de051c0aa827f0afe163453b8531123a20f421a84d10996098c39e85c50c564dac40042d781d21b9c5ae85e312420b5c7de8cb48bc7164c65a90d30b1a440a2f0ccb51b0a17ec197c58d14ed0b5e2c684da840303a469541b5813a026418e40e98dce2d7437e88990fbe03a438781b50b1e26ec33d8a95159506d62c880e9953a06d410092771146203c450885b0e1e1b9c5ae86ff0cfa19ec60c8b0d045624540748c488403164c0da8013153a49dc44c87f70fbe1c3c5ae832f05ae0dac27789bb24ee22643fb867d221a2ff41e38f7d1f16196c3eb853112f906d654e92771142216c0da88a3101e2d741978d8116924c4c1e78d9901d31bdc07441b58b262a7493b88a3101e22643fb87df16ba295419789a50cf231ec1b58a2509de09fc02181470afe19e44f689ef039e49dc44c8847112e1c3c37386d90b1a35cc29887430bc2178c32c87390c561e2c10081b494ab1c3c52a89ba953b1c3c3738b5d153a1bfa555c27f0afd196e37386d922ee196c8ec4a95a0ee1e845a4432f8e1e0cba0adc8f702b60c7a0b0c1611a92253c544c37905d229d61e18aa323592696373870f0dfd0cbe33d89ba85c30b845ae86e70dfa22643ef832f151226945558a94934b0b841978a89134a29d45ae86e70dfa22643ef8aaf158e1e8465a4aaf8b1e2d7437386fd11321f7c37d83a305c20cbc5578a89134a32d4813827f1146203c56a82571a2d26962c98cb516ba1b9c37e88990fbe2a6c4d2492b85d22392197c32f05c22d7437386fd11321f7c5758cb4865f0b844958cb4854f0a9c1974ab19cfe36aa495cb5d0dce1bf444c87df05c224ac2c98db29557435c65a4a9b8516409a4bbca3912031e1c48f42e185c22aac5ae8adf0dce1bf444c87df16ce1d5465542e196ba1b9c37e88990e1e19e44bb82e112023d6c54d42e192ee2aac48086790e1e32441708b2292ef163c4bb4aab8b2225da4e5c31d1ede0c7a4bbc6fb16ba0e8c4bb82571556272c58e914e93971bec1d189cb04ae19e48528a6b229d272e12b89cb229d2aae37386fd11321f7c55849779556164c4bb8d5d192229548524aab8b2625dc5e44a6d94da2cc45554d1787f20d2c15d831704ea44c25f7d07f23320a245f74aeb95d61d545b84b51a5e23e825a3d02916a12b765a38b6494ef2d746dd82ab1aed0bee53b82fb15912ac66328ab109dd2a7633d8d0485af0b5c5f84a0b8b6e282a24bc6830872125a4d2cdab12562b723c6c78d134a2c5a535ca9d14d52c7658e8fb51c3e345a79cc6df22893cde37d80f290b3190c42c42038d6a080a011c213004508f62d6823c9e5f024c7a347ad876a1eb2553caa70ce1)) (q (ReplayFast.packedGroup 6 0x1b8c5ae84c50df61b640e1824f9e6e308c7eb8ed884032a54023874d16ba13141008245049e3c444f4424f99c60f4444a88d7112e0afc2f842018df62a540238b5d0386080412782a717aa2e7458083af0b162f32153c24f0df62a540238b5d038618dc3248f3708c62e5a127cccd0989070e1d5836305da44fc1ae801d172e179407392911e7e1a6446581c30781080602384c50b1e16443a6870d040219145e48b051e22358a100ca95008e131410082a7049e3c42153cb5d0df6239c37186d91fae338a127c6e316ba163c32b82f70c82338c1278dad16ce0db43ee83d102a649ec3f4938926620eb488082a71e69080654a804716ba18dc37d91811fde1a945cb8a7f11cd033e22180ce808f080402384c5095a42945f644b7a14a2efa256c67f1b3108066f58047808e164c10086e30e1a13142568c230dfd12b625680471baa361c9d98899107636b425b8a4e8403011c2c98a95008e091425684c5181e1dd41d393b31142216c44c8847107621843718d7717760a2c7678e050c0e24bc2eb85d91afe35b44fa89f3088a051c2c6873904021e2c3644d77a76622643868df6981f09146c38dad1bc637543d78a4e94bb29746ea424586c6460470d80990176283446592910da609140df8b02895b164402342019aee3fc45da4047898a011c7248c0f040212b2611c67f18463c42256d3b3112e49ec44c88470fee342c3ba8e1f249a162c87f832f14a21e8c2568a809c934ecc44c87df098a2a547248f131a153cfe3af929109753c4e54d8f109c931b8c3868ccd0dfe1dd4692cfef1cde388a666cb671fb236b2023c58f008e13146668d2505f63c4a6fbc67f1eb93336371870d0dfe340c8308dac808f1314023858f181f303c100c2011a4a308e79f8ccc981f4ecc44c87df1a16093e926928916cd011e54a8d25181e1bec1b1913f1fde39bc8c0835b00360074023936d049e19546114d259e22342a611c363058a16241fd8f990251303e371870d178f1dd437f44c5898a32ea31ac0db0c692ee65dc82ab178d2fee205864e8c6b18d420344c58df63d9c2624a0d85da04a41e08fe70a062832262c4c519552bae1e88c588e7732041558c90898b0804640424f849e16248db83fb025112de39d84b7098a0a8a101c2031bee1bfa54acaeb152a1d363a68dea952b2e9c4f4446388de118c54a4b87981e30f2575c6d915d634947248b8693831e9c4e04aeb95d641fc5fd8203184626ea83fcaeb195e3fb4620507b888632025ccc4430c0d2e1e5c38be31c522e6228ec3290a390fde20383f708052bae5d38d0a95bb2b745755077a2aa10aa838c2872315206e342881a9fcb013c7f250698a76263a2a4c83b0a91414602d8030a09f1b648b45047863e4914204503d8b1a327a80bc5b32239131e0a984c70f41314617e8c50a02314fc2ca40e98e221c3c074411382260c7a807c697035540162c78bd69ffb1bf444c87df21221b0437f4ffb826e3e8260fc543183d3fbe89f80532301307e37b8c1f1f413fb61438a248a93152442e4fe59a3a50cc06d82f49faf1c4c31b83d126761a146868b969cb7404472d82bd1ff918a606c91628b87170c31484a780e6129c3194aa785d62a9a7dbcfb717d5336e30d8e0c8c33333c2598cda81ab027404c80d501c21862059c29701653f5656884b3157d3f1e3d88f330ac53efe27e84fb0e61376e0558c4a83c71a940f1819e9a5b376c6964fb7a53634ba7dacd891b7e12cc6f24fb18c6e096c82f4f998ace46cc03984a712a90bbe17780f088334adc20c4f8f8d3e1a740784f8d90ba1fac83d4ba997522e8c1558ba49e233c445ef4f8b84fa15c27bfc3db1ee53dbe6c6867f1bbd3d6e34b827521b53d4e15d83909e8f19fc6b74079888601e23fac22b0fe93c4633f8bba9a4b2e0c3418bba99a3375c5b4822b1a49332637e86ff11321c4435e8713180a2184668919f1991376e7888dda9a93128c25484f71a91280650084069e873b5c6254a7585da29d228fc51f09493c2636d9444979f2f3c6cb4b518a862d424f3cf4320e23c924e2c9c513cd3b7e3ce8ede9ddf0cfc772c6710ce617ac25d4edfa7421cba76ec1cb042608543974ed78d06365a73fc4b90d3a19ba737d13f009e4602721c4ab08da14a270fcdd50cfe36026ffcfe11ff11c9639289c70cdd371e21c843f1685308e6118dc69bef1adc6374dd998121a046914dcf8cfe1c5a686c5e5224d2ace6868ab3045e2d82493cfc7124d371e6c58683188136ee38687111b9d2ce636d90ea95672acc6868b389b4b357c69f84b31a9d368e42e871710121ffc2bf4d859a6a3b8c10b83be95b32b6453c4d73834a15742524d678d6a21126aec3d1079e32fa638c20d18e135360778fb08d9b1504722442d8d9a1b2c2164d49822a14a2690cd211bd11c7e35b933a88ff036c06e86ac801f1bac38f923f1179002e005800f249e11fc9244d218cfe365a68ed13d062d345e86e8db49a1b089c1128d1c95b32b641158ab29a072af433f8ade98eb490c7728481246d31be36d8fb68bc7178c74a4c498c0e3bf42218d8c98571bdc34e885498331c443898cda980b1c443898cd697ff112423584a897a736b43da8dbc979f110c6da4ba7a4ce30f43418d86968f06cc2b24b31a8761cda588cd4d1b592bae6d184391af92b7621d843f1acd2b5684d92070716) (q (ReplayFast.packedGroup 6 0x38ac98b87b48d931c343888dc08d6f1b6c59646b5a5ea077a355c2ed14dd17f634085fc8d330d3c5fb428985124dcc5c1428985120a445ca43059e4a3f8418290208c0f181c53e828b15191a560d88ca08ce719cc8f7827f063e0c5c05082d503be1edc7d346738fba1f949c487991f4e077c16a80a1063511f6885910508fa3a2a0f2c4b90892079221fc43f18ed01e636d80788aa711442a946498ba63c222f5c5eb249517fe6ee85ff1ac1190613e8d1c8bfb1c342fe460785221aaa2fec2910db617f2039c64d00e510de8c18cb4865f02749284283886e191437d80211ece0cbc78882828bfb204c8538c6e8bb34d4c2024517842a34d42b144df8a0a141c39844b1891e25fa257ca0d181510de010827f0e0622643ef84371e262332247c02f1d9110de39d83cd8b2605121e5cf8f1fcd0eb614d802084b728c413a825a86ff0da413f81ba86df0f6426242bf8bca1a5c518846f04ea3c3a14eca511036246a0a2c29d0c8a05145dd429d853a0a9e086827f14490a760a28c808407162c5e84145828a0cbc10181450cfe0434141c27f0db21d343868e3284073d7c0a2c67f021a09fc101410d821a361c1b782bf06fe0eb421b829d021a1b640a28d2519c61c4c6d14145853a04341538283028a30f2141c2a7021a053e1158dd4828b02ac36c90c90282053c0a280ab1baa291c525858b1c4636f4217871122da20ac26f8fd125e612c42578517079a0f2c813828326b110de14e837f057e04341538ba71a4a387c7ce8ce2875b0434655437f8b1e0afa1b7c02100250afe0868818854f04345b3429d8042043469142859fca272a114c6851d1906ee3d2904d06c5043614282290376191401080130dce1bf444c88a30fbe203c54d829d054e46041b1810d0696503c1b783f2854f19145f882a707590a7636c84650bb10a4e2b58566850b08a40dd80210dce191462e848f153508a633f81bb0c8a429411489ba84430b5463041bb9776008400986570cfe06ec31c8285160a2f9415f8220850b1bec4fc422197da25444a682208377190433f85fd119a0a141498607053a110c21b837f0c921b9c4dd86fd0e221c4c44b87e914ae06ec339858b0b1e2f2a339cbc30b122f02324cafb0b1626ec3888afc8bfb0084320801300422bdc33f8e29137617f45bc8713174a34945cd46418cfe181c2218b8b13761c442c58b8c86df0f147f341bb8dce1bf4451880f11321f7c3ca836f106e1e1c989873f0e7a0f341e587db26d606ec3a2874084531c4439d858b193d088636c870d1f9e0f3c94782210452413c456832909ea25c2303c6d9108a1adc35a88b68bfb19fc6f7452999ea31ea264c67f10c610ec6b344658bae32aa1fbc6a507a61292153c6810cfe2fc214ece370d6a1b0473b41058c7a488a074c5eb1cfd01de3878b3e808f1c4423240018002388a014c6df0bf9008602382a7005201dc074835d020a1a5c3508020820b011c153802907b203a403b83fb06ba0f743498f8f07ed03a6023832f01d20a9c421802900ee0f641ee858d1c363e3c3ba8f1e80ef011c19780e9054e00a403b81051c360f744a484c9053a00861ec83dd11ba026401044c98e1242744704105808e0cbc07482a700520f64303807702320fec1ed83dd039e1bec3278faf0d26465c8e2915311c204141fbc775065e190214ec6f710a90416270922f06660bdc38c8657053a140440185050ce648a449d8311020a1a547c98881007e3b3214ec65709c248bc19980630e3248b479081fd0ace13dc49d922914a61a54082829c80ef011c19780e90b2600a4023832f01d20a9c4218e1b11ba16d43038047065e03a401482a707b201dc3ba872b0dc2332203bc8431c3630ac46e4029854e011c19780e90df60fdc1ae835b0c921a642c8858d0e721b248dc86a10b26455c294909f141601dc00b80290132097402289fd08aa132456a4739808e1bec19780e9054e0fdc1ae835b21de1b2450591b88d93011c37d832f01d20a9c1fb835b0c921a6437b908a8d3306ac0234649854e1bec023832f01d20fdc1ae824503561a5c349909f1f1d0a9e0238649065e0a9c37386fd11322e0c5ef88d117290a9e5d382a7214a3fb461e42a7974e32ac37382a68c93011c197858d01d1190637d864f1c5e26ea303d113008d0cbe37d8b5d172e0afe7ad8fb081d30afc023832f1e22181c07489bb0e262e82074c3d9098a3c4437386fd1132190407489ba8c831b6489a8bb88c0f2e445808fd913762f14389870f173a34945ee432f808e0afc197860705162892303c607008e0afc19786e70bae1b6437e88990c8231442c58c530dfd190636c889905561762303c047057e0f642628775065e429402382bf07b2131465a870f0be31dd44dd432f8be20cbc3ba889d13750cbe65585f1199a162c60289bb195617c4666858b149a2d9c92686e706d60cbc79388b51a060f1484f81ab18563e3c47081c28be30f642628775134a378a2ecc2fd189d175e33f8c80898b0bb482b88c888c738a45c142bf84022e9c23190a51c522dec37382ab057e162c5be4463972a2fdc1d6c28904050afe71486ff0e222dfa153c2030dfe0a243888bf2849f0a1c61e42018dce2f7c6558ba71ffa30f20e1c24b080d011e37d86d9152a13140238b5d0e9a1b8c10086430386091412741c3808e08043218a950e9a) (ReplayFast.packedGroup 6 0xc1c39a44d78a6e2f5c54584d7044e235c58244d795162f245ca814d0de614dc5eb8a2d0e72215c5d588d7168e2f4407283fd1c16135a5a3d16b17291ce65458bc9172a053429b8bd717da1c3439c8bd10b1a135e5ca836b151614dc5eb8b051d6a1ad426784d7177528b65458bc9172a05347fa48d7972a2f248b5887d8b1a2f42425cbeb028a2f7a3e4c14b16f114f61368cea83cb14f40f245eb8bca17aa23dc0ed08f51e8e098877a8e4b2ebc65c46c38426235a1b3cec306cd1ade3e4925c833b0674a3c45498dba15220adc49f02b519ee36587248c1715045a3447b81de11ea29bcb950a6e182c2c88b048c173c443058d628cc310e406b460b8e2216245e84539829242aa29bc58f17910b6e8cf84431095029e5ef82db17da410c5f285d307de3c443798b9506d60e6413f82890a6e1c4c3878ba1014e2f9a29bcbdf05b62fb48218be51c7e18dc78885d3177601e45e49133145a28d216dcf1117762f7c36d89510e1a0f3c5ca85370d6e3afc9bf87eb1176040c16d4537972a0f3c3868f1117762f7c36d85390a6e2f2229cc60906d60f3c375870d0db601e475f885d2676182c3f583908a6f164c5828fd1200908861e4822085b70dac7ac8903131a4ba427a81fd04d10b661768d9507b212bc82b81e9078105a634b8a3102d60b9c55a40a7a3020d8c0b49428814712cc33d81b11e8a187c96781fb0fc61f743f2887d25fe4e243cc92830aea1e8c0ee86c30a6e14e416c82db014e028c33084f526b11dc68aa877084a7094c90046c1973e1b0469790cf19711b066978b9f0e261b043878cef1bea32e41fc8b7d101234943ef8fc497c710ec33f8647051639c454d4be18fbe2a6a536ca6d16292f767c786e497ab34eca144bb1820a3bc47014997a27632f45d88c67132e316a4f6c15313d92f365b98b5909662d2a576cfd515d92f2e20b8b7316b22d2c259923a976332d43438cbc8c33186467649d39b26366c68386870dd2274a3bccc83197a2ec465046078ef22f8c6208287195d118e3038462978b119c5c0822b13f1296652c919684a3094411f8f7f237e03c25e1c46f0df2266478c49ab85522e52458c5e51355171611888b10b892ee617283d507812ebe5e28cab177232445d78bc2978b32ac5e08c65178a18dc5ae8fb31a1a1a1434b927d19752f165dc8c9119562f0e1558c8097830a0c655429d8a620a725dcc593028a32aa5d8c07719691a6634c8b94974b05ec09b8b50970f0aa48e14b85a012407415e8e64953f3ab45c24a8781760c6a440d1a511011e4636f879093130f3c4e9496b9dfa21a43f383810d821802231ca91153e0a1c5434201970e26241008b8713120a242318a2517ed118e4c48b8708c60a2414d8361174a319434c896a974b26245c38e28973b1644086446388c62e525c3c9891f3e0a6c5c38f67073e2e7434090290522385a5cec36113fa41c45ef498986c23edc14d8a5912d70e7c8c544378c0210da2d0c6c107310b3673d90d105824352165c2b70dea2622164c2cb05923c3416391aa85930b341648eae8597480c76a82cb23210eae1048fc685f30eac04c809d0b420be44b54b9b81c21bdc779869297273be4a3c4b918552475a5c7cdf1238627fc1548bbc971b0ee4678444f8246074475e8800883b10742278566970b159c2af4b7f95be18e457744b1872e12c259ec07501ad061e3c28186956b1bbc81892e50e590f761ee909e8f1b1e3455a8b3d029231aa5becdb51a5e32e45ba8ed11bb92dee7448cb893db1b74718471f8e3e28d23e2c2ed1fce04a482b87c50a0611fc94c8c148f4b1e9417686d313d92de61138738967f1bac1e884ec8d6b05243aa82270d692cc61c28fc90fca181421ac84108692cb63278b97245d2bf63868da885fb1b7c17e4afb829a37f228cc5cf1c7e146495486ef15291f5e3eb8632952b2a542af4ad59662121254ac5610a86050a311cc4d18e90d568e991fb05823c021a2c623068a0d5228cc5191d721bcc01685410286158a182c3051bfd2a3600d903a94ff02549d44481a2ca3a74240917094b329645c248ff91fe2faa52cca5920ce428c5fc4a7da7fa3b1a52ccbe120ce30fa52bc21b03dd294613f902691d323a496740d79a7a355c33f8bb118e62a6c3f386db01ae1c5a442c6eb072231144424a4f86d60aa45c790d6949b435c1a790b890af053442b83838fbe20ec1c14a2784fe0082508c149044e3d121c1c3830d8e41e2506c48f1e7d27f63a68d228c17182c1618be493f32fbc8cc8c63050e301a4fbc5650ac214fc54c49f5863a0c7c19a875093e7127c647414f9a46053c5b349438506004a0f8c48503e2250a257c3d9095e13124d2cb030da61d7a110c6c5044217424cec99d142125fe31e85d30c2925c623786f923e515662ac8555256d25268568e6c9277036c5c9429d9132225c423927b053924be2c983d291af0edc20a48d19b160f3c67f48cd841a083c6a948b785ce0c7245ac0ef280122b64fb83be89170064245442b885612ea440d1db02260232431ccc523fd215619c9302908b3ebc50c9302906f3fcc74d818120d920ae502860f09022b0a40dc4fd20611f6e27e86ac8f6f04fc16e478b93fa19ec52c474d97be0d3c61e460f83aa43340ea860f1fb51d161ff8741944e305239fc50707ed1cf62cd93190f691cee95b86408e73)))) (q (q (ReplayFast.packedGroup 6 0x4ada0f5c83927422edc2b0853f03d64b9c736829f0096129427d85c71a2123d617b82cd06c6476c4f984a109320ddc193900111af0aec81741739d720c0c95a86f307360a6c0b983fd07f60b348ed849911ae118e69a846291af3c9414d900708ce0aa47e641739d720a6c18192b50de60e6c877817300b60efc69a8a7d066a0b3424c8463a462158219aceb905360e6c2009407066a1acc533832d88c6401a02dc6d50da60dec1bc8bb70932124423582cd11ea04ac02d41739d720a6c18192b50de60e6c1e083bd1a6a04ec36a86d313622edc0b98499059a100477f8a670cee118c578900a84533ae41cd816706060cb417687c507f629bc1148eb90f8a0fec181839b1542059c4d5901f08fe25344a9432d996a0ddc51f89ab203d0c0e15c827723e1010e0388eb9073605040218a1081fb1bcc1ec84c501ca1ac4515404380e23ae41cd82fb1d720e6c3798171256a124424d849f00e2235c23b853b089641642b28bdb1a6a23c407e80430e66100488c8303145a0af47238ef51df60cb47804a2da3a6473c8e8832d1ee103f675c839b0e663aac86c840101fa44b246bc14110720bec29d88d71c45284671182fa93ab150c01680190aa526e629f87b0817b0c5c05e495f8a86309a4adcf6b02ce11d464e853b14a925462e785949273087c81c48c5816a2b2a3dfc85702cd0d5e113909685b70a2c33f8443166101c6038835705b61efa440c28b086d21ae0a1874f826e1d3a3f9c5e50c42159c33742db8b22410c06b8eb90736164c291844d0fe60b6c55e8c1b15910b6e82185230b26035c4358dad1ade450416d486b81ae113460d8d8705163ee457d47f395ae37546d38add05162bea3dfc07106ae1bcc38386371d720e6c2c98ae71bbe36c47b7828b029a412c624435799623ae41cd8aa12086035c65580750b2611347dc8eed1c1e20a48d2888113aa2fda16dd0430876164c291844d249d05c6379893880e30b6c75c839b07de05c495a86370536164c1ab8c2d187a01c454b477386d61bb43f4886b19c20e5430a852f02de1fca1abceb90e0a18dc1cd82870c121bb415490d7149e1f8c3f288650f7a21044628c8b05a22b7c1a5806f03021ccc8f08bd2864f4064792901500fa404a0b8c2db1d720e6c1f792b50c6e164c4a8832702e20f1414586ed06d60aa4991432785162b246b786ed06d60aa43df417185160bdc30480710ee6340c6018bb115521a147f3930315e101c6154836b0dda0a2c2e9814d1c0e0e1c70a87b90fd621b43f1805f00e20b3c1ca8391020a1854432832702e213cc8cf89fb06ad254675c839b1b5a254456f49539f5e00424a8c58d22d636f2434d0ef04b91efe33f8efd10be21a43f487bf0fce0e541688181070d25368ed941d063d2486015801925e223d2096c12d249604ca008ceb907360ff41fd8733107200449d08a6691b30c7c025924685b71bcc3838c8105b6441a46bc491176d0b6e31b8cab0ba60b6c81e488f8d0a19c20eccabf190635ec0ec8cce90fb162c5ac485596fe2b9a166c95f14ee0b1c1608ff6852b0b3474082bb1cf900e614a803886770cec42a48578a7647ca425d3031dde2ad2408cce912422caa080cadb124229c207dc9491c4503d607a810101f638ea07ace9b01ea3d823fac36b107e0f3c4ef82bb11091e064f9893f1c451d5638b8f090e731f9c88447359f3e36246df8de500ee37b2391c36b25de13ba385c5d315360a2c31e8810886b054c14583871d2610d43f245499416354a29cc6df1d7e236438b834b04fe1ffc6a583168a6f166c39145118cfe477226bc9b90361080e7b590888363135c0ef895b08722e0c0d88b05172a14dc5eb8a8b04061ad226bcbeb014f2e5405381411c6910e65ca80a7028213bc3f381df172a06c436f8f110e2e1c34389870f17da2e841b78be683bf3c445ca80a70282077c3c08ba083bf029c0a08b9503be2f9c387913283bf2e540d88b05014e050429b8bd7175608ac85481df0142356c0d4843917060bb4581918107820da413f8cb6887306c4582820381562eea0d8cf11172a029c0a084ef25e61b7c8b6887c814f029c2c98438814f029c425407b80f60432053cb05036210e45ca853717ae254c053858b1c46256c5e88bbb1516089c0a487550d6a1f9405080ab0f32216c5c185390352080c88e92e3234616dc1bc88e11cda0c7a101c711172a14dc5eb8bed255a135489940a7960a10e42c58bd10e2214dc5eb8bab04562e5436f86f31c461c2c5dd80a7239a035c289820317da121c2cb8f112629121e82c8eb32061080e29b82a517ad06c621c82030872121c5f58ba10362164c58241b18a6e2f5c5ca8a11151606c43fa83af17563b6c5f6448797421c4c5ca8f1121a510e65e4843917d649dc44c8bbb17be3c442218548887310e44ad84d6887310e40538baa88732f2406b8b9509ae256c28892a906d6121c2c68bd10e6a2104151843917751cd626b895b0a222f249548b9506d6121c2c68bd10e221b7c7888892899f223c2774487972a2eac29b8bd701ae2c146ac8153099e331c0cd9053090e398a288cb9509ae256c5d58bc90a6e2f5c5f685111a322c12288cbed09ae256c5d5853717ae14442c682a517a114465f6853717ae256c5d58b9501ae25444a68223046221f41e786eb06d61b7c2cd816d09da20fc4ef88850a22) (ReplayFast.packedGroup 6 0x3a5c7488e791d3638ec74c804100c6097c40b840f035e4bb2056c2bd1ce644e2050caa105162ae203ec015057a472c13191d280df2c641458b42807f14ec95a86f31d720e6c7118491093e112c47884630aca41645db821917b6009441c80cf08020fec88c8a491cb63c947979007007e119c17b88e109c201f40fd806e80fb3f8c15e8e4e80df03dc056901b0eb2016e031833080a3010c0388eb90736059c05a80511a6a016c8ed807d02e24ad402d849909423ae41cd89f323b6014469a80b500e2059c021863700dd016e75c839b00a234d405a805b00e2059c02186f30272028414d82cd07f64ff472d817b00560064016811f0a8604dc17886d7203617bc0b9865704ca03ac4579099149103ae72682bd1f95028675c839b0de60144021807102ce04e405a805b04ba03ac1fd835d06b6152405088211cb6406c08082a907a237ca080c2a919d1028675c825d0736059c07583fb06ba0d6c2a486f3027234d44088eb90736059c07583fb0de604e469a80a1203626ac5909065196503f64d58cb081433ae41cd816701d60fec37981391a6a4ad431b80a10516401c41c8edf05164b3c3f187bd06960b3c1548df320ca2db2075c407019e4e82050c16720360aa46ef4051816a3ae402d825d00e20e6c0b3804302e24ad431b86f308ee03ac5338aa115524b3c1b687e30fba21943de9389119e03f417b80511e4a14f40508491092a11b40808adb0552394c80982f320310406792828b0202197c16d867f1dfa2b12080cf251c96393c72e8e6105a6394c0fc84d30696231411484071402421a050cf2514ce118c2b28561020214bc29f85970142394c5028aae81430db432f88ab05b6199456040519d720e6c0b38a67256a1bcc02884950aca158429f940503d60d6c40185ad0b29014675c839b02ce0284247805102561154252412b8de6014414f92b70a7e15644a840a181423ae41cd8aa1259e1f943cc81eb07f622441ae812b1cb60f4c252846d11c2427c53d81dd075240340b9ce55057a3fe207eca6705360cb2075c0b51d7201c41cd8167008605c495a86370de6476c4f984a10932118c037807d85363f74177406f9e4a0bdc29e832700fa0aa403740b59d7201c41cd8167008605c495a86f30802082405a849902e502d6038804300b63ae41cd81670802082437980fd05360b3450c82b904ee0ad415b93370c16006c13c80eb01de14fc82e8671060a130c82e821f02ce11543a180b5161a2fc45fe8f45182d03f6038805b1d7205c4021839b02ce100410480fd03d609b4154901a8453394c72b80631cce146c73042098286504c06740fd9d7210041fe839b02ce4ad437980fd01d603b410788cd047e0adc2b185612436150424c8491092a0b34104827f060608a413f8e13127103f637980fd02e7159429f817283d70b3415c831682e73ae43798a950b92165207eceb907361bcc95a816708020ff424c8491092a11ac23680cf01fa09fc136829b02e60a7c1be80510606106436b831b0cda19a405a81ab1576363c0f58cca86073ae41cd816707fa14fc2aa8d5319ba082418184bd016a34e46b58b3b18f90c0e368886284532a8464d8c57191a152c652420994e62dbc59481eb87a2317a0b9c6f304de09cc95b85590a7e354c431821f06ee12f41a484f1016a2d146b58ccb18fa39a46ba40fd8de60b3450c82b9056a0adc99b801b04f2036c29f80bd0ce24b7c29e80b5060a3072067c02b10720ad4166405b9d7201c41cd8167008605c495a86f3060603f40b9805b03d61264248849508d611b406783fd080243bc3e282cd1242050c10483130392486c2c1937b04510c4e5dc84f109fe08a605a8d8c8413083c10489b1077d033e75c839b02ce016c0f5846d08d64ad424a8491093203f437980cf21de1f14203892111c2145c46540cf9d720c0c1cd816707f60f5c1ea939510860b34078827f107204749d0805114ce1b945508a73158a2b6c55d80cf15c907ae07e8eb906064ad4379839b1c82118c18983fd07f6210c0f58363059a24848ed89f309424e845db822908521582189c6f31d720e6c87787c5075501be0378b6316420a2c70387b905a60d2c46c407d9586279c03e860e80b73ae4181839b02ce4ad4379829b00b60ff41fd82cd23b6126418984631fb90c4e14d82ef88ce401a114c0b51fba2d1202dceb905360c0c1cd8167256a1bcc877805b077e0ef469a8a7d066a101c1668499214204441d585610b520bba02dd0ef1d720a6c1cd816701fa0c0c95a86370de61b541bd805b176e0f0424c8d35059a10045338aa115d22b6c2fe8a9281fb3ae418192b50de60e6c1ec8d9501fa43bc072930305361adc1e0805b25c505ce75c830300e20e6c0b3804302e24ad4379817304520c4c87787c5070a0eac24c849108d611b4166892111c2232e46583c1077a34d410a89b091970ba409590508757390449083aa870b1bcc75c839b10720e141d5cbb70daa14fc1df8f331c590e163e292b50c6e1bcc75c839b092212542368517080e0e1436a853f0aaa0eac1df4385891e09fc95b8419053e0da402883850fc61dd427f8865016a3bf46c34517a1de238411a8aa307821b5428b431380e205c495a80431d720e6c0b3817306061bcc1fe83fb07ae210c47a8839091e07ac24c849508da232c08e805106260a7c44390832022)) (q (ReplayFast.packedGroup 6 0xcfc18c413f821a1bdc1f08a61124207240f640d58b2601c42c586f7089214ec919856502ea3ccc09f83d903da009c06a41ed8062221c857413f80e21bdc29d92330b263e2c68e4071889201c4643813f0aa214ec9198593036a347430687ad067e0fb41748d69006107ae9a185f728120f4c0f7831a827f01c4643853b2466164c2c5813f0ac23ccc14f835304de4d0ca048c14827f162c2c78c870a7648cc2c985b90bee0a7c41c807480e314ec9198f4b08de12442498071047a083410d8217034a067c2c585630f3e1bcc3ba8b9703d501c6038849308da14ec91984490b260e3409f802b04e209bc92083c3268650241e9924683d705040cb90fb2266329209fc53b2466164c2c7858b129e00c42dc8175229226c40cf813f26f620745c6831a80e3124c248846f0b26043403881eb004e038419782b307d64ad41fd82c512ad07ae2c9846d00e207ac224853b2466221c0f6894f006205d409f8b8d1a3907b629d92330b260ba468e41eba68650241e981ef063101c62c9810d08da11bc3578493092214ec10d82170ac61bcc90f807117d501de7cf87350c7634fc6b28d4f00ee357a0eec05900aa388a0ecce23089606d401841d3850a006c32041af83a62f320d6d0e50ef1035614f80d482e70a7c0da41438b261fea09cc75701ad04ae3388c2f0ce9044e3b18de6810f20a40898086823f07645a541098996035a069c03101a60592080cca5154229ac1138b1481ef043412b83a5018e470c8a391211d2a452c7ab82bd099a2ef207ac1f101ad03ae1448c3c819f2eb4583822b17b1032e2498998818f2acc56c40af82121292056c05900961292050cc2b0dee23cc5c9869f141501ae37b853f0b6601ac88987831b2a1cbc10b846b08da07b40bd84bd0cce3fea046c011074101f678191d5058247f203ac27104de3eec973407194d22244164405184ea224418b4041938240a201fc95b0f7d004600881b0802b14ec4ea8bb680233ae41cd8071007e1bc4383864b002a00447078829011a24fc99e91a51852036400d801902f6336c0208407063e1b5c1be83b5135235047ee8b0a808314fc3d88fdd1645004675c839b0022163c17d8eb907362a84050807500fa398a008c07d00a23ae41cd8aa10de238f4383864b194a010441c80ad0c42189c00880af0a7602d671180590aa502be75c839b20d631ac3c690732081004675c839b00ea398c75d80fb002206ac1248a850ab63c2a056caa1176e1b5429f853b019602bc0568ea2815f2c5c05a82e080833ae4652807d00a21b6c1cd8aa10de21c1c32580410da2186c2f2861d11623cf45db8cb50b2e2754245870f0e6635c475190c5162d010675c8ca500fa0e6c55086f10e0e192c02080af0c662c5c17080c7152a083c43589f704a9031e55086f114ce1d3c3ce8bb720b214fc05acc6b0f9231b2057c0751cc6257c5db853b05f502b669b817b0e86299a020ceb9194a01f41cd8aa10de21c1c32584730c4e01042ad80a100ea1ccc783886b0a563a742de8f0081431bc4383864b01ad01f675c839b0de21c1c325816710ae229c31380d71d720e6c550807501422c8a028ceb907362a8437887070c96035c58f807500a201f40b38857114e189c050ceb90736059c550873308023a742c78227194901f675c839b0de21c1c32580511542035c03a807d1cc50146707808d127e4cf48d2878101b6006c4b080a0802b00fc37887070c9601c475c839b00a201f400a8e0f011a24fc99e91a501b6006c050d00726da235c80d40158de21c1c32580d71d720e6c71e80a119b602b429d8563015e46c456f8075205a015c027858f138e148c00a8d86815f1bc4383853b0aca189c3258eb9073603ec0208ade815b01f437887070c96035c75c839b02ce02b403a8e62815b3ae41cd8ade814301f437887071d720e6c05081670c96035c2268b112081028603e86f10e0e192c75c839b1c7a14ec2c580a110ae431c56387f30d920da43ba90e481433ae42c5858f0a760e6c69a8e230aa603ec856881f00a6050c3ce8edf123a29245c28b6b16b6166c5ab407d8de21c1c3258eb9073638f40a089611c4614ec3c08451103e2edc02c80530c4e186c56f804110d634d45248b6680a300fc038805080b7114c029831e80a301441458eb907361bc471e87070c96016c29d878100fa0504711855300b23aaa03ec0d70516381c3c2858f00fa10ec5a48abd06ae360203ec78100fa229c1018ea680fb03ec728405b85163ae41cd816705f63ee42268e5d234a3ffa028c6f10e0e192c75c839b01ae01d45f18abc80870a2c31e91ec808301f4533403f82e201c475c839b0de64ad40218051007e215c54688a709320ad402d8eb902e21bcc95a80510a7601c4021803f0736215c0378a8d056a1264453804100fb1004399406f818e40fc2b1405b809e4464399404182e2014495a86f31d720e6c0388043007e215c248858b1ed611b425d8a8d056a125424c88a70b1e11dc0378041234e098c8ce40419d720e6c038817108ee01442c786f3008600fc42b92b50932124424a8a8d056a162c7b5846d097601bc453854500823da45a481d321b10106797911b01ea44ac85e91251d1e44a47a884e300820fec20788172246111c05781ad00b62052037c54500fa0284067806f044e02b405a40cf994a0a2c6be40b59e5e) (q (ReplayFast.packedGroup 6 0x2ce6eb8b69044e02ca071cf9f0dce043413f80e281ef21545708d031375038e11e80e1a08a1192059ccad16d236fc67280b31e89034e1d08203208d032e013853b01961bdc069835b06ba067477986931415034e2c9807101961bdc29d806f004e06742db8ba50aca124c2c7844b15be034c0708a670cb60ff451540e182ca04c45a840d3804e14ec37b807108121d749228f8b0635032e52080af0eea3c546f440b1a7c20c7a013c58f01620f3405880af00e210bc0378df101961c44013858b15a1032e6908df101832e5c59c40278e22009c2c58ca0804f1c440388d2100de0e8c2258449085e009c0a4859310f9009e38787130ba613bc70587e30fbe009c43288090c0a09fc6978cef1bea221c0dd40b1815e01bc05840b38292164c5b440b19baa348c1d18adf045e453c2c98256815f01bc04dc0110109009e013802501a501c671180710b2601bc453407180de026c042806f1e0a388c2c980711a860c7415c858f0136162c7b580af0ace271c25d80e1236d02be6a1810d028603dc08d92c0813701c40378f051c46163c008835d0c9e4b0472184a880e3164c0378f05062e0c7c15c86a509ae02c400883a109ad01be29d8593246601c42c78e230b16057c04d806f108602bc8348a890166004c0608d1d03a61bcc37c8f9f1d8604fa060c0cb248e12c435280c126f635ca059c0e3248e12c47e9937b0165038e18f81d3286649e4059c6f70c6902be235848f063e030405783f680df02cc237846d0a7648cc2c991190b16026c3d5806f00220d742f080e302562d740ca878b17361b9c3cf86fe832b2d745c9879f0be104ae6f8812b1726487c3278b9717222faa095cb8712ad038e037801101c602cc23780711c46066432784aa80df14ec9198593223201c43d580e3016611bc2358e230b16026c095815f0026050c3798eb9096201bc32e81ed03a5050e1cf8b8e81c702cc236858f064502ce0a180711c46162c04d812b02be14ec2c792330b2606540bb8f33031a4b7419180b301c613f427d94790bb2157c21681ec832b050c2c7856109f60c8a0a1c53b2466164c88c834b00e2388c2c5809b025612940ca81990106220c75c840b0ac2159436786f7085a05847738405002637c462689ff13a504ae6cf856722ae12fc25280e18ac20374441409b8b16026c04fc02f01a9026e038853b246607ec83480710b1e11ac711853b2466026c0fd898b22b635240088593013e3e5c5fd409f891e072a04dc58f0256079404d809f01c2210c0a189a50ea234ca0f2c0710b1614ec0f280d5131d07960388e23131604ac0e5827f1d72050429d858f0b16164c235915b1a9218dc0f280831106159436786e10dee29d41f2820883cb01c42c7846b1c46262c8ad8d490c6e079409581cb04fe3ae40af81410a7648cc25280c10c520a5c1918c0b07c6455416e90ed0dc208261048c4d2411082637e88990fbe0e1c39241cb80e23ae4711815f0a76163c91985931cde06d468e898b05d641a41be85f508d6456c3278d48825701c4711815f0a7648cc2c981991f2e102c32e898b025639bc68e82eb20d20df45ff86cd0c9d04ae0388e2302be14ec065c39f0de612c2038c53b2466164c22480710196163c2c5855101aa0764205812b041208349228c0d142a098410792bf259216e418d8c0b063e072c3db84911c7e0b5413f83691f3e08a40a286e7180a08f423290270fba1f9c9c488a30dfa3bac93a8d22847b1c5c37f87e7204e328a114cf9f1832348438b87e7070232e2106c19f0342127c8e64209819619720ecc1751e6600c446a89a5008904ae29d90330b1601c422492af0ac226c4095856708da43b417386ad0cdd03562f681d88197035403884490a7648cc2c9858b0aa2032c0fdc02702e5032e0659245041a0ffc3a2824b18160b9c05083ec8197080c68e82eb004600c40ba819f1b3a032a06ac0111f3e01c42c78449085e14ec91985930412162c2a88405080e21a4101835d223202840868fef01aa34846dd8e3903f50826125823b0b26491403884490a7648cc2c58551040606d406a4203853e09cc0ecc2eb0255035645b8fef0d2203c40e5803108da05d46ce856480e314ec919859301aa04340ec80111d863e7c038858b14c20714015858f0406347209fc2d5027e09f2101c2d504f609f450b813f8dee04fc1b3921f08d107ee6f881e3972e2ce409f41c583f63472038c1d90022164c06a810d00e21124217853b246643bc43388e5110e071479982d505d2102c65480311be22d446f48377243e2e5c327882d23ae0aa45f441d980e2112429d923303b224ac2c9858b2182076406a8071085e14ec9198641021a1b8437986f70df2080c6f841d98b1e035403884490a7648cc2c98551036a34740ec8175081607ec49081e30de6303492941fb93960bd406d83d283c705d40da853b2466164c68e8867110e0b940f18457063e4f3c92940d580e2112429d923301aa2c3c47240d58a7648cc86f86f30dc2162c66c827f1f3e035476181fa84073b0c7cf8c4d073e265c90286591f6a267430c41fb8df21bcc6f886f7085e163c0f8c649027f375c6df8ded167e339206accd916ba2f1a038c53b246601c437b90df0b2601c42c584490a7648cc08680d508da11bc24884931c7e04fc53081f101b624ec1ae82cb11fd07c61e98e750672) (ReplayFast.packedGroup 6 0x36489786a5004a14ec1d1818d0aa2163c2c591ad153245bc4d886f9077e01c4079402f8b261a9404c8015004a14ec2c7858b1c46015c40f90ad20fa014c06c8ab7153200c40e4841b1e92157c36783bf01e6194c39b402d938a20da00ccb390e6900562c980150032009401386970b1600b42b3822c805b19543174019802a00b4421802f0ee2162c00c806700d601cc4a74019805e005400c8025007d00b600c802f002a0094022802d007f1dc437b853b007e154a016c53b0dee0054016802f008a162c03980190ee20094035812d00dd01ce2f68aa680df1dc41be81d90bd63e82035c019002a00bc3b880250a76154a022c02d003200540178771004a1a5c241822d0bca3a34018841d183d00b600c802f002a00b43b880270b1e1bdc012804521da019c34b8a3109063a341878311006241a4043874f027604cc1d1825713e20c040868a7880cf00942c78015004e00bc3b8802d008a43b400c86f70a76388c39d812d06f901162f285ed1fbe03e40339069008a492a033c3a304ae454c00dc0c7028a2c7200cc025004e0054017801b00320df4016853b1f4218cc7ef858f0a46019c1a5806b00de043402c839f099501be69086c080d700b402586a513e9019e012858f005e00540168523004e14ec00d801906fa3e847ef806700963f0a033c025003618cc013806700ea014c1d184ca80cf006c00b8027004a0c7c059805907460422016c015005e1dc401380251856162c04f856f014203641ae84bb240200b405b831f016618cc02c804b0742194c2048743099500b600a802f0ee200542b780a10b16027c615802f004e1bdc01284bb0062480423a802d24020d7431989b5053e0c7c043810f00e500be00a802f0b260dba017c5930b16005417686f71856131477283e111f63f1c54f89a4804f00540088169004a019a00ac58f004a14ec013801100d616dc2da80150a461bdc7c58e3f0cba1bdc3198651009202fc3968f730c421acca148ea312920c7200ac02700d616d471f858b25521bdc29d85930d6201bc39680151c46431c91e8564802b14ec01386f71c7e162c01285930d621544037872d1d66005416592a921de15242c7806b259a064c7998633005e39b4089801124c2120446d817d074e151405794291056077c0a7828b164502be46d86a90872053c15e82cd051a113c14a406f815e01bc71140af804e4aa40128e3f0dee25242c9815b00d616d42c586b10a7640dc73a85b7103e07242a882cb0c66004447d86370b1e148c32880af08724b3435488db0b960af49308053140a2d9c5b887c1164502be2ad862520920ed49e7874080df14ec01386f70b16164c95490c70aca026c0b18a89071206d468e90690f5a109c366406b9c7e4aa437b853b090e354c2b187671c45009e0138593021a1bdc29d92b7053e009c2c981dd0219009e2c98a61004e01ac057858f00de0d2c76186c080df009c035802f00de3824059c01d1cbe41a2057c6f7223a0f642d985b70b6a43bc35888e11416092c488406f80d6009c0178075223208dc0858911004e01ac04c802f00ea0094016806e80eb026400e805320d100b6016881f20d101be04c802700d600bc11b810f004a18cc352803100de106c23880718ca61212037c02700d6026401786a50b1e08dc08780310216009431986f71d46120439b842f083e1544668863701f6347416a83b50e5a1a144168d2c805f009429d801b005e0de42a9858b02c101ae01386f70a7601ac00d873a80d701bc03580990dee009429d86a500e2388c4c7912f23ea290a038c0990d4a1bdc2128053248a253c679406f8dee14ec7c5406b8dee009418e806b02c61bdc29d90de80d7388c02c89b480af24bc7114049946e0c5a013c58f004a148c29d86f700d60094038858b1282009c00d801906fa27642c78049074217fc87e921d206a2f340378aec80933e8437b8f8b003a005c00d805700aa013c02483190bde0d742e18b9280e326840354027874201ac2c786f7004a14ec3ae8f8b0b163b744a080710bfe148c204911921fa487401381af1f2101c692c940b0e8101be0a4869518b501ae012858f0746095c06380278a4617fc8a640258a7601bc038844b004e164c37c8f190b1e25c45e1802b004a34d40bc81370efe410c03589e3015e004c03a40afa5c623847c58a6e80eb0e8c12b80c723123fa2035c071004e164c912806f0b1e14ec4b8858b15320f4c78c8bc302f216e496590431a6a20e408683a106022dd2013c06b01ee164c057802701660a0c6f880711f3e112c224842f0b1e162c6dd80cb04fe034c01880d500ea249c0f840cb8b16163c057802701660a0c035859300e201bc08d8d250195046e6dd8df11f3e10bc69081e281a700ac038844b053d01ae07b8593015e009c038844b089201bc29d86f700d61cec018811b01420d74069411b804e02cc14180af00de01ac87189270b261bdc07b8df10ba601c42258449085e00ac49081c504fe3c2207bc071089607ea071c3a10aad032e90f837707422cb2059c5930b16038c01380cb0b1e01c4225844900de14ec05982ed1e7e239436986cb07ae0f0c69a916e8167038c2c7806f01662b4c5718aa9159a0ebc53840b380e2032c2c780af0896112405982030219038e01380cb0b1e02bc038844b00de1bdc035859303f60b6460280f701c6))))) (q (q (q (ReplayFast.packedGroup 6 0x24404b8067012a3dd417482ed1e5e2e347ca83bb037a0b9403a808f0de6022453183cf139102261479303145603c401392b52086179c310852302ba02043eb40678b1a02241768066811316340388211037a02240598067a2ae019a044c6c3011243d46a64089897e10ac60586ef147501d62c68071011201d437790f521ee10ac17680b3076e084203ac08900ea16340388091012a02bc05b86a7017e3dec06384bf1476302a063c07101223c9404a84f718763ddc7aa85bd0b26369c475814d194902fe1dc82ed03e630ec25f40b780e2163404480af00ce02ce8c08fe712d22832057c093012202548ab84e505da3cea044c071012e02447d1407580ea01c40f38f2e810f07d41598f6c80eb163403880750a02019c8c084b900aa080a03ac4bf2302027c1c440718b1a01c403a859301260254044808713ca269c3d48980810f024c04b8711010e18aa044c093012a27744d187a912f5021e36d884d010e42cc4ba4087909e1ffc42686db119e42cc4cf407580e2024c04b89af1442261c46787fd0b2621343158a0880e3023c0f480710b1a02ec05c80770126025c04a877500ea28840c28a4480eb023c05d80b900ee164c03a407796060bb41bd83c107c22f7203ac6db0126025c04a877521ee38444548d9125fe283c3158a2280e726dc5178a1b0c56213c3ff88cf133501c62c68093012e28e44e48a6314522a042cd884d1182240a037c093012a4e2403789bf145e0ec44d3406fa7124bfc0498097012a2a042bb83b3136d01ae0e685670de63a1c2b4842b01da1452033c423098101162c490f6805f41d431540078022297a002c6fb050600fc002802f18720114017803f000e019c42c895480cf019c03585f91825019e0358632808b00bc610803f05061bec002403f800e011401f800712aa01140a280671d4101160229277113231dc5f08bb2808b0114035c643099101160038954807f2a3c1554007808a001c33f83cd00d600fc685406b9b6e19fc22186be800f0a0c0228943028a00bc0038d0919fa30040128cf9112a225c93d806b197e35748da8e590b2e33ec7658d010c721f0c5d4406b8b1a33ec2cd829d0da621fa003c1450b2636040228477005e01ac0038d8f1f8222643ef8c8515362efa003c6e724fa225444b927b1206167c450885b14ca0f3c72c88a3101e1fa444f8871028a3ac42e28a1f045e0ca42c68d7513ca27843ea82a912fe001c01d406b928617946c0804500d612b46b783cf112a0a740688d790b2e3b2a035c04513d212dc64240459286011401282bf00d62ebc0a2806f0cfe0aac2fd86390b1a370a037c67f028a1bec68b89bb0e2216346d0406b8df61c9437d8943057e011496b802500d6051485289bb0e2216345da406b9ade175c1b586e70e2a051436c8a250dfa17cc44c888d00cf14c42c68d78808b00bc6108943057e00bc621867f028a18e427382ab0e22164c2c68c24807f1914053402f85060bdc00dc6fb040100160028593002a009429d801b258a3e0c017803f0ac248542b2820f06be1b3c022858903c21934771897c808b001400d8f83005e009401f85930ac20d7c9628257032e04e2017c025000a006c96285930b1e331c12b819702ae035a00dc39f00361544002401ba29e00140178593004a14ec2c7801b02c6162c06b804500ce01ac29189fe80d72d2c683822b1b05019e2c581630b26004c086804f813e0a7a022c5670a9a062c2b092cd011100fe20d90888033163c29140058b1e00bc2c98015004a14ec711858b103e00fc00281c9008a158400c804e808b0094711881f0b26162c29d802f0b1e00fc00281c9002a05ec0358c0d00323cf42af86cf1dc6019c0798d4d181a03740c9806f0a4a13f4337804480333534606842f083611cc2b384f908a201640868dbb1be201c462681291d8601dc00c4071882e43a45b0406b873e01aa037c3e51056068c63a406b9c46162c012881f0a76164c017858f007e00140bd81c9215a40dc00a8067198e28540c787cb0166154c20d855f0eae1b3c45680f280cf0094711881f0b26162c0e480150a760c040d3804d0aa6106c2af86cf1dc607ac0d19208800b03b469b8993009e05dc69a801b04160e8c1808fe9229a45447ab90c3000a452a027c5611562158a01fc58b1c46163c2c98015004a2a6401f8219041e013c0d0801b229d013e54183a2807f00942c780150b162a6429d8e2317b6207c0178593039209642dc93a51a9a141401f916f1c1a1b3c3378ee3008b004c6268bca807f162c00a858f0b7214146a693a51532164c12c80251c46207c0e492a517b6165c8569037085e00bc3ce803f08a2016402680b3021a0ac402286d31dc6188c07940458cde24c46fd80451be2357c6b28da510f100fe21784210cde004c01f8193008a2d0467b8d65246a3542022c013090220ac39b8cd116e618dc3bb403f86022f345a08b4b16c2144c90e402f8b261a94012802f24f244bc01f8045009e163c00d85e301ad0116017803f0b2644bc3528025008a013e844841b027101162c9802f007e49e435281a502be0054a198ab701ba0364897804f02820264012853b0b1e162c8d68a99008a157c39d8a9f006211c48fa842700ce1d7c00940679b763e7c6f88475036647d421383690ebe3b0c0d640458d9e15741df8478807f00542c99433156e) (ReplayFast.packedGroup 6 0x4ac086827f0506045c37380e1005d04ae095858d16ba0a9a095c283202e1b9c44e85291e2d033e06782a91be103567ac890309ea0f3c1b5880f0fce1d2c1f983f5204e4ba408181fd01a904a686b8f8527a9046e2d581138a324d32051c29b0219001e00380a28213001c85840fb800e147207cc00705bd03de003935681e7001c79640ef800e12d2076c00714390396003935881ab001c134405d800e0172069c0071305033600390028197001c3b740c7800e1daa062c00727b902fe003876c816f001c3ea40b388fe0ddc3ed84fd21264882028c26d00a102be6618d30815731a421d843e812f1a04300408f8e32023a04ac8cd0b62173a048c92311dd023e64f808717a22f8c6bc40879b9a021c6e580d71b7a023c6e28679087a327c71f863711022f42047c08f0121024e38a85a08123327c6e185d30dde4ad431b8bd105160dac54d82a907321f7438a8772811f192c444408981563ca2043c07100eb0a0c6de4071993e43fc6de90a503bd00ae1ec802b02d61f12037c14d070501ae058929280cf089c7f4402f8db21aec11e871318a900ae1ec84af05da23247f380b9078208547c74027a2fe0dfc59d400987fa095a003c007014e00ac5318007005e009c44c86e70dfa1914038925714a6179400488bb10123d643b486850f66258a015c071005e001c013889924ae294c004816b175e00ac4b340099366264404a802f24ea1fe4979800710ee009c44c86e70dfa1fac7f582c3018a002406680671f8240a41574067812a001c017802711321b9c37e88770fd63fac1618946804f01c4013827f011e019c1b1806b00ea001c37d810d01121bf4037816b0b26345a037c02f069601bc34285931312286a033c7f7005e024c0338f7d12dd019e013827f00d61fdc00388cf13460f3403340278fbe009c0438007204e164c0a2898681131b9c0034027804e16243ca802f147216344804027908e15143ef9027004d01ae04b8093108e18ac4178007021a022403580ae811f023c4b389910522292a047c7cf01220254047830d0d02292a047c7df011d01d64c8800700ea02cc2c9810c81671f7c528407580ea277403a80970126211c3158795012227944ba87d10b1a243a057c58d13c901d603a8a4a811f409c4ac4089800e04342c68a20810f409c4bd4075913620bc003867f00d601d401f406f80e200bc1f782ed1fce16340374075800e1b642c4916d140501c6003802f07de004a017c007005e2722035c097012219fc7124067930e233c4d7402f8506292a013c093012e25ec3158980800f001c4e4802f004e259a017c02f000e077a017c02f050e2642017c02b00e20d3c048809506161f4c3cc87870f9a4bfc0498097194a16244c0862b0b1e25ea015c36b012202541a782870f1d009e52f802f004e01ac033802b000e024c04b809100ea26044b98905194a25ec298822b03b501d603a8a1301260244043407580d6019c01580070126025c4858917122618ac427879b12ed00be0178a3900d701c403a806b0126025c048862b109e1e6c3e8899080eb163c509406f9a9a3b92017c071000e019c52f802b011e024c04b8091005e28bc4e8899b0f0e08ac3cb87930f32076c97992ff00de203429785310aea286c2cb86f320b2158c79986b509de409c1fc88f9028209fc1a58e2302ea0c7c20d805303d900be0498097005e1e1c3c992ff150201ae514806780d6019c4cd806714be00ac0038589120a25cc652878704561e6440687c701c9019e0038093012201d4033858b137a021e3e881531c41019e03a806714be021c0038093012e1e1c11587970f324bcc406902707f20fd413f834b078a354c18f857d0af61ca486540678b1201d4049809101121f943cc87d100cd02262c487a100cd021e03a806b000e274404385891479021e3c3879725e61e842c58a1a80eb0dac015806b1252297c377802b01ca16cc88992b5078a486c34287830c6e23f40b784590c42294c37682a9072643cc30b406b800e2724035870d00e21e1c3cd89fb149601ce36d8dce80e300ac48f406b8e1a16244f58a330cfe1b6c04b8091111620c426e844300cf162c6d3402f800e2722015ca5f000e16442c68a290056164c03387110126025c4ac897512f61a0c01740678056164c388806712ba277434187911279019e36f87110126025c3158849109a4bcc449896721ae1a0c49b402b812e024404a80710b1a019c03a806b1eea3cbc0398d5320623de468986c3005604f479182f480e701cc038806b1e5e024404b80951eea019c0438f9518fe252a043c09700d6024403880871f52019c03a8fa50e3627441e389b6810f01cc2c6806700e201ac79781cd00ea025c0488c951f2a158404b80911e5e073479880951eea47e404b80910c5a0e2c7b640738b1a019c038806b00ea024404b80951eea03bc79780ed24fe00ac17a813d082a01cc3348e4480e73cbc0e692af0cdd01ae03a80670b1a021c07780ed21ea140c1f4806b00ea40c4033858d00e2024c04b80911e9a3d3c7a0871b0b2601ca043c58d198a159c78e80758b1a01c4379807501da085410c8b271e5d01d62c6806700e201d42809157138e1dc42dc40758de6025c04880951eea3cbc93f84150b0200ac36b80750b7215c4334884a80eb024404b80951eea03bc28485050bd2021c529406780e2)) (q (ReplayFast.packedGroup 6 0x99c10380e880f749dc44b927b1132349c38686d900f6376442e40e981d20a8c219810881d3195c0db849719fd006e0e7817d007e006c4c28caf079e49dc75880d118f2228c0fe84f5101e287c081832901ee038e2cd80b78b1a01c200dc0b70035038627a80f6816f00fc17b80b7192e49dc44c889711461f7c3fb927b0fd2203c81383f304fe0d2c18b82d51f4e26b467386e701aa44040689307055a03e205bc2f7007e49dc44c8897114649ec3f4880f00f6281c6d786e706d6326406a8a1f1eb23e0448183cf25d2081c98382ad0d16023e08180b680f720ec009858d0d9201c417685312222362c46885d1107900f601b8baf007e49dc44b87e911321f7c01e807b05ee023c8308d471a1d023e93b88a3101e225c3f4927b11321f7c4768e9f155a240c8139101143e0c9415d80f880f700fc01e86e30e1a49dc44c87df1146203c03d8e9f15222ab481383f3060e3ef203dd2771146203c44b87e911321f7c8308d0f193224540bf84ee807b00fc57190611b5d00de5e0807b007a1bec0108037074246942c980d7089a148c0ab40378b2600f422686fb01ae239c2918655006e121201ecb9d04fe2f0437d88e7144900de37d803d02fa23dc3b2922b0326066c01b403d8332239c32a922a806f0fbc7d690bb20b645d401e81d703f200dc17b83ac80e3023c0088070811f345464f8dbd011e373487f80878e1a1b7c04340bf86d60f3c3f0408d9d4a06c203ac0650c2901c603a80711b9501d603a8dca80e719fc3868f090e7201ca043c087011902ee36d867f00e64a3c51a92bd0e961b147a940a7828a348c053803f002a028a053c1451bd6038405380ef1205029e0868013028a02fc07080e9079e038c48a81030cae1b9c37d8b9713fa039c0538a471db20b0c1a68371017504361e780e10d0a1d24077c8bb0fbe1bec086827f204e3d9a071c3cf0dce201c8ac80e281d31b9c4ef89890d0a038e2cb86370df62e5c46988e681c302fc1e780130dce1bf41f38e6b112e228c3f4880f07e60ca427a83cf0cae24540fe81030d1e034e40288510196034c031803a817f03840a283cf0c121b9c37d8b97014e291c5b386fd07ce39ac15488970d161f643f481fd044a03bc619803b0efa02fa070c6090dce1bec5cb8746817f0dd43ad40bb801e479444284f50d1e07f442880be8173040c0fe80b681531c940d88289049d027e6f186871bd5023642e871711760352043c6db0e2e1f9c42e88bb0fd61ba42e981591eb213bc1e78c9926fe2bf4092868d0d1605fc02e4081802a00fa025c22b15e900fe01f8145103100fe005803f003600a432b81cf00161bec17b858d05da05ac03b8c0b063a0e3c327905f073e123c8f18f9323860cac13283091dc2012c1014077813202e405d8077037e06f45ee403f8b1a016c01f8c050152016c01f800b1a462424040805b010e202c44d9276810f00fc3fb80e104fe15fc67140818df6002c100405b8b2200c603d8bae8053002c009401d80521c5438540178022005c018824b001600745774031822e3dfc129401d802e1bd434b872d07b20f14241897904a2002c00e82470e4a05f410f80312226047a018c17d043e46246ee8b7519de1ad43398dda803b1a5c24180a0802f004400b801d172e00c47d7800b1be2470c02ac2a9036100c60058403005e1bdc2b78978805f0a6c52c401d8022193a00bc3fd03560ff4046823b049621a47c7400b87ba0eb4043802f0016015401883db002e1b2c393866f0ade46cc49684f711c2007405c92471c35005e02a803107b20f6c0058087005e11ec04f805b002e090c47080f1004204cc1c480b90911016e0438055001600c41ec847b005e1bec04f801701c50156005812d0506021c01780810dee03a402d847b07b615bc07880551c35016e5ae850b0e5e165c2c98e0100b503a637b813101031bdc043800b01020f64010856f00a902061218fbf0256101a02ac3db08f64d7460888dc801704b41418087005e002c0188b5d00aa087c12186f70e5e165c2c9805b0a5a170202dcca51b7235f45698dd31172369a02ac00b0062021c01786fb0ade101c20288e106ba137c0408055004204cc11a848f00b6164c22f40818e5e1424396405b8d9e1bd494e864f03e63aa42534031805e00c42b7840711c21a74074872d0cf61cc2018c0870df6090c1d0840300b60082005c08707b2002c12381190062210c0504031810e002c1218b5d07b20a0c0178703113200c409c877505fa2eba018c593010d002e04385930ade020406e803100aa0f6437d8021091e117c5c980dd0e4e1a8c283864f0946002a09ccc5519ae334c55286e70e01015618a80208063021c2b7808107b20f6c141802f0b2604e40f9813300620fec010848f04fe015478d820316ba13044ff8a2518f500c618d831f01624d7402a80e9006104e601783d91a2604ce41c80208103021c47088dd0172047437d89db0102491c010412d8b22021e086827f005e04b409982bf0e3211dc04387110df61b643738b97047a2894232413396ba1dd40178719025a11dc0438711137504c63ae86fb0741016e1cb86f712f1002e319800b084a41ac02d4017802e05ca096cbaf025a18cc31f82a6825b1d9409683d904b60a0c0178c051d8104b637a872d0d2e2d74017828309b617c2095c56f11c100be2d9858d202e) (q (ReplayFast.packedGroup 6 0x410c422829b06c20162000c0250de6026c29d8ba702823ae495a818d0c6e158c2b28bf50922163c01b87110526052489980df000232ac0d88bf7241610da09ec655235104b638880a6821b03bc17b809500b61c941b686f705aa04340508b93006a0d04505812d030a04f201fc05b0e4a0db436f803f006a03bc2c98c11016e013c37b853111c6045c7bf8a0b030b1cac35088f2827b176c08b4115809e1c94086809f014604244f68443000904360848593009e16442c980b70146324c08680810e22418a086c591016e04340c2806a821b04242cb80b70e221bdc39783c5010a034410087250a72016a017cb970c9e0e840174095808e00c2042c0b7008e042c02387110107001439281152109011e0238593016e001438786db0cf2224c420810d0546013a023c04705ee073c01a816b00660bb403b8b9700a2193c1cb8c0b00564fd41cf91c323c63e4c195826506123b84010875125c2020c1ef813c808f164405b806b0e1a001436d8085008e0bb458183c10da60f143d9808102121a1429b4047806a02140358081014612cc2cd80050baa1b6c37580470d8e0da448d83bf109a0f144608e58810b020400286db00d606a43928085006a17542c9859b0e1a013c375836b0a624be46e44047814612cc02385310b26013a042c72500d606a43868109012a3f9c3428084812b042403581a9000a1b6c1e28094810b1c7404241858b3602020bcc4b30145010e00281090362045c0b980430e4905ce2c78591002204620b2c6db0ea90586002828b0e49021e57c867f010d057e83b918482bb11dc23040d7891a035a0adc45b01ad056632380d682af110406b414f8ad616520a4c56b0b7101c62c38070828b15f40384107838201c207dc53f00e103a608380fa813b0274074406d8db601b20a1c6ed260d04fe0c8938481f713a407d413da1de0f2a09dc43b01ad04e658082a916c504ce56a80d6826318f45d8412d8e561cbc3428662825716cc03841258a26035a002c0051bd1033e00280ce805f0014017411f800a2bba08dc00505f104660028b7a822f00146f84115800a275a089c0051d1104460028ed6821f00142ff410d800a2f3a085c0051e8504260028d2081df001453040e1800a296a068c0051a5d028e0028d96813f00145ba4081800a3772035c0051bf1016e0028cee809f00146da4049a6ba386a01fc0051d8500d60028df480630014625402987723d92009c09f1bbd002e081832901c10016018800b0052004c00286fb172e37ac67181090e4900c601a80710062016c01f80290026001437d8b9719c6348c1e48ed2807f00a400981b1000a37443e18cde806300146f5800b8df6002c0408200805300c40148593007d00d62c680308053028c01482ed0062073c00981b10df62e5c327858d0e06227c3de8049048a00d4543804e806b09fc17682f70cae0d2c1ad8315059e0b4c3d283fb006a478a024c6fb00262e5c0028703112e49ec451864f00a206c41cf890d01a1008647b875300d5004e05180290216039c34d82ed0bca1d7c9488709000a004c37c846f01de3ab41bd8379009204341918021015a0a7a010c029004203e2086c46f0df2169c2058c31176e05dc318851e82170014009846f0df200a408585e51bd604349408275111e31e2086c3d119c5042e014803f04b63d6c77b858b0fe503be36b92910ebe33143af82ed0b09028e37d83ad040100a60778029014503be085810d000a03ba085c02916ba4ecc44c810b021a00145b280051b5632d43ef87a0821b0014012801282172d749d988990df61c940028f391b0d04265138c36805316440028de3016e00146ea80050052361c3d785931b5900a601480051bd503e618b8bd5063903de93d822081e319fc5cc40ef807e37aa06ac561092a173a068cca71a3e03546f040b196122c9204cd07709790256386859b09da22a435c8ace810b1b7c454404582a6187a019c0772301008e04290430046011401981b1108a00441b08732810b06e408d92a9093a16ac02280331c7e40c48e480598e6606c2022d2a900220114466819b02223862022ce3f1f0e128408a85c71036149a019c29b004700449548059004602640684023a69a16ac078805909fa03bc04a92a900221bbc3978f79093a02c432e8389004614848129048804703c402c8e3f25521bbc397849d012a491c019858f091e117c79580b107120c6c02285910b12008c1a280ef00220bdc03885bb01ae19f454e808502fa03dc06b8dc716a503de07b915f08fa06247cd40f781ee3a0c2b68ee881ef087416081b081e3173402cc095072e01642d590310a0e173c377872f00220934042405981de03c404a8059091e163c22a40f19d46129406b40ef812a4aa471f94190a1a3e1a04ac09501de16ac3b040ef812a0cec0088364812b025418f40458cd6011204ad2a900220c5c2c8832f01a2025407780e90b5e40c439f811281df0044954832f01a2042c7c340e981e207bc26c40d18b221a9437785cd021e44bc2e3872f20620d6482440a78b1201c203dc0250a760a8201ec711016d00160a28591000900de2c58070802700dc05385930025006e93d80d4802700dc06b803d014e05f401f8013039e006c68789c318c6349c1b592771c6a226444b814702aa1f7c3fb883b0fd201ec64b8cc12202034463c88270666) (ReplayFast.packedGroup 6 0x1264383402d808a00e401680110b761c6455b929507ca0e9c6a6817d078a010c01f9115126a41bc41a90b706d2295c1e1403f84560fd4866906d101a00fc42d92ac805b00e41e28029008a16ec01380090059013e113814b1fe50126008804e805b0044550802d0b7604048ed8ff3219a07540348a6c807300a402285bb00722a8402880b70b761c642cd8007009101460088c3b0f1200b2024c01120aa42dc0bf818122e631c478140398022073c02285bb0e3205f41f28d4d074e02dc2cd8007007100fe0ff8052807342dc49a9116805300440248719004e014455083e5074e353455b819703321d9c0a08045007e42d4780917103f2014c88a83b7025e00a4109810701921dec57f91e714760d0c8d38fab05fe47ec01c91d280a751d409382e280a30044028404980220124028c17d009f0e74013403f8e7a00fc375816c809305040228027154206640c68049248600fc0278f01216a1cf41c591d304ea01441de86d50d9e1e8c19b91a7058e47ea028c1070781013e00883cf17110136052810680932bac9214045808a3292023d2b5000901160228591006e1b7438686eb0086119439082d726fd01161e780438022319201fc011079e343a01bc02b163500d60008c2c806305646f5402f8cc2049481193171d0900ae6d6802b1b4e00140538711256a18dc64881b11e8e4772015c02b0022343c1158011000a343c6db8c91036238fc094836b051618dc61686130fc236cc1e283c7098a3352015c0111a1e08ac36d8f471f9d009e75c8004804b1ddc65a401180220012010c14d00de061a00fc5610aca35144dc8ee280372bdc1458b3280331b6c38b88a9146a1ffc07b4017827601ca002c001002e0bdc02786dd02120014035870d003202542c8805b01022cfc05b40198e4a042400c401782120014035870d0105001e10d8148800b0084002801f01de1c94003801701420d7420383c50036386c0458c10803700040278725000a006c04f4007800a1c941b68001009e0e9c00f86f70042001c0d88025023e053445980fb025602dc7c5872f013e059c3a283a100cd009600f8005074e008401280db01ba0d740e183c5004e012401f40278002013c39286f7000e16ec00283a7013e053c02280fb025606a404c8070804b008400287250002013c07786f7000e16ec012809f029e3d8c09587dd0e5e06143f483c50286045a012c01f004200141d38109021a00fa00fc725000a1c4c00081091926204c979801f00610086392800502121c4c36f8717101e22a49c480d1004200c4002872506da04243898aab120d0086002872506da04243898d55120d001e00080070229007e64481b0800f028c04080a70e4a038400281730b22010c04f801f000e00d200fc173014e0e9c37a8697237e403c2f283c511d20b540af8676800b007c002805a803f007c02d8001006a042402387250e1e006200fc0210e22016c0008109010a1c9400f86df0e2e203c04f80d1004e013a010c0a700b602dc0b582ed00a22e5c327801f073e470c0679153114a1d0200fc56f0055006e1b68713021245fa00cc119226500566c2813702f5001604287250002044c0278031013e001406884ef0fca1e6400a80810112028a00ac031025a0444899400580021c9408984ef25e6042c36f913322da1c34035812b2239000e1b586eb23c90006000800311ce000400d8003003214ec24780b50032000c24783970002007c32a8015000a253c139827104de249401080f5085e1ddc01a8671016604ca00fc29b0033006400080030b1e043a00cc01f0006006200fc001003e05840d8401f8006000409e401b87420004001858f0a46043c91340038002000c0a080370e4a1b7c27787110002009408592b8800700dc29d8e23004a0004001802f17861be478c922510f61d3c5ed85e5074202a401a81792325000e01b87111c460094000842f0216000c14d811b0036001406081168037388c225853b08de231a001c0370e220004711842f000a0094085863701524af2000c53b00221bcc00092b51d72388c2c98037085e1c4404d8003004a192c2258491093e01ec0618ba711e215940ba81770322311c00d8467149206c200dc63705324af41b089fd027245e2001d2b50ca20004711881f1d72252404d80370a76164c2c780110a46000c90a817703260644623801b002a278c06183611fba047404e8d411625006e000809b0a76000c90a81771e92163c95a8e23129200dc2c980110292037484e88b500ae1dd418f804c800700042c786091c46207c85692b5129200dc388842f0c6e14ec2c980111d66106c14986250aa608b41be80530eea000c026831d063e0eec00f8fdd16ce1b6c95e80b10eee22a438b8cb500362cd2026c7110c6e0d84026843713fa4632026c9f91702181c5e282a480070004711853b0836154c02692b51d661bcc75c8011090e1cb42ad80032091000604d858f02c614ec2c9800100b205c490a40598a761bcc0c485630022037c000865d08e2253c239816300b2164c815827d046603649fa80bd063d06260b1859302e33e5c75c4001800205c206fc1b10de61c1c000853b0de6037c75c818d0aca0a6c0cc86510c4e1cca06fc01106c101660b1853b00021bcc00892a9002a38fc150818d03320d8432885650c4e0162000c011004a026c00092a90332)))) (q (q (ReplayFast.packedGroup 6 0x50c4e6839501da04144bf80ff0efa081413584f314fd003e00c81b08007000c154800e80371944023400f879e3d6400788bd0d8a0cf200cccab003200b414d80430d3202448c640198096006c0008c91008e000c65880690b4a010c386863708ca1ddc65a80510032316200dc0011922012c38c870d008e18dc36d80250036008403485a508ca1c7a010c04b0e32009400d8c59004232c2012c00119221c340238637004a32c403c8c80804b0004648870d008e18dc03485a5004a011c31b82ed0bca021413f85d725790146342800301ce32c2025c0011976011c025803700d6014431b8777196a03f46588465167204c438887131c3a1a1405b8c590922126c48c8fef05da02b44994051a0f60004648404b800202ac02386510c6e32ec03d802480130004004403b813a029a014c0011b6d008631e85d30a9d007e112802080273eac8e9807f23cd003604c801e800f0a2c41983cf00060dac54d828b0fea1f7405f894509ea1fa40fe832902064ba406982c30a1e1a3a001c0070006010a003c007000606c44ca8caa800f000c3438685000e32d45fb8e8d19560f3c3048719036203f415a863d238e022c355804a800f000c65581b10ba618dc1e786e90552001c03080651869001e00982a9079e001c01d816f0db6174c014837106ea0dcc1548637079e1a2c34686e90002003430a886d10ea21cc438886f1076203c41288bf07e60fd44818351043e07f402e8597019605fc0c1822f10a6168c03687b501d2369c06a80d6801b05bc013863708b215842b2859701f6273c4ef890303f201741a888bb117a08940c180c5108e1eec168935f051a00342758578800f1b6c2e9801300520dd41b982a9004e18dc1e780030d0e1a2c34686e90c121fac3f7874b0fda218443888c3101625fc48183f307ea11642cb835103fa032c8fb88230002157c07d806d24c603a4003805102b6039414681570c05014631b815d0942126c2068603058e3adc15c8ec480531ba4386888d0fd630ca009c5d3004e0f3c345868d0dd214bc3638013055230cc44287ef0b2e21c4209897e80271b1c31b83cf0dd2004c1c987ef010e21c40318074802714bc013806102de4c7c04f40038d161a34374870d0dbe0dac00185d30026011c31b802700520f3c02d80630552021c64c816f013e023c2cb8809111a14bc2b14029812a011c01386370026000c2e986870e1a1a1401486110ee6217c028863723d6499402940298c6e174c1b586e90e32015430a88750e9600a41c84051800201642218050807f3e248134029878a00fc0148fe700f9004e4b28003808a0f3c001836b0119000e1b586870d161a34304871903620aa402283cf0fea30cc00187eb0fda07f43ef87f71016409c1f9827f05020d440388013148e028467140138d0a01cc00940a1a3ee4232039c3631fce1ecc17680730da62a8a047c3f5011e0fca04fc9cf13be023e0fc808e810f1d2c3f688c310164c441fa80b907e5016e2e9836b079e1ba40018391110a07f43f587ef0fda1f7c438880b153618541f98065011d009e02d802680af1af4040404f9646021c02c8057009e19fc221870d02c9021e591836b02fa021c00580bf107e409c4b68833128a088c118859d0fba018419480cb131a1fa44028af318661a3a008cb230022021c04dc28b16cd021e0438b00801702fc41f896d106625140fe8061001500c6002809b01622c940d88b6b169a00c481387a701e102760028711013a027c2d281b1197605641e786eb0176320204fccab013b14c404e809f0cc2361a04fc531098d02762d284c6813700ac5aa4099824a014204ac00100b1024e000844c8123482c075408b80de01ca011cb5f024a2d2200dcaeb19750046008801a800b008c002408986760012042c01101f1020e04880048103024c002407d802202ba03dc005002205a2039c011147501c600889fc80df00449fa406b908a0012034d0430009019e71f800480b71c1400240598022343a02bc011165d014e0088ba280a30044682404f80222cca026c011166d012e00883e4808b0044691403f802234aa01cc0111a5100de3258004805b00441b040298022302200fc0111a3500560158b4e801300ac5a94007a486004401480450e32009c003821708ba28ec1a1813f001200dc00a8d35026a05f40c98c47028a007c2cf859d005a0d5457a402d802200b41158355171100b68a18ff3226e3a6c0a880f2803f00448b9807d00962e2200ac011004e1c6455b813f07ca0e9c22e834706860c846a6821703de28ec0b783c5002a007c2cb83c306d220d200fc00501f601c421183c313de12f200ac5bb0e32166c0a4911722e641548fe91d523d249bc0fb810303a22004091806304ca52049b58689018d002600880070e322adc6a6821703de0f940b783c5008a002400a83c306d2038c41a401583520132004c011004e001c38c83e5042e00540c9845d068628ec1aa8b8a800f01140168009002200140d483c50b761c641f28d4d020e166c0038e591176211c37985630a5e15ca004c011005a00a402285bb004e00dc00f8aa10012013c58a8a6b05f63fca00fc011000a071c10985bb0e3205f455b83eb14764a5419083470de626e40cf91fb216a45c4829926d0dae007c08181f9024217ac06686891969007e00280110e320f940e386f3003e) (ReplayFast.packedGroup 4 0x1f045bb8b1300f62dc2005c0030016011c01b8038801700040228059001e169400580470c6e06c421a85910099002e000844d008a01642d2800d0a46493a001c019008a01240be802b0362003c00185bb0026164404d800a8027000c0028024800700ac00c8b670362004c02386370005004e00c8dd5007a00040238027004215bc00c8dad009200ac00781b10c121b7c0218deb055201ac00990850e2e3e3413f874b19c6050c01983c507e228ac04491ba8027361c376836b148e08c411186df016e133c2988155028e004c1a683f102861fac3f8883b111a216c15185dd0bbe134407285990b7d004e3ba841105ee361c154919b2376338c037808305da01dc00984d51ee1010e02380270c121b7c6f5836b0dda0aa403591e522720f1411c824103561cbc7c785970eea237a01fc0011b5900ae00080470c6e073c015800f02a606c40108019007e009437682a90f421c8c3f183c5078e21c40d586850862378c2628ce2807f011c31b80030361009600c8dea803f2cf400f40218362006400780470c6e00841548a4d0089008600c8c3c803b00046b74019801e00640d88001051618f47a3896a8033003c024817d0362174c31e828b007e0074299853505520a2c31e86ed06d6174c2228547070e385470387dd00be1ee43f5886d059e)) (q (ReplayFast.packedGroup 3 0x18dc8ee80070959000600d8047036218dc0078011000200143ba91dc800b011c0d8800f0c6e477403d8ba68003001400080930a4637546c38661024a493a008c01b0362003c005800d002201ec3a6802d1c4d00463878de2801b1af414580808003006c007800d007e019c31b81b10516015c3e0828b012e000403d8034801b00a401f800f03620a2c00b801c800300046d9400980122d9c000800d002a003c00581b1003e2b7a006c001002a002c007800d1b0e00bc33089ed0076387a006c001002a11345a18661001a00c42918023249d00360008011009d00260238637001e002c00d81b10012169421a80070082) (q (ReplayFast.packedGroup 1 0x3c6ef8df3008e18dc0d8800d0a223632002c1b1000e377a000c009007a00040d880090016003c0028deb0fea164452e4005801e002c02381b10002) (ReplayFast.packedGroup 0 0x201a40018007001e001400540078006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33275 : (runProg 6 (evenMask 217) (s33275,get4 s33275 0) p33275).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6033 := (m.poolC false [5, 10] [57] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 10] [60] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 12] [57] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6101 := (m.poolC false [9, 10] [57] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6229 := (m.poolC false [10, 54] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6275 := (m.poolC false [12, 39] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 43] [57] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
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
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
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
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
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
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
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
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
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
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h27 h28 h30 h44 h56 h64 h84 h90 h91 h102 h107 h108 h110 h114 h120
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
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
  have good : Claims4 f s33275 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3608,Z7088,(R u1 Z5 1)⟩,⟨(R u7 Z719 7),(R Z4548 u102 102),(R (R Z7729 u44 44) u108 108),(R u7 Z719 7)⟩,⟨Z1649,(R Z5236 u102 102),Z1649,Z1649⟩,⟨Z2582,Z6035,Z2582,Z2582⟩⟩,⟨⟨Z178,Z3820,(R (R Z7223 u44 44) u108 108),Z178⟩,⟨Z866,(R Z4754 u84 84),Z866,Z866⟩,⟨Z1825,(R (R (R (R Z5370 u56 56) u90 90) u102 102) u120 120),Z1825,Z1825⟩,⟨(R u62 Z2790 62),Z6768,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z341 7),Z4056,Z7364,(R u7 Z341 7)⟩,⟨Z1083,(R (R Z4915 u84 84) u114 114),Z1083,Z1083⟩,⟨(R u71 Z2018 71),(R Z5603 u102 102),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R Z6874 u44 44) u108 108),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z548,(R Z4283 u90 90),Z7500,Z548⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5066 u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2334,(R (R (R Z5735 u56 56) u102 102) u120 120),Z2334,Z2334⟩,⟨Z3428,(R Z6982 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3649,Z7107,(R u65 Z26 65)⟩,⟨Z761,(R Z4627 u114 114),(R Z7756 u28 28),Z761⟩,⟨(R u65 Z1695 65),(R (R (R Z5265 u56 56) u102 102) u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2645,(R (R Z6435 u44 44) u108 108),Z2645,Z2645⟩⟩,⟨⟨Z247,Z3863,(R (R Z7261 u44 44) u108 108),Z247⟩,⟨(R (R Z915 u90 90) u114 114),(R (R (R Z4796 u56 56) u90 90) u120 120),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1863,(R Z5395 u90 90),Z1863,Z1863⟩,⟨Z2868,Z6794,Z2868,Z2868⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4112 u56 56) u120 120),(R Z7401 u28 28),(R u1 Z389 1)⟩,⟨Z1129,(R Z4947 u90 90),Z1129,Z1129⟩,⟨Z2074,(R Z5639 u114 114),Z2074,Z2074⟩,⟨(R Z3234 u64 64),Z6895,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z595 u108 108),Z4382,(R (R Z7548 u44 44) u108 108),(R Z595 u108 108)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z5112 u56 56) u84 84) u120 120),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨Z2415,(R (R Z5765 u56 56) u120 120),Z2415,Z2415⟩,⟨Z3471,Z7022,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3713,(R (R Z7148 u44 44) u108 108),(R u1 Z42 1)⟩,⟨Z795,(R Z4674 u114 114),Z7786,Z795⟩,⟨Z1728,(R Z5302 u114 114),Z1728,Z1728⟩,⟨Z2675,Z6723,Z2675,Z2675⟩⟩,⟨⟨(R Z296 u102 102),Z3885,Z7295,(R Z296 u102 102)⟩,⟨Z976,Z4860,Z976,Z976⟩,⟨(R Z1922 u102 102),(R Z5515 u114 114),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u57 Z2944 57),Z6818,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z440,(R Z4160 u84 84),Z7438,Z440⟩,⟨(R u71 Z1171 71),Z5000,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5664,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3326,Z6923,Z3326,Z3326⟩⟩,⟨⟨Z635,Z4440,(R Z7592 u28 28),Z635⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5149 u84 84),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z5827 u114 114),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3517,Z7047,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3776,Z7182,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u1 Z817 1),(R (R Z4724 u56 56) u120 120),(R (R Z7833 u44 44) u108 108),(R u1 Z817 1)⟩,⟨(R Z1787 u43 43),(R Z5344 u90 90),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2740,Z6743,Z2740,Z2740⟩⟩,⟨⟨(R u71 Z325 71),Z4010,Z7327,(R u71 Z325 71)⟩,⟨Z1047,(R Z4892 u114 114),Z1047,Z1047⟩,⟨Z1977,(R Z5573 u114 114),Z1977,Z1977⟩,⟨Z3018,(R Z6846 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z479,Z4224,Z7468,Z479⟩,⟨(R (R Z1230 u84 84) u120 120),Z5040,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R u107 Z2237 107) u108 108),(R (R Z5705 u56 56) u120 120),(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3378,Z6941,Z3378,Z3378⟩⟩,⟨⟨Z679,(R Z4521 u102 102),(R (R (R Z7648 u28 28) u44 44) u108 108),Z679⟩,⟨Z1595,(R (R Z5181 u84 84) u114 114),Z1595,Z1595⟩,⟨(R u57 Z2524 57),(R Z5856 u114 114),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3566,Z7068,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3615,Z7092,(R u1 Z13 1)⟩,⟨(R u71 Z733 71),(R Z4567 u114 114),(R (R (R Z7737 u28 28) u44 44) u108 108),(R u71 Z733 71)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5244 u56 56) u120 120),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2613,Z6103,Z2613,Z2613⟩⟩,⟨⟨(R Z190 u84 84),Z3830,Z7232,(R Z190 u84 84)⟩,⟨Z877,(R Z4764 u84 84),Z877,Z877⟩,⟨Z1834,(R Z5375 u90 90),Z1834,Z1834⟩,⟨Z2839,(R (R Z6775 u44 44) u108 108),Z2839,Z2839⟩⟩,⟨⟨(R u71 Z361 71),Z4068,Z7377,(R u71 Z361 71)⟩,⟨Z1092,(R Z4920 u84 84),Z1092,Z1092⟩,⟨(R u71 Z2023 71),(R Z5607 u102 102),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3119 u122 122) u128 128),(R (R Z6879 u44 44) u108 108),(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨Z573,(R (R Z4292 u90 90) u114 114),Z7510,Z573⟩,⟨(R u27 Z1355 27),(R (R Z5075 u84 84) u90 90),(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨(R u126 (R u110 Z2377 110) 126),(R (R Z5741 u102 102) u114 114),(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,⟨Z3443,Z6990,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3665,(R (R Z7114 u44 44) u108 108),(R u65 Z30 65)⟩,⟨Z772,(R (R Z4639 u56 56) u120 120),(R Z7761 u28 28),Z772⟩,⟨(R u65 Z1703 65),Z5272,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2651,(R Z6545 u28 28),Z2651,Z2651⟩⟩,⟨⟨Z266,Z3873,(R (R Z7274 u44 44) u108 108),Z266⟩,⟨(R u27 Z926 27),(R (R Z4823 u56 56) u120 120),(R u27 Z926 27),(R u27 Z926 27)⟩,⟨(R Z1868 u108 108),(R (R Z5404 u90 90) u114 114),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2874 u120 120),Z6800,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u1 Z402 1),Z4119,Z7405,(R u1 Z402 1)⟩,⟨(R u7 Z1139 7),Z4974,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2080 u102 102) u120 120),(R (R Z5644 u56 56) u120 120),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨Z3257,Z6901,Z3257,Z3257⟩⟩,⟨⟨Z599,Z4392,Z7559,Z599⟩,⟨Z1461,(R (R Z5121 u84 84) u114 114),Z1461,Z1461⟩,⟨(R u107 Z2432 107),(R Z5774 u114 114),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3491,Z7026,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3737,Z7158,(R u65 Z63 65)⟩,⟨Z800,(R (R (R Z4682 u56 56) u114 114) u120 120),(R (R Z7799 u44 44) u108 108),Z800⟩,⟨Z1740,Z5309,Z1740,Z1740⟩,⟨Z2686,Z6730,Z2686,Z2686⟩⟩,⟨⟨(R u7 Z305 7),(R Z3931 u102 102),Z7300,(R u7 Z305 7)⟩,⟨Z983,(R (R Z4865 u56 56) u120 120),Z983,Z983⟩,⟨Z1928,(R Z5534 u102 102),Z1928,Z1928⟩,⟨(R u57 Z2948 57),Z6824,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z452,(R (R Z4168 u84 84) u114 114),(R Z7446 u28 28),Z452⟩,⟨Z1177,(R (R (R Z5009 u56 56) u102 102) u120 120),Z1177,Z1177⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z5681 u114 114),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3337,Z6927,Z3337,Z3337⟩⟩,⟨⟨Z647,(R (R Z4459 u56 56) u120 120),Z7605,Z647⟩,⟨Z1557,(R (R (R Z5154 u56 56) u84 84) u120 120),Z1557,Z1557⟩,⟨(R u110 Z2484 110),Z5834,(R u110 Z2484 110),(R u110 Z2484 110)⟩,⟨Z3524,Z7052,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3783,Z7195,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u1 Z827 1),(R Z4733 u84 84),Z7841,(R u1 Z827 1)⟩,⟨Z1792,(R (R Z5352 u90 90) u102 102),Z1792,Z1792⟩,⟨Z2758,Z6748,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z329 71),Z4022,Z7334,(R u71 Z329 71)⟩,⟨Z1054,Z4897,Z1054,Z1054⟩,⟨(R u7 Z1987 7),(R (R Z5578 u56 56) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3029 57),Z6857,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z490 u90 90),(R (R Z4244 u56 56) u120 120),(R (R Z7475 u44 44) u108 108),(R Z490 u90 90)⟩,⟨Z1235,(R Z5045 u114 114),Z1235,Z1235⟩,⟨(R u107 Z2241 107),(R (R Z5711 u102 102) u114 114),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3385,(R (R Z6955 u44 44) u108 108),Z3385,Z3385⟩⟩,⟨⟨(R u110 Z687 110),(R Z4526 u102 102),Z7679,(R u110 Z687 110)⟩,⟨Z1603,(R Z5188 u84 84),Z1603,Z1603⟩,⟨(R u121 Z2548 121),(R (R (R Z5860 u56 56) u114 114) u120 120),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3572,(R Z7072 u28 28),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3620,Z7098,(R u1 Z17 1)⟩,⟨(R u71 Z742 71),Z4576,(R (R (R Z7744 u28 28) u44 44) u108 108),(R u71 Z742 71)⟩,⟨(R u1 Z1668 1),Z5254,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2632,Z6271,Z2632,Z2632⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3839,Z7242,(R u7 (R u1 Z195 1) 7)⟩,⟨Z882,(R Z4778 u114 114),Z882,Z882⟩,⟨Z1847,(R (R (R Z5379 u56 56) u90 90) u120 120),Z1847,Z1847⟩,⟨(R Z2849 u56 56),Z6780,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u71 Z365 71),Z4082,Z7386,(R u71 Z365 71)⟩,⟨Z1105,Z4933,Z1105,Z1105⟩,⟨Z2035,(R Z5626 u114 114),Z2035,Z2035⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6885,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z578,(R (R (R Z4303 u56 56) u90 90) u120 120),Z7521,Z578⟩,⟨(R (R u27 Z1363 27) u28 28),(R (R (R Z5082 u84 84) u90 90) u114 114),(R (R u27 Z1363 27) u28 28),(R (R u27 Z1363 27) u28 28)⟩,⟨(R u126 (R u110 Z2390 110) 126),(R (R (R Z5747 u56 56) u102 102) u120 120),(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,⟨Z3449,(R Z6996 u28 28),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3675,(R Z7128 u28 28),(R u65 Z34 65)⟩,⟨Z778,Z4648,Z7770,Z778⟩,⟨Z1713,Z5288,Z1713,Z1713⟩,⟨Z2661,Z6577,Z2661,Z2661⟩⟩,⟨⟨Z270,Z3877,Z7281,Z270⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z4835 u56 56) u120 120),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1876,(R (R (R Z5409 u56 56) u90 90) u120 120),Z1876,Z1876⟩,⟨(R u57 Z2935 57),Z6806,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4138 u84 84),(R Z7413 u28 28),(R u65 Z421 65)⟩,⟨(R u7 Z1146 7),Z4981,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2089 57),(R (R Z5651 u56 56) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3261 u125 125) u128 128),Z6911,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z609,Z4402,Z7572,Z609⟩,⟨(R Z1471 u30 30),(R (R (R Z5135 u56 56) u84 84) u120 120),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2437,(R (R Z5780 u56 56) u120 120),Z2437,Z2437⟩,⟨Z3501,Z7038,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3756,Z7162,(R u65 Z67 65)⟩,⟨Z804,(R Z4688 u114 114),Z7810,Z804⟩,⟨(R (R Z1761 u102 102) u114 114),(R Z5330 u90 90),(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),Z6734,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u7 Z315 7),(R Z3980 u84 84),Z7307,(R u7 Z315 7)⟩,⟨(R Z994 u28 28),Z4881,(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1936,Z5543,Z1936,Z1936⟩,⟨(R u121 Z2961 121),(R (R Z6835 u44 44) u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z458,(R (R (R Z4179 u56 56) u84 84) u120 120),(R Z7450 u28 28),Z458⟩,⟨Z1199,Z5017,Z1199,Z1199⟩,⟨(R u110 Z2180 110),Z5691,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨Z3352,Z6932,Z3352,Z3352⟩⟩,⟨⟨Z653,Z4467,(R (R Z7619 u44 44) u108 108),Z653⟩,⟨(R u27 Z1566 27),(R (R (R Z5169 u56 56) u84 84) u120 120),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2507,(R Z5838 u114 114),Z2507,Z2507⟩,⟨Z3531,(R Z7058 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z158,Z3789,Z7203,Z158⟩,⟨(R u65 Z845 65),(R Z4745 u114 114),(R (R Z7849 u44 44) u108 108),(R u65 Z845 65)⟩,⟨(R u107 Z1805 107),(R Z5359 u90 90),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R Z2767 u118 118) u125 125),Z6758,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z333 71),Z4030,Z7347,(R u71 Z333 71)⟩,⟨Z1070,(R (R Z4902 u56 56) u120 120),Z1070,Z1070⟩,⟨(R u7 Z1995 7),Z5586,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3046 121),Z6863,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u27 Z499 27),(R Z4260 u90 90),(R (R Z7479 u44 44) u108 108),(R u27 Z499 27)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R Z5051 u56 56) u120 120),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R Z2316 u46 46),(R Z5725 u102 102),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3412,(R (R Z6967 u44 44) u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u110 Z696 110),(R (R Z4532 u102 102) u114 114),(R (R Z7708 u44 44) u108 108),(R u110 Z696 110)⟩,⟨Z1614,(R (R Z5197 u90 90) u102 102),Z1614,Z1614⟩,⟨Z2561,(R (R Z5866 u56 56) u120 120),Z2561,Z2561⟩,⟨Z3578,Z7076,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3641,Z7102,(R u65 Z21 65)⟩,⟨(R u71 Z749 71),Z4586,(R (R (R Z7750 u28 28) u44 44) u108 108),(R u71 Z749 71)⟩,⟨Z1680,(R Z5261 u102 102),Z1680,Z1680⟩,⟨Z2640,Z6377,Z2640,Z2640⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3859,(R Z7251 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4787 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1854,(R (R Z5391 u90 90) u114 114),Z1854,Z1854⟩,⟨Z2863,Z6787,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z369 71),Z4092,Z7391,(R u71 Z369 71)⟩,⟨(R Z1125 u118 118),(R (R Z4941 u90 90) u102 102),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2048,Z5634,Z2048,Z2048⟩,⟨Z3211,(R Z6891 u28 28),Z3211,Z3211⟩⟩,⟨⟨Z586,(R Z4310 u90 90),Z7533,Z586⟩,⟨(R u27 Z1367 27),(R (R Z5087 u84 84) u90 90),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2403,(R (R (R Z5751 u56 56) u102 102) u120 120),Z2403,Z2403⟩,⟨Z3456,(R (R Z7012 u44 44) u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3707,Z7139,(R u1 Z38 1)⟩,⟨Z785,(R (R Z4663 u56 56) u120 120),Z7782,Z785⟩,⟨Z1723,(R (R Z5295 u56 56) u120 120),Z1723,Z1723⟩,⟨Z2668,Z6715,Z2668,Z2668⟩⟩,⟨⟨Z287,Z3881,Z7286,Z287⟩,⟨(R Z969 u91 91),(R (R Z4853 u102 102) u114 114),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1909,(R (R (R Z5415 u56 56) u90 90) u120 120),Z1909,Z1909⟩,⟨(R u57 Z2940 57),Z6812,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4148 u84 84) u102 102),(R (R Z7419 u44 44) u108 108),(R u65 Z428 65)⟩,⟨(R u71 Z1163 71),Z4989,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2102 57),(R (R Z5657 u102 102) u114 114),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3321,Z6919,Z3321,Z3321⟩⟩,⟨⟨Z623,Z4420,Z7582,Z623⟩,⟨Z1487,(R (R Z5144 u84 84) u102 102),Z1487,Z1487⟩,⟨Z2451,(R Z5817 u114 114),Z2451,Z2451⟩,⟨Z3509,Z7042,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3760,Z7166,(R u65 Z71 65)⟩,⟨Z808,(R (R Z4712 u56 56) u120 120),(R (R Z7823 u44 44) u108 108),Z808⟩,⟨Z1765,(R (R (R Z5337 u56 56) u90 90) u120 120),Z1765,Z1765⟩,⟨Z2725,(R Z6738 u28 28),Z2725,Z2725⟩⟩,⟨⟨(R u71 Z320 71),Z3996,(R (R Z7316 u44 44) u108 108),(R u71 Z320 71)⟩,⟨Z1038,Z4887,Z1038,Z1038⟩,⟨(R Z1945 u46 46),Z5562,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6841 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z462,(R Z4191 u90 90),(R (R Z7457 u44 44) u108 108),Z462⟩,⟨(R Z1207 u56 56),Z5034,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u107 Z2232 107),(R Z5696 u114 114),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3372,Z6937,Z3372,Z3372⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4502 u56 56) u120 120),Z7634,(R (R Z675 u30 30) u46 46)⟩,⟨Z1583,(R Z5176 u84 84),Z1583,Z1583⟩,⟨(R u57 Z2516 57),(R (R Z5847 u56 56) u120 120),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3547,Z7062,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z163,Z3803,Z7216,Z163⟩,⟨(R u65 Z853 65),Z4749,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1819,(R (R Z5365 u90 90) u102 102),Z1819,Z1819⟩,⟨(R u62 Z2777 62),Z6764,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z337 7),Z4047,(R Z7353 u28 28),(R u7 Z337 7)⟩,⟨Z1077,(R (R Z4910 u84 84) u102 102),Z1077,Z1077⟩,⟨(R u71 Z2010 71),(R Z5598 u102 102),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6869,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u107 Z532 107),(R Z4274 u90 90),Z7490,(R u107 Z532 107)⟩,⟨(R u121 Z1279 121),(R Z5060 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2321,(R (R (R Z5729 u56 56) u102 102) u120 120),Z2321,Z2321⟩,⟨Z3422,(R (R Z6978 u44 44) u108 108),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4542 u56 56) u102 102) u120 120),(R (R Z7719 u44 44) u108 108),(R u7 Z710 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5206 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2573,(R (R Z5872 u56 56) u120 120),Z2573,Z2573⟩,⟨Z3593,Z7083,Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3610,Z7089,(R u1 Z6 1)⟩,⟨(R u7 Z720 7),Z4559,Z7732,(R u7 Z720 7)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5237,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2584,Z6037,Z2584,Z2584⟩⟩,⟨⟨Z185,Z3823,Z7226,Z185⟩,⟨Z869,(R Z4755 u84 84),Z869,Z869⟩,⟨Z1828,(R (R Z5371 u90 90) u102 102),Z1828,Z1828⟩,⟨(R u62 Z2792 62),Z6771,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4058 u90 90),Z7371,(R u7 Z342 7)⟩,⟨Z1086,(R Z4917 u84 84),Z1086,Z1086⟩,⟨(R u71 Z2019 71),(R Z5604 u102 102),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z6875,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z551,(R Z4284 u90 90),Z7501,Z551⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5070 u56 56) u84 84) u120 120),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2336,(R Z5736 u102 102),Z2336,Z2336⟩,⟨Z3430,Z6986,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3651,Z7109,(R u65 Z27 65)⟩,⟨Z768,Z4635,(R Z7757 u28 28),Z768⟩,⟨(R u65 Z1698 65),(R Z5267 u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2646,Z6469,Z2646,Z2646⟩⟩,⟨⟨Z262,Z3864,Z7266,Z262⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z4798 u90 90),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R Z1865 u108 108),(R (R Z5397 u90 90) u114 114),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2869,Z6795,Z2869,Z2869⟩⟩,⟨⟨(R u1 Z392 1),Z4114,Z7402,(R u1 Z392 1)⟩,⟨(R u7 Z1132 7),(R (R (R Z4949 u56 56) u90 90) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2077 u102 102) u120 120),(R (R (R Z5640 u56 56) u114 114) u120 120),(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,⟨(R Z3235 u64 64),Z6896,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z596 u108 108),Z4383,Z7552,(R Z596 u108 108)⟩,⟨(R (R Z1445 u84 84) u91 91),(R (R Z5116 u84 84) u102 102),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨(R Z2423 u43 43),(R Z5768 u114 114),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3472,(R (R Z7023 u44 44) u108 108),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3715,Z7152,(R u1 Z43 1)⟩,⟨Z796,(R Z4677 u114 114),(R (R Z7787 u44 44) u108 108),Z796⟩,⟨Z1729,(R (R Z5304 u56 56) u120 120),Z1729,Z1729⟩,⟨Z2680,Z6725,Z2680,Z2680⟩⟩,⟨⟨(R Z298 u102 102),Z3886,(R Z7297 u28 28),(R Z298 u102 102)⟩,⟨Z977,(R Z4862 u114 114),Z977,Z977⟩,⟨Z1923,(R (R Z5518 u56 56) u120 120),Z1923,Z1923⟩,⟨(R u57 Z2945 57),Z6820,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z441,(R Z4162 u84 84),Z7439,Z441⟩,⟨(R u71 Z1172 71),(R (R Z5006 u102 102) u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5666 u114 114),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3327,Z6924,Z3327,Z3327⟩⟩,⟨⟨Z641,(R Z4445 u114 114),(R (R (R Z7593 u28 28) u44 44) u108 108),Z641⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5150 u84 84),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z5829 u56 56) u120 120),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3519,Z7048,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3778,(R (R Z7184 u44 44) u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u1 Z821 1),(R (R Z4727 u56 56) u120 120),(R (R Z7837 u44 44) u108 108),(R u1 Z821 1)⟩,⟨Z1788,(R (R Z5346 u90 90) u114 114),Z1788,Z1788⟩,⟨Z2741,(R (R Z6744 u44 44) u108 108),Z2741,Z2741⟩⟩,⟨⟨(R u71 Z326 71),Z4012,(R (R Z7328 u44 44) u108 108),(R u71 Z326 71)⟩,⟨Z1049,(R Z4893 u114 114),Z1049,Z1049⟩,⟨(R u7 Z1981 7),(R (R (R Z5574 u56 56) u114 114) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3019 57),Z6850,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z481,(R Z4231 u114 114),Z7469,Z481⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5042 u114 114),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R u107 Z2238 107) u108 108),(R (R Z5706 u56 56) u120 120),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3380,(R (R Z6942 u44 44) u108 108),Z3380,Z3380⟩⟩,⟨⟨Z680,(R Z4522 u102 102),(R Z7650 u28 28),Z680⟩,⟨(R Z1600 u91 91),(R (R Z5182 u84 84) u114 114),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u57 Z2525 57),(R (R (R Z5857 u56 56) u114 114) u120 120),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3568,Z7069,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3616,Z7094,(R u1 Z14 1)⟩,⟨(R u71 Z736 71),Z4570,(R Z7741 u28 28),(R u71 Z736 71)⟩,⟨Z1659,(R Z5247 u102 102),Z1659,Z1659⟩,⟨Z2620,(R Z6131 u28 28),Z2620,Z2620⟩⟩,⟨⟨(R Z191 u84 84),Z3833,Z7233,(R Z191 u84 84)⟩,⟨Z879,(R (R (R Z4765 u56 56) u84 84) u120 120),Z879,Z879⟩,⟨Z1837,(R (R Z5376 u90 90) u114 114),Z1837,Z1837⟩,⟨Z2842,Z6776,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z362 71),Z4071,Z7380,(R u71 Z362 71)⟩,⟨(R Z1097 u30 30),(R Z4921 u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2030,(R Z5611 u114 114),Z2030,Z2030⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R Z6880 u44 44) u108 108),(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩,⟨⟨Z574,(R Z4294 u90 90),(R Z7512 u28 28),Z574⟩,⟨(R u27 Z1358 27),(R (R Z5078 u84 84) u90 90),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R u126 (R u110 Z2380 110) 126),(R (R Z5742 u102 102) u114 114),(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,⟨Z3445,(R Z6992 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3670,Z7117,(R u65 Z31 65)⟩,⟨Z774,Z4642,(R (R (R Z7764 u28 28) u44 44) u108 108),Z774⟩,⟨(R u65 Z1704 65),Z5273,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2656,(R Z6547 u28 28),Z2656,Z2656⟩⟩,⟨⟨Z267,Z3874,Z7278,Z267⟩,⟨(R u27 Z928 27),Z4828,(R u27 Z928 27),(R u27 Z928 27)⟩,⟨(R Z1870 u108 108),(R (R (R (R Z5405 u56 56) u90 90) u114 114) u120 120),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2875 u120 120),(R (R Z6802 u44 44) u108 108),(R Z2875 u120 120),(R Z2875 u120 120)⟩⟩,⟨⟨(R u1 Z405 1),Z4120,Z7406,(R u1 Z405 1)⟩,⟨(R u7 Z1141 7),(R (R Z4976 u56 56) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2081 u120 120),(R (R Z5647 u56 56) u120 120),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R (R Z3258 u125 125) u128 128),Z6904,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z602,Z4396,Z7566,Z602⟩,⟨Z1464,(R (R (R Z5124 u56 56) u84 84) u120 120),Z1464,Z1464⟩,⟨(R u107 Z2433 107),(R Z5775 u114 114),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3495,(R (R Z7027 u44 44) u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3738,(R (R Z7159 u44 44) u108 108),(R u65 Z64 65)⟩,⟨Z801,(R (R (R Z4683 u56 56) u114 114) u120 120),Z7801,Z801⟩,⟨Z1753,(R (R Z5310 u56 56) u120 120),Z1753,Z1753⟩,⟨Z2700,Z6731,Z2700,Z2700⟩⟩,⟨⟨(R u7 Z306 7),Z3974,Z7301,(R u7 Z306 7)⟩,⟨Z986,Z4867,Z986,Z986⟩,⟨Z1930,(R Z5537 u102 102),Z1930,Z1930⟩,⟨(R u121 Z2955 121),(R Z6829 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z453,(R Z4170 u84 84),(R Z7447 u28 28),Z453⟩,⟨Z1182,(R Z5010 u102 102),Z1182,Z1182⟩,⟨(R (R Z2159 u44 44) u46 46),Z5683,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3339,(R (R Z6928 u44 44) u108 108),Z3339,Z3339⟩⟩,⟨⟨Z649,(R (R Z4460 u56 56) u120 120),(R (R Z7608 u44 44) u108 108),Z649⟩,⟨(R u27 Z1558 27),(R Z5165 u84 84),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2489,(R (R Z5835 u56 56) u120 120),Z2489,Z2489⟩,⟨Z3525,Z7054,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3784,Z7196,(R u71 (R u65 Z126 65) 71)⟩,⟨Z833,(R Z4735 u90 90),(R (R Z7844 u44 44) u108 108),Z833⟩,⟨(R u107 Z1793 107),(R Z5353 u90 90),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2761,Z6752,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z330 71),Z4023,Z7337,(R u71 Z330 71)⟩,⟨Z1056,(R (R Z4898 u56 56) u120 120),Z1056,Z1056⟩,⟨(R u7 Z1990 7),(R (R Z5581 u56 56) u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 (R u27 Z3031 27) 57),Z6858,(R u57 (R u27 Z3031 27) 57),(R u57 (R u27 Z3031 27) 57)⟩⟩,⟨⟨(R Z491 u90 90),Z4248,Z7476,(R Z491 u90 90)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z5046 u114 114),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2295,(R Z5712 u102 102),Z2295,Z2295⟩,⟨Z3386,Z6957,Z3386,Z3386⟩⟩,⟨⟨Z689,(R Z4527 u102 102),(R Z7691 u28 28),Z689⟩,⟨(R Z1604 u91 91),(R (R (R Z5190 u56 56) u84 84) u120 120),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u121 Z2550 121),(R (R (R Z5861 u56 56) u114 114) u120 120),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3574,Z7073,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3627,Z7099,(R u1 Z18 1)⟩,⟨(R u71 Z745 71),(R (R Z4579 u56 56) u120 120),(R Z7746 u28 28),(R u71 Z745 71)⟩,⟨(R u1 Z1672 1),Z5257,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2635,Z6273,Z2635,Z2635⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3841,Z7243,(R u7 (R u1 Z205 1) 7)⟩,⟨Z884,Z4779,Z884,Z884⟩,⟨Z1848,(R Z5380 u90 90),Z1848,Z1848⟩,⟨(R Z2850 u56 56),Z6782,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z366 71),Z4083,Z7387,(R u71 Z366 71)⟩,⟨Z1108,(R (R Z4934 u56 56) u120 120),Z1108,Z1108⟩,⟨Z2041,Z5628,Z2041,Z2041⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6887,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z580,(R (R (R Z4304 u56 56) u90 90) u120 120),(R Z7525 u28 28),Z580⟩,⟨(R (R u27 Z1364 27) u28 28),(R (R Z5084 u84 84) u90 90),(R (R u27 Z1364 27) u28 28),(R (R u27 Z1364 27) u28 28)⟩,⟨(R u126 (R u110 Z2393 110) 126),(R Z5748 u102 102),(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,⟨Z3451,(R Z6999 u28 28),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z35,Z3677,(R Z7131 u28 28),Z35⟩,⟨Z779,(R Z4651 u114 114),Z7776,Z779⟩,⟨Z1714,(R (R Z5289 u56 56) u120 120),Z1714,Z1714⟩,⟨Z2663,Z6579,Z2663,Z2663⟩⟩,⟨⟨Z271,Z3878,Z7282,Z271⟩,⟨(R Z966 u84 84),Z4836,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1879,(R Z5411 u90 90),Z1879,Z1879⟩,⟨(R u57 Z2936 57),Z6807,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4142 u84 84),Z7416,(R u65 Z422 65)⟩,⟨(R u7 Z1148 7),(R Z4985 u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2091 57),Z5652,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3317,Z6912,Z3317,Z3317⟩⟩,⟨⟨Z611,(R (R Z4411 u56 56) u120 120),Z7573,Z611⟩,⟨(R Z1472 u30 30),(R (R Z5138 u84 84) u102 102),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u107 Z2439 107),(R (R Z5783 u56 56) u120 120),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3503,Z7039,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3757,(R (R Z7163 u44 44) u108 108),(R u65 Z68 65)⟩,⟨Z805,(R (R Z4699 u56 56) u120 120),(R (R Z7812 u44 44) u108 108),Z805⟩,⟨(R Z1762 u114 114),(R Z5332 u90 90),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R (R Z2716 u84 84) u114 114),Z6735,(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩⟩,⟨⟨(R u7 Z317 7),Z3984,Z7308,(R u7 Z317 7)⟩,⟨(R Z996 u28 28),(R Z4883 u114 114),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1937,(R Z5545 u114 114),Z1937,Z1937⟩,⟨(R u121 Z2962 121),Z6837,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z459,(R (R (R Z4180 u56 56) u84 84) u120 120),(R Z7451 u28 28),Z459⟩,⟨Z1203,(R (R Z5018 u56 56) u120 120),Z1203,Z1203⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z5693 u114 114),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3353,Z6933,Z3353,Z3353⟩⟩,⟨⟨Z654,Z4468,(R (R Z7623 u44 44) u108 108),Z654⟩,⟨Z1577,(R Z5170 u84 84),Z1577,Z1577⟩,⟨(R u57 Z2509 57),(R Z5839 u114 114),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3533,Z7059,Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z160,Z3791,Z7204,Z160⟩,⟨(R u65 Z847 65),Z4746,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u107 Z1808 107),(R (R (R Z5360 u56 56) u90 90) u120 120),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R Z2769 u118 118) u125 125),Z6759,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z334,(R (R Z4038 u56 56) u120 120),Z7348,Z334⟩,⟨Z1072,(R Z4904 u84 84),Z1072,Z1072⟩,⟨(R u7 Z1996 7),Z5588,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6864,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4263 u90 90),Z7480,(R Z515 u43 43)⟩,⟨(R u57 (R u27 Z1250 27) 57),Z5052,(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨(R Z2318 u46 46),(R (R Z5726 u102 102) u114 114),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3413,Z6973,Z3413,Z3413⟩⟩,⟨⟨(R Z699 u94 94),(R Z4537 u102 102),Z7713,(R Z699 u94 94)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5200 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2567,(R (R Z5867 u56 56) u120 120),Z2567,Z2567⟩,⟨Z3579,Z7077,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3644,(R (R Z7103 u44 44) u108 108),(R u65 Z22 65)⟩,⟨(R u71 Z751 71),Z4587,(R Z7752 u28 28),(R u71 Z751 71)⟩,⟨(R u65 Z1689 65),(R (R Z5262 u102 102) u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2642,Z6379,Z2642,Z2642⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3860,(R Z7252 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z4789 u90 90),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1856,(R Z5392 u90 90),Z1856,Z1856⟩,⟨Z2864,Z6788,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z370 71),Z4104,Z7398,(R u71 Z370 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z4942 u90 90),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R Z2053 u56 56),(R (R Z5635 u56 56) u120 120),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3231,Z6892,Z3231,Z3231⟩⟩,⟨⟨Z589,(R Z4311 u90 90),Z7540,Z589⟩,⟨Z1439,(R Z5102 u84 84),Z1439,Z1439⟩,⟨Z2404,(R Z5752 u102 102),Z2404,Z2404⟩,⟨Z3458,Z7013,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3708,(R (R Z7141 u44 44) u108 108),(R u1 Z39 1)⟩,⟨Z790,Z4668,(R (R Z7783 u44 44) u108 108),Z790⟩,⟨Z1724,(R Z5299 u114 114),Z1724,Z1724⟩,⟨Z2669,Z6716,Z2669,Z2669⟩⟩,⟨⟨Z290,Z3882,(R (R Z7288 u44 44) u108 108),Z290⟩,⟨Z971,(R Z4854 u102 102),Z971,Z971⟩,⟨(R Z1919 u102 102),(R (R (R Z5416 u56 56) u90 90) u120 120),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u57 Z2941 57),(R (R Z6814 u44 44) u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4150 u84 84),Z7427,(R u65 Z430 65)⟩,⟨(R u71 Z1165 71),Z4990,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5659 u102 102),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3322,Z6920,Z3322,Z3322⟩⟩,⟨⟨Z625,(R Z4428 u102 102),(R (R Z7584 u44 44) u108 108),Z625⟩,⟨Z1490,(R (R (R (R Z5145 u56 56) u84 84) u102 102) u120 120),Z1490,Z1490⟩,⟨Z2454,(R Z5824 u114 114),Z2454,Z2454⟩,⟨Z3510,(R Z7043 u28 28),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z87,Z3762,(R (R Z7168 u44 44) u108 108),Z87⟩,⟨Z809,(R (R Z4721 u56 56) u120 120),Z7825,Z809⟩,⟨Z1768,(R Z5338 u90 90),Z1768,Z1768⟩,⟨Z2726,Z6739,Z2726,Z2726⟩⟩,⟨⟨(R u71 Z321 71),Z4002,Z7320,(R u71 Z321 71)⟩,⟨Z1041,(R Z4889 u114 114),Z1041,Z1041⟩,⟨(R Z1948 u46 46),Z5564,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6842 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z464,(R Z4212 u102 102),Z7461,Z464⟩,⟨Z1210,(R Z5036 u114 114),Z1210,Z1210⟩,⟨(R u107 Z2233 107),(R (R Z5699 u56 56) u120 120),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3373,Z6938,Z3373,Z3373⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4514 u102 102),Z7637,(R (R Z676 u30 30) u46 46)⟩,⟨Z1588,(R (R Z5178 u84 84) u114 114),Z1588,Z1588⟩,⟨(R u57 Z2518 57),Z5848,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3550,Z7063,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z164,Z3805,Z7220,Z164⟩,⟨(R u65 Z854 65),Z4750,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1821,(R (R (R Z5367 u90 90) u102 102) u114 114),Z1821,Z1821⟩,⟨(R u62 Z2780 62),Z6765,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z338 7),Z4048,(R Z7356 u28 28),(R u7 Z338 7)⟩,⟨Z1079,(R Z4911 u84 84),Z1079,Z1079⟩,⟨(R u71 Z2012 71),(R Z5600 u102 102),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3071,(R (R Z6870 u44 44) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R Z540 u91 91),(R Z4275 u90 90),(R Z7491 u28 28),(R Z540 u91 91)⟩,⟨(R u121 Z1280 121),(R (R Z5062 u84 84) u102 102),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u110 Z2323 110),(R Z5730 u102 102),(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨Z3424,Z6979,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4543 u56 56) u102 102) u120 120),(R (R Z7723 u44 44) u108 108),(R u7 Z713 7)⟩,⟨Z1637,(R Z5207 u90 90),Z1637,Z1637⟩,⟨Z2576,Z6005,Z2576,Z2576⟩,⟨Z3594,Z7084,Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3613,Z7090,(R u1 Z7 1)⟩,⟨(R u7 Z722 7),Z4560,(R Z7735 u28 28),(R u7 Z722 7)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5239,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2585,Z6039,Z2585,Z2585⟩⟩,⟨⟨(R Z188 u84 84),Z3824,Z7227,(R Z188 u84 84)⟩,⟨Z873,(R Z4761 u84 84),Z873,Z873⟩,⟨Z1830,(R (R Z5372 u90 90) u102 102),Z1830,Z1830⟩,⟨Z2825,Z6773,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z343 7),(R Z4059 u90 90),Z7374,(R u7 Z343 7)⟩,⟨Z1088,(R (R (R Z4918 u56 56) u84 84) u120 120),Z1088,Z1088⟩,⟨(R u71 Z2021 71),(R (R (R Z5605 u56 56) u102 102) u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3106,Z6876,Z3106,Z3106⟩⟩,⟨⟨Z557,(R (R Z4289 u90 90) u114 114),Z7503,Z557⟩,⟨(R Z1312 u28 28),(R Z5071 u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2339,(R (R Z5739 u102 102) u114 114),Z2339,Z2339⟩,⟨Z3433,Z6987,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3658,Z7112,(R u65 Z28 65)⟩,⟨Z770,Z4636,(R Z7758 u28 28),Z770⟩,⟨(R u65 Z1700 65),Z5269,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2647,Z6471,Z2647,Z2647⟩⟩,⟨⟨Z263,Z3866,Z7271,Z263⟩,⟨Z917,(R Z4820 u114 114),Z917,Z917⟩,⟨(R Z1866 u108 108),(R (R (R Z5400 u56 56) u90 90) u120 120),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2872 u120 120),(R Z6796 u28 28),(R Z2872 u120 120),(R Z2872 u120 120)⟩⟩,⟨⟨(R u1 Z396 1),Z4116,Z7403,(R u1 Z396 1)⟩,⟨(R u7 Z1135 7),(R Z4951 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2078 u102 102),(R Z5641 u114 114),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z3254,(R (R Z6897 u44 44) u108 108),Z3254,Z3254⟩⟩,⟨⟨(R Z597 u108 108),Z4384,(R (R Z7553 u44 44) u108 108),(R Z597 u108 108)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5117 u84 84),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R Z2427 u43 43),Z5770,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3473,Z7024,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3733,Z7153,(R u1 Z44 1)⟩,⟨Z797,(R Z4679 u114 114),(R (R Z7791 u44 44) u108 108),Z797⟩,⟨Z1732,(R (R Z5307 u56 56) u120 120),Z1732,Z1732⟩,⟨Z2681,Z6726,Z2681,Z2681⟩⟩,⟨⟨(R u7 Z302 7),Z3895,Z7298,(R u7 Z302 7)⟩,⟨Z980,Z4863,Z980,Z980⟩,⟨Z1925,Z5519,Z1925,Z1925⟩,⟨(R u57 Z2946 57),Z6821,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z446,(R (R Z4166 u84 84) u114 114),(R Z7444 u28 28),Z446⟩,⟨(R u71 Z1174 71),(R Z5007 u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2136,Z5668,Z2136,Z2136⟩,⟨Z3328,Z6925,Z3328,Z3328⟩⟩,⟨⟨Z644,Z4456,(R Z7595 u28 28),Z644⟩,⟨Z1553,(R (R Z5151 u84 84) u114 114),Z1553,Z1553⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R Z5832 u56 56) u120 120),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3521,(R (R Z7049 u44 44) u108 108),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3780,Z7187,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u1 Z823 1),Z4730,(R (R Z7838 u44 44) u108 108),(R u1 Z823 1)⟩,⟨(R Z1790 u43 43),(R (R (R Z5349 u56 56) u90 90) u120 120),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2744,Z6745,Z2744,Z2744⟩⟩,⟨⟨(R u71 Z327 71),Z4018,Z7331,(R u71 Z327 71)⟩,⟨Z1051,Z4894,Z1051,Z1051⟩,⟨(R u7 Z1984 7),(R Z5575 u114 114),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3020 57),(R (R Z6852 u44 44) u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z487 u90 90),Z4240,(R (R Z7470 u44 44) u108 108),(R Z487 u90 90)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5043 u114 114),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R u107 Z2239 107) u108 108),Z5707,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3382,Z6947,Z3382,Z3382⟩⟩,⟨⟨(R u110 Z682 110),(R Z4523 u102 102),(R (R Z7674 u44 44) u108 108),(R u110 Z682 110)⟩,⟨(R Z1601 u91 91),(R (R (R Z5184 u56 56) u84 84) u120 120),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R u121 Z2544 121),(R Z5858 u114 114),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3569,Z7070,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3618,Z7095,(R u1 Z15 1)⟩,⟨(R u71 Z739 71),Z4574,(R Z7742 u28 28),(R u71 Z739 71)⟩,⟨(R u1 Z1663 1),Z5250,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2623,Z6229,Z2623,Z2623⟩⟩,⟨⟨(R Z192 u84 84),Z3835,(R (R Z7234 u44 44) u108 108),(R Z192 u84 84)⟩,⟨Z880,(R Z4768 u90 90),Z880,Z880⟩,⟨(R Z1843 u44 44),(R Z5377 u90 90),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2843,Z6778,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z363 71),Z4072,Z7383,(R u71 Z363 71)⟩,⟨(R Z1101 u30 30),(R Z4926 u102 102),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2031,Z5613,Z2031,Z2031⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6883,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z575,(R Z4300 u90 90),(R (R Z7518 u44 44) u108 108),Z575⟩,⟨(R u27 Z1361 27),(R (R Z5080 u84 84) u90 90),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u126 (R u110 Z2384 110) 126),(R (R (R Z5744 u56 56) u102 102) u120 120),(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,⟨Z3446,(R Z6993 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3671,Z7122,(R u65 Z32 65)⟩,⟨Z775,Z4644,(R Z7766 u28 28),Z775⟩,⟨Z1706,(R (R Z5274 u56 56) u120 120),Z1706,Z1706⟩,⟨Z2658,(R (R (R Z6555 u28 28) u44 44) u108 108),Z2658,Z2658⟩⟩,⟨⟨Z268,Z3875,(R (R Z7279 u44 44) u108 108),Z268⟩,⟨(R u27 Z935 27),(R Z4832 u114 114),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1871,(R (R Z5406 u90 90) u114 114),Z1871,Z1871⟩,⟨(R Z2876 u120 120),Z6804,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4126 u84 84) u90 90),(R (R Z7407 u44 44) u108 108),(R u65 Z415 65)⟩,⟨(R u7 Z1143 7),Z4978,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2082 u102 102) u120 120),Z5648,(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R (R Z3259 u125 125) u128 128),Z6905,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z603,(R Z4397 u114 114),Z7567,Z603⟩,⟨(R Z1469 u30 30),(R Z5125 u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u107 Z2434 107),(R (R (R Z5776 u56 56) u114 114) u120 120),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3498,(R (R Z7032 u44 44) u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3739,Z7160,(R u65 Z65 65)⟩,⟨Z802,(R (R (R Z4684 u56 56) u114 114) u120 120),(R (R Z7804 u44 44) u108 108),Z802⟩,⟨(R (R Z1759 u102 102) u114 114),(R (R Z5311 u56 56) u120 120),(R (R Z1759 u102 102) u114 114),(R (R Z1759 u102 102) u114 114)⟩,⟨(R (R Z2713 u114 114) u120 120),Z6732,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨(R u7 Z309 7),Z3976,Z7302,(R u7 Z309 7)⟩,⟨Z989,(R Z4877 u114 114),Z989,Z989⟩,⟨Z1931,(R (R (R Z5539 u56 56) u102 102) u120 120),Z1931,Z1931⟩,⟨(R u121 Z2956 121),Z6833,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z456,(R (R (R Z4177 u56 56) u84 84) u120 120),(R Z7448 u28 28),Z456⟩,⟨Z1187,(R Z5011 u102 102),Z1187,Z1187⟩,⟨(R Z2161 u46 46),(R (R Z5684 u56 56) u120 120),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3341,Z6929,Z3341,Z3341⟩⟩,⟨⟨Z651,Z4462,Z7613,Z651⟩,⟨(R u27 Z1559 27),(R (R Z5166 u84 84) u114 114),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u110 Z2495 110),(R (R Z5836 u56 56) u120 120),(R u110 Z2495 110),(R u110 Z2495 110)⟩,⟨Z3527,Z7055,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3786,Z7197,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z840 65),Z4738,(R (R Z7845 u44 44) u108 108),(R u65 Z840 65)⟩,⟨(R u107 Z1796 107),(R Z5355 u90 90),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2764,Z6753,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z331 71),(R Z4025 u114 114),Z7338,(R u71 Z331 71)⟩,⟨Z1058,Z4899,Z1058,Z1058⟩,⟨(R u7 Z1992 7),Z5582,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 (R u27 Z3033 27) 57),(R (R Z6859 u44 44) u108 108),(R u57 (R u27 Z3033 27) 57),(R u57 (R u27 Z3033 27) 57)⟩⟩,⟨⟨(R Z492 u90 90),(R Z4258 u90 90),Z7477,(R Z492 u90 90)⟩,⟨(R u57 Z1242 57),(R (R Z5048 u56 56) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2310,(R Z5713 u102 102),Z2310,Z2310⟩,⟨Z3388,Z6965,Z3388,Z3388⟩⟩,⟨⟨(R u110 Z691 110),(R (R Z4529 u102 102) u114 114),(R Z7692 u28 28),(R u110 Z691 110)⟩,⟨(R Z1605 u91 91),(R (R (R Z5191 u56 56) u84 84) u120 120),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R u121 Z2551 121),(R Z5862 u114 114),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3575,Z7074,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3632,Z7100,(R u65 Z19 65)⟩,⟨(R u71 Z746 71),Z4582,(R Z7748 u28 28),(R u71 Z746 71)⟩,⟨(R u1 Z1677 1),(R Z5258 u102 102),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2637,Z6275,Z2637,Z2637⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3854,(R (R Z7244 u44 44) u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨Z885,Z4780,Z885,Z885⟩,⟨Z1850,(R Z5381 u90 90),Z1850,Z1850⟩,⟨Z2851,(R Z6783 u28 28),Z2851,Z2851⟩⟩,⟨⟨(R u71 Z367 71),Z4084,(R (R Z7388 u44 44) u108 108),(R u71 Z367 71)⟩,⟨Z1114,(R Z4939 u90 90),Z1114,Z1114⟩,⟨Z2043,(R (R Z5629 u56 56) u120 120),Z2043,Z2043⟩,⟨(R u62 Z3181 62),Z6888,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z583,(R Z4306 u90 90),(R Z7526 u28 28),Z583⟩,⟨(R (R u27 Z1365 27) u28 28),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R (R u27 Z1365 27) u28 28),(R (R u27 Z1365 27) u28 28)⟩,⟨(R u110 (R Z2396 u102 102) 110),(R Z5749 u102 102),(R u110 (R Z2396 u102 102) 110),(R u110 (R Z2396 u102 102) 110)⟩,⟨Z3452,Z7003,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3689,(R Z7132 u28 28),(R u1 Z36 1)⟩,⟨Z780,Z4660,Z7777,Z780⟩,⟨Z1717,(R Z5292 u114 114),Z1717,Z1717⟩,⟨Z2665,Z6713,Z2665,Z2665⟩⟩,⟨⟨Z272,Z3879,(R (R Z7283 u44 44) u108 108),Z272⟩,⟨(R (R Z967 u84 84) u91 91),Z4839,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1893,(R (R (R Z5412 u56 56) u90 90) u120 120),Z1893,Z1893⟩,⟨(R u57 Z2938 57),(R Z6808 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4146 u84 84) u102 102),Z7417,(R u65 Z424 65)⟩,⟨(R u71 Z1158 71),Z4987,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2093 57),(R Z5653 u102 102),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3318,Z6916,Z3318,Z3318⟩⟩,⟨⟨Z620,(R (R Z4412 u56 56) u120 120),(R (R Z7574 u44 44) u108 108),Z620⟩,⟨Z1484,(R (R Z5140 u84 84) u102 102),Z1484,Z1484⟩,⟨(R u107 Z2444 107),(R (R Z5786 u56 56) u120 120),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3505,Z7040,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3758,Z7164,(R u65 Z69 65)⟩,⟨Z806,(R (R Z4700 u56 56) u120 120),(R (R Z7813 u44 44) u108 108),Z806⟩,⟨(R (R Z1763 u102 102) u114 114),(R (R Z5334 u90 90) u114 114),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),Z6736,(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z318 71),(R Z3986 u90 90),Z7309,(R u71 Z318 71)⟩,⟨Z1023,Z4885,Z1023,Z1023⟩,⟨Z1940,(R (R Z5548 u56 56) u120 120),Z1940,Z1940⟩,⟨(R u121 Z2963 121),Z6838,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z460,(R Z4182 u84 84),Z7454,Z460⟩,⟨(R Z1205 u56 56),Z5020,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u107 Z2226 107),(R Z5694 u114 114),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3355,Z6934,Z3355,Z3355⟩⟩,⟨⟨Z657,(R Z4489 u114 114),Z7624,Z657⟩,⟨Z1581,(R (R Z5172 u84 84) u114 114),Z1581,Z1581⟩,⟨(R u57 Z2512 57),(R (R (R Z5840 u56 56) u114 114) u120 120),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3545,Z7060,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z161,Z3792,Z7209,Z161⟩,⟨(R u65 Z849 65),Z4747,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1814,(R Z5362 u90 90),Z1814,Z1814⟩,⟨(R (R Z2770 u118 118) u125 125),(R (R Z6760 u44 44) u108 108),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z335 7),Z4042,(R (R Z7349 u44 44) u108 108),(R u7 Z335 7)⟩,⟨Z1075,(R (R Z4905 u84 84) u90 90),Z1075,Z1075⟩,⟨(R u7 Z1997 7),(R Z5592 u114 114),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3055 121),(R (R Z6865 u44 44) u108 108),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u107 Z523 107),(R (R Z4271 u90 90) u102 102),(R (R Z7484 u44 44) u108 108),(R u107 Z523 107)⟩,⟨(R u57 (R u27 Z1251 27) 57),(R (R Z5054 u56 56) u120 120),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨(R Z2319 u46 46),(R Z5727 u102 102),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3415,Z6976,Z3415,Z3415⟩⟩,⟨⟨Z705,(R Z4539 u102 102),(R (R Z7714 u44 44) u108 108),Z705⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5201 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2570,(R (R Z5869 u56 56) u120 120),Z2570,Z2570⟩,⟨Z3589,(R (R Z7078 u44 44) u108 108),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3645,Z7104,(R u65 Z23 65)⟩,⟨Z754,Z4624,(R Z7754 u28 28),Z754⟩,⟨(R u65 Z1692 65),(R Z5263 u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2643,Z6419,Z2643,Z2643⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3861,(R (R (R Z7253 u28 28) u44 44) u108 108),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z913 u84 84) u114 114),(R Z4792 u90 90),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1857,(R Z5393 u90 90),Z1857,Z1857⟩,⟨Z2865,(R (R Z6789 u44 44) u108 108),Z2865,Z2865⟩⟩,⟨⟨Z386,Z4108,Z7399,Z386⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z4945 u90 90),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R Z2054 u56 56),Z5636,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R Z3232 u64 64),Z6893,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z593,(R Z4378 u102 102),(R (R Z7542 u44 44) u108 108),Z593⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R Z5109 u84 84) u114 114),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨Z2409,(R Z5762 u114 114),Z2409,Z2409⟩,⟨Z3469,Z7016,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3710,Z7146,(R u1 Z40 1)⟩,⟨Z791,Z4671,Z7784,Z791⟩,⟨Z1725,(R (R (R Z5300 u56 56) u114 114) u120 120),Z1725,Z1725⟩,⟨Z2670,Z6719,Z2670,Z2670⟩⟩,⟨⟨Z294,Z3883,Z7293,Z294⟩,⟨Z973,(R (R (R Z4856 u56 56) u102 102) u120 120),Z973,Z973⟩,⟨(R Z1920 u102 102),(R Z5417 u90 90),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u57 Z2942 57),Z6816,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4151 u84 84),(R Z7434 u28 28),(R u65 Z431 65)⟩,⟨(R u71 Z1167 71),Z4992,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2117 121),(R (R (R Z5660 u56 56) u102 102) u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3323,Z6921,Z3323,Z3323⟩⟩,⟨⟨Z628,Z4431,Z7586,Z628⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5146 u84 84) u102 102),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2463,(R (R (R Z5825 u56 56) u114 114) u120 120),Z2463,Z2463⟩,⟨Z3512,Z7044,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z88,Z3763,(R (R Z7169 u44 44) u108 108),Z88⟩,⟨Z810,(R (R Z4722 u56 56) u120 120),(R (R Z7827 u44 44) u108 108),Z810⟩,⟨Z1771,(R (R Z5341 u90 90) u102 102),Z1771,Z1771⟩,⟨Z2729,Z6740,Z2729,Z2729⟩⟩,⟨⟨(R u71 Z322 71),(R Z4006 u102 102),Z7321,(R u71 Z322 71)⟩,⟨Z1044,(R Z4890 u114 114),Z1044,Z1044⟩,⟨(R Z1949 u46 46),Z5565,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6843 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z467,Z4215,Z7462,Z467⟩,⟨Z1222,Z5038,Z1222,Z1222⟩,⟨(R u107 Z2235 107),(R (R Z5702 u56 56) u120 120),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3375,Z6939,Z3375,Z3375⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4515 u102 102),(R (R Z7639 u44 44) u108 108),(R (R Z677 u30 30) u46 46)⟩,⟨Z1589,(R (R Z5179 u84 84) u114 114),Z1589,Z1589⟩,⟨(R u57 Z2521 57),(R (R Z5850 u56 56) u120 120),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3563,(R (R Z7064 u44 44) u108 108),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z165,Z3806,Z7221,Z165⟩,⟨(R u65 Z856 65),(R Z4751 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1822,(R (R Z5368 u90 90) u102 102),Z1822,Z1822⟩,⟨(R u62 Z2781 62),Z6766,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4051 u84 84),(R Z7357 u28 28),(R u7 Z339 7)⟩,⟨Z1080,(R Z4913 u84 84),Z1080,Z1080⟩,⟨(R u71 Z2013 71),(R Z5601 u102 102),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z3092 u44 44) u64 64),Z6871,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨Z546,(R Z4276 u90 90),(R (R Z7497 u44 44) u108 108),Z546⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5063 u84 84),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u110 Z2325 110),(R (R Z5732 u102 102) u114 114),(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨Z3425,Z6980,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4544 u56 56) u102 102) u120 120),Z7724,(R u7 Z714 7)⟩,⟨Z1638,(R Z5224 u102 102),Z1638,Z1638⟩,⟨Z2579,Z6007,Z2579,Z2579⟩,⟨Z3595,Z7086,Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3614,(R (R Z7091 u44 44) u108 108),(R u1 Z12 1)⟩,⟨(R u7 Z723 7),(R Z4565 u114 114),(R Z7736 u28 28),(R u7 Z723 7)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5241 u114 114),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2586,Z6101,Z2586,Z2586⟩⟩,⟨⟨Z189,Z3825,Z7230,Z189⟩,⟨Z875,(R (R Z4762 u84 84) u114 114),Z875,Z875⟩,⟨Z1831,(R Z5374 u90 90),Z1831,Z1831⟩,⟨Z2836,Z6774,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z344 7),(R Z4060 u90 90),Z7376,(R u7 Z344 7)⟩,⟨Z1089,(R Z4919 u84 84),Z1089,Z1089⟩,⟨(R u71 Z2022 71),(R Z5606 u102 102),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z3118 u108 108) u122 122) u128 128),(R (R Z6878 u44 44) u108 108),(R (R (R Z3118 u108 108) u122 122) u128 128),(R (R (R Z3118 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z4291 u90 90) u114 114),(R (R Z7508 u44 44) u108 108),(R (R Z572 u28 28) u44 44)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5072 u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2347 u125 125),(R (R (R (R Z5740 u56 56) u102 102) u114 114) u120 120),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3441,(R (R Z6988 u44 44) u108 108),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3663,Z7113,(R u65 Z29 65)⟩,⟨Z771,(R (R Z4638 u56 56) u120 120),(R (R (R Z7759 u28 28) u44 44) u108 108),Z771⟩,⟨(R u65 Z1701 65),(R Z5271 u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2649,(R (R Z6519 u44 44) u108 108),Z2649,Z2649⟩⟩,⟨⟨Z265,Z3868,Z7273,Z265⟩,⟨(R u27 Z919 27),Z4822,(R u27 Z919 27),(R u27 Z919 27)⟩,⟨Z1867,(R (R Z5403 u90 90) u114 114),Z1867,Z1867⟩,⟨(R Z2873 u120 120),Z6798,(R Z2873 u120 120),(R Z2873 u120 120)⟩⟩,⟨⟨(R u1 Z398 1),Z4118,Z7404,(R u1 Z398 1)⟩,⟨(R u7 Z1137 7),Z4966,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2079 u102 102) u120 120),(R Z5642 u114 114),(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨Z3255,Z6900,Z3255,Z3255⟩⟩,⟨⟨(R Z598 u108 108),Z4391,(R (R Z7557 u44 44) u108 108),(R Z598 u108 108)⟩,⟨Z1447,(R Z5120 u84 84),Z1447,Z1447⟩,⟨(R u107 Z2428 107),(R (R Z5771 u56 56) u120 120),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3477,Z7025,Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3735,(R (R Z7154 u44 44) u108 108),(R u65 Z62 65)⟩,⟨Z798,(R (R (R Z4681 u56 56) u114 114) u120 120),Z7798,Z798⟩,⟨Z1734,Z5308,Z1734,Z1734⟩,⟨Z2682,(R (R Z6727 u44 44) u108 108),Z2682,Z2682⟩⟩,⟨⟨(R u7 Z304 7),(R Z3903 u84 84),Z7299,(R u7 Z304 7)⟩,⟨Z982,Z4864,Z982,Z982⟩,⟨Z1927,(R (R Z5529 u56 56) u120 120),Z1927,Z1927⟩,⟨(R u57 Z2947 57),Z6823,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z450,(R (R Z4167 u84 84) u114 114),(R Z7445 u28 28),Z450⟩,⟨(R u71 Z1175 71),(R Z5008 u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2145,(R (R Z5669 u56 56) u120 120),Z2145,Z2145⟩,⟨Z3333,Z6926,Z3333,Z3333⟩⟩,⟨⟨Z646,(R (R Z4458 u56 56) u120 120),Z7603,Z646⟩,⟨(R u27 Z1554 27),(R Z5153 u84 84),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u110 Z2482 110),Z5833,(R u110 Z2482 110),(R u110 Z2482 110)⟩,⟨Z3522,Z7051,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3782,(R Z7192 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u1 Z825 1),Z4732,(R (R Z7839 u44 44) u108 108),(R u1 Z825 1)⟩,⟨(R Z1791 u43 43),(R Z5350 u90 90),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2757,Z6747,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z328 71),Z4020,Z7332,(R u71 Z328 71)⟩,⟨Z1053,(R (R Z4895 u56 56) u120 120),Z1053,Z1053⟩,⟨(R u7 Z1986 7),(R Z5576 u114 114),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 (R u27 Z3022 27) 57),Z6856,(R u57 (R u27 Z3022 27) 57),(R u57 (R u27 Z3022 27) 57)⟩⟩,⟨⟨(R Z489 u90 90),(R (R Z4243 u56 56) u120 120),Z7474,(R Z489 u90 90)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z5044 u56 56) u114 114) u120 120),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R u107 Z2240 107) u108 108),(R Z5710 u102 102),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3384,Z6953,Z3384,Z3384⟩⟩,⟨⟨(R u110 Z685 110),(R Z4524 u102 102),(R (R Z7678 u44 44) u108 108),(R u110 Z685 110)⟩,⟨(R Z1602 u91 91),(R (R (R Z5187 u56 56) u84 84) u120 120),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R u121 Z2547 121),(R Z5859 u114 114),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3570,Z7071,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3619,Z7096,(R u1 Z16 1)⟩,⟨(R u71 Z740 71),Z4575,(R Z7743 u28 28),(R u71 Z740 71)⟩,⟨(R u1 Z1666 1),(R Z5252 u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2626,Z6269,Z2626,Z2626⟩⟩,⟨⟨Z194,Z3837,Z7241,Z194⟩,⟨Z881,Z4776,Z881,Z881⟩,⟨Z1845,(R Z5378 u90 90),Z1845,Z1845⟩,⟨(R Z2848 u56 56),Z6779,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4079 u102 102),(R (R Z7384 u44 44) u108 108),(R u71 Z364 71)⟩,⟨Z1103,(R Z4931 u114 114),Z1103,Z1103⟩,⟨Z2032,(R (R Z5614 u56 56) u120 120),Z2032,Z2032⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6884,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z577,(R (R (R Z4302 u56 56) u90 90) u120 120),Z7520,Z577⟩,⟨(R (R u27 Z1362 27) u28 28),(R (R Z5081 u84 84) u90 90),(R (R u27 Z1362 27) u28 28),(R (R u27 Z1362 27) u28 28)⟩,⟨(R u126 (R u110 Z2386 110) 126),(R Z5746 u102 102),(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,⟨Z3447,(R Z6995 u28 28),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3672,(R (R Z7124 u44 44) u108 108),(R u65 Z33 65)⟩,⟨Z777,Z4647,(R Z7768 u28 28),Z777⟩,⟨Z1712,(R Z5286 u114 114),Z1712,Z1712⟩,⟨Z2660,(R Z6563 u28 28),Z2660,Z2660⟩⟩,⟨⟨Z269,Z3876,Z7280,Z269⟩,⟨Z940,Z4834,Z940,Z940⟩,⟨Z1873,(R (R Z5407 u90 90) u114 114),Z1873,Z1873⟩,⟨Z2877,Z6805,Z2877,Z2877⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4128 u84 84) u90 90),Z7412,(R u65 Z418 65)⟩,⟨(R u7 Z1145 7),(R Z4980 u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2083,(R (R Z5650 u56 56) u120 120),Z2083,Z2083⟩,⟨(R (R Z3260 u125 125) u128 128),Z6906,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z606,(R Z4399 u114 114),Z7569,Z606⟩,⟨(R Z1470 u30 30),(R (R Z5132 u84 84) u114 114),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2435,(R Z5778 u114 114),Z2435,Z2435⟩,⟨Z3500,Z7037,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3741,Z7161,(R u65 Z66 65)⟩,⟨Z803,(R Z4686 u114 114),(R (R Z7808 u44 44) u108 108),Z803⟩,⟨(R Z1760 u102 102),(R (R Z5329 u90 90) u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),Z6733,(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u7 Z314 7),(R Z3978 u84 84),(R (R Z7303 u44 44) u108 108),(R u7 Z314 7)⟩,⟨(R Z992 u28 28),Z4879,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1934,(R Z5540 u102 102),Z1934,Z1934⟩,⟨(R u121 Z2957 121),Z6834,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z457,(R (R (R Z4178 u56 56) u84 84) u120 120),(R (R (R Z7449 u28 28) u44 44) u108 108),Z457⟩,⟨Z1193,(R Z5015 u114 114),Z1193,Z1193⟩,⟨(R (R Z2162 u44 44) u46 46),Z5685,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3351,Z6931,Z3351,Z3351⟩⟩,⟨⟨Z652,Z4464,(R (R Z7614 u44 44) u108 108),Z652⟩,⟨(R u27 Z1560 27),(R Z5168 u84 84),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R Z2505 u108 108) u128 128),Z5837,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3528,Z7056,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z141,Z3787,(R (R Z7198 u44 44) u108 108),Z141⟩,⟨(R u65 Z843 65),Z4739,Z7847,(R u65 Z843 65)⟩,⟨(R u107 Z1799 107),(R (R Z5357 u90 90) u114 114),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z6754 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4026 u114 114),(R (R Z7339 u44 44) u108 108),(R u71 Z332 71)⟩,⟨Z1064,(R (R Z4901 u56 56) u120 120),Z1064,Z1064⟩,⟨(R u7 Z1993 7),(R (R Z5584 u56 56) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3045 121),Z6861,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z493,(R Z4259 u90 90),Z7478,Z493⟩,⟨(R u57 Z1245 57),Z5050,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2313,(R (R (R Z5714 u56 56) u102 102) u120 120),Z2313,Z2313⟩,⟨Z3390,Z6966,Z3390,Z3390⟩⟩,⟨⟨(R u110 Z693 110),(R (R Z4531 u102 102) u114 114),Z7705,(R u110 Z693 110)⟩,⟨Z1606,(R Z5195 u90 90),Z1606,Z1606⟩,⟨(R Z2556 u114 114),(R (R Z5863 u56 56) u120 120),(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3577,Z7075,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3635,Z7101,(R u65 Z20 65)⟩,⟨(R u71 Z748 71),Z4584,(R Z7749 u28 28),(R u71 Z748 71)⟩,⟨(R u1 Z1678 1),(R Z5260 u102 102),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2638,(R Z6363 u28 28),Z2638,Z2638⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3858,Z7247,(R u7 (R u1 Z207 1) 7)⟩,⟨Z887,(R (R Z4781 u56 56) u120 120),Z887,Z887⟩,⟨Z1851,(R Z5390 u90 90),Z1851,Z1851⟩,⟨Z2862,Z6785,Z2862,Z2862⟩⟩,⟨⟨(R u71 Z368 71),Z4091,Z7389,(R u71 Z368 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z4940 u90 90),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2045,(R Z5632 u114 114),Z2045,Z2045⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z6889,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨Z584,(R Z4308 u90 90),(R Z7529 u28 28),Z584⟩,⟨(R (R u27 Z1366 27) u28 28),(R (R Z5086 u84 84) u90 90),(R (R u27 Z1366 27) u28 28),(R (R u27 Z1366 27) u28 28)⟩,⟨Z2401,(R (R (R Z5750 u56 56) u102 102) u120 120),Z2401,Z2401⟩,⟨Z3454,Z7010,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3696,(R (R (R Z7133 u28 28) u44 44) u108 108),(R u1 Z37 1)⟩,⟨Z782,(R (R Z4662 u56 56) u120 120),(R (R Z7778 u44 44) u108 108),Z782⟩,⟨Z1718,Z5294,Z1718,Z1718⟩,⟨Z2666,Z6714,Z2666,Z2666⟩⟩,⟨⟨Z285,Z3880,Z7284,Z285⟩,⟨(R (R Z968 u84 84) u91 91),Z4841,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1894,(R Z5414 u90 90),Z1894,Z1894⟩,⟨(R u57 Z2939 57),Z6810,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4147 u84 84) u102 102),Z7418,(R u65 Z427 65)⟩,⟨(R u71 Z1161 71),(R (R Z4988 u56 56) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2100 57),(R Z5655 u102 102),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3319,Z6918,Z3319,Z3319⟩⟩,⟨⟨Z621,Z4419,(R Z7578 u28 28),Z621⟩,⟨Z1485,(R (R (R Z5142 u84 84) u102 102) u114 114),Z1485,Z1485⟩,⟨(R u107 Z2446 107),(R (R Z5787 u56 56) u120 120),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3506,Z7041,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3759,Z7165,(R u65 Z70 65)⟩,⟨Z807,Z4706,(R (R Z7819 u44 44) u108 108),Z807⟩,⟨(R (R Z1764 u102 102) u114 114),(R Z5335 u90 90),(R (R Z1764 u102 102) u114 114),(R (R Z1764 u102 102) u114 114)⟩,⟨Z2719,Z6737,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z319 71),(R Z3988 u90 90),Z7314,(R u71 Z319 71)⟩,⟨Z1032,(R (R Z4886 u56 56) u120 120),Z1032,Z1032⟩,⟨Z1943,(R Z5560 u114 114),Z1943,Z1943⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z6840 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z461,(R Z4184 u84 84),Z7455,Z461⟩,⟨(R Z1206 u56 56),(R Z5030 u114 114),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u107 Z2228 107),(R (R (R Z5695 u56 56) u114 114) u120 120),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3357,(R Z6936 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z663,(R Z4491 u114 114),Z7632,Z663⟩,⟨Z1582,(R (R (R Z5175 u56 56) u84 84) u120 120),Z1582,Z1582⟩,⟨(R u57 Z2515 57),(R Z5841 u114 114),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3546,Z7061,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z162,Z3801,(R (R Z7211 u44 44) u108 108),Z162⟩,⟨(R u65 Z851 65),(R (R Z4748 u56 56) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1818,(R (R Z5363 u90 90) u102 102),Z1818,Z1818⟩,⟨(R Z2771 u125 125),Z6763,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z336 7),Z4046,Z7352,(R u7 Z336 7)⟩,⟨Z1076,(R Z4908 u84 84),Z1076,Z1076⟩,⟨(R u71 Z2007 71),Z5596,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6867,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u107 Z526 107),(R (R Z4272 u90 90) u102 102),Z7489,(R u107 Z526 107)⟩,⟨(R u57 Z1253 57),(R (R Z5055 u56 56) u120 120),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2320 u46 46),(R Z5728 u102 102),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3417,Z6977,Z3417,Z3417⟩⟩,⟨⟨(R u7 Z707 7),(R Z4540 u102 102),Z7718,(R u7 Z707 7)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R (R Z5205 u56 56) u90 90) u120 120),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2572,Z5871,Z2572,Z2572⟩,⟨Z3591,Z7082,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3647,Z7106,(R u65 Z25 65)⟩,⟨Z758,(R Z4625 u114 114),(R (R (R Z7755 u28 28) u44 44) u108 108),Z758⟩,⟨(R u65 Z1694 65),(R Z5264 u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2644,(R (R Z6433 u44 44) u108 108),Z2644,Z2644⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3862,Z7259,(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z4793 u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1860,(R (R (R Z5394 u56 56) u90 90) u120 120),Z1860,Z1860⟩,⟨Z2866,Z6793,Z2866,Z2866⟩⟩,⟨⟨Z387,(R (R Z4111 u56 56) u120 120),Z7400,Z387⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z4946 u90 90) u114 114),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2061,(R Z5638 u114 114),Z2061,Z2061⟩,⟨(R Z3233 u64 64),Z6894,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z594 u108 108),(R Z4379 u102 102),Z7546,(R Z594 u108 108)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5111 u84 84),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2411,Z5764,Z2411,Z2411⟩,⟨Z3470,(R (R Z7018 u44 44) u108 108),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3712,Z7147,(R u1 Z41 1)⟩,⟨Z794,Z4672,Z7785,Z794⟩,⟨Z1726,(R Z5301 u114 114),Z1726,Z1726⟩,⟨Z2674,Z6720,Z2674,Z2674⟩⟩,⟨⟨(R Z295 u102 102),Z3884,Z7294,(R Z295 u102 102)⟩,⟨Z974,(R Z4857 u102 102),Z974,Z974⟩,⟨(R Z1921 u102 102),(R Z5510 u102 102),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u57 Z2943 57),Z6817,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z436,(R Z4152 u84 84),Z7437,Z436⟩,⟨(R u71 Z1169 71),(R (R Z4999 u56 56) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5661 u102 102),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3325,(R Z6922 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z631,Z4439,(R Z7591 u28 28),Z631⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5147 u84 84) u102 102),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z5826 u114 114),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3515,Z7045,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3775,Z7176,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u1 Z814 1),(R (R Z4723 u56 56) u120 120),(R (R Z7828 u44 44) u108 108),(R u1 Z814 1)⟩,⟨Z1777,(R Z5342 u90 90),Z1777,Z1777⟩,⟨Z2735,Z6742,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z324 71),(R Z4008 u102 102),Z7326,(R u71 Z324 71)⟩,⟨Z1046,(R (R (R Z4891 u56 56) u114 114) u120 120),Z1046,Z1046⟩,⟨(R Z1950 u46 46),(R (R Z5569 u56 56) u120 120),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R (R Z6844 u28 28) u44 44) u108 108),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z470,Z4216,Z7465,Z470⟩,⟨(R Z1229 u84 84),(R (R Z5039 u56 56) u120 120),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R u107 Z2236 107) u108 108),Z5703,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3376,Z6940,Z3376,Z3376⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4516 u102 102),Z7641,(R (R Z678 u30 30) u46 46)⟩,⟨Z1594,(R (R (R (R Z5180 u56 56) u84 84) u114 114) u120 120),Z1594,Z1594⟩,⟨(R u57 Z2522 57),(R (R (R Z5854 u56 56) u114 114) u120 120),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3564,Z7067,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z166,Z3818,Z7222,Z166⟩,⟨Z864,(R (R Z4752 u84 84) u90 90),Z864,Z864⟩,⟨Z1824,(R (R Z5369 u90 90) u102 102),Z1824,Z1824⟩,⟨(R u62 Z2789 62),Z6767,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4052 u84 84),(R (R (R Z7358 u28 28) u44 44) u108 108),(R u7 Z340 7)⟩,⟨Z1082,(R Z4914 u84 84),Z1082,Z1082⟩,⟨(R u71 Z2016 71),(R (R Z5602 u102 102) u114 114),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6873,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z547,(R Z4282 u90 90),Z7499,Z547⟩,⟨Z1296,(R Z5065 u84 84),Z1296,Z1296⟩,⟨Z2332,(R Z5734 u102 102),Z2332,Z2332⟩,⟨Z3427,Z6981,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z716 7),(R Z4546 u102 102),Z7726,(R u7 Z716 7)⟩,⟨Z1640,Z5231,Z1640,Z1640⟩,⟨Z2581,Z6033,Z2581,Z2581⟩,⟨Z3596,Z7087,Z3596,Z3596⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33275 ok33275)
