import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s30268 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3162479) (lf 155653) (lf 155653)) (node (lf 55528894308389) (lf 139649520484396) (lf 55528894308389) (lf 55528894308389)) (node (lf 1646665) (lf 134702523580428) (lf 1646665) (lf 1646665)) (node (lf 13208400242012121219142) (lf 122055723565076) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 106507) (lf 13422878792) (lf 106507) (lf 106507)) (node (lf 846771849111306380) (lf 136354877866086) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1695949) (lf 1071953476592713776) (lf 1695949) (lf 1695949)) (node (lf 134155586912434) (lf 999900282681540634) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 10403094675) (lf 126452897726516) (lf 10403094675) (lf 10403094675)) (node (lf 12953526425) (lf 8412670155297269645356) (lf 12953526425) (lf 12953526425)) (node (lf 66526963769369) (lf 7305649318299359805448) (lf 66526963769369) (lf 66526963769369)) (node (lf 3449251) (lf 828759099868315690) (lf 3449251) (lf 3449251))) (node (node (lf 981886983751221386) (lf 8412490000317058220056) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 9445602264933595545776) (lf 9371900858127027437632) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 123710025195727) (lf 7305658327697637818380) (lf 123710025195727) (lf 123710025195727)) (lf 3473717))) (node (node (node (lf 1597579) (lf 3539321) (lf 1597579) (lf 1597579)) (node (lf 10847144907794660253702) (lf 119859250413626) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 972888033719779464) (lf 16442884116) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 15973761226) (lf 747687700647411734) (lf 15973761226) (lf 15973761226))) (node (node (lf 774698310208405636) (lf 15033491552) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12819243183) (lf 139646432870440) (lf 12819243183) (lf 12819243183)) (node (lf 1745107) (lf 16443490398) (lf 1745107) (lf 1745107)) (node (lf 1693419988264583256) (lf 7969759139746015428640) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 954846693886673028) (lf 981896874993221643) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015911211163) (lf 1116994970222805044) (lf 105015911211163) (lf 105015911211163)) (node (lf 136903762026697) (lf 7010555456314998652936) (lf 136903762026697) (lf 136903762026697)) (node (lf 3260687) (lf 8191327243009885143088) (lf 3260687) (lf 3260687))) (node (node (lf 12819095707) (lf 7822320290746845429784) (lf 12819095707) (lf 12819095707)) (node (lf 15235375299) (lf 9372062992111659581512) (lf 15235375299) (lf 15235375299)) (node (lf 53332690051105) (lf 7969849200743446724620) (lf 53332690051105) (lf 53332690051105)) (lf 3522881))) (node (node (node (lf 10000343173) (lf 112159246352395) (lf 10000343173) (lf 10000343173)) (node (lf 10994520702000933650442) (lf 116561655005256) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 59928551661581) (lf 16442933274) (lf 59928551661581) (lf 59928551661581)) (node (lf 2089199) (lf 1071953475719790614) (lf 2089199) (lf 2089199))) (node (node (lf 1433739) (lf 9060122664) (lf 1433739) (lf 1433739)) (node (lf 106114751783085) (lf 1008922871206674472) (lf 106114751783085) (lf 106114751783085)) (node (lf 102762974726248130400632900) (lf 828743704423596040) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007261) (lf 7969885240535582031904) (lf 2007261) (lf 2007261))) (node (node (lf 48929945346057) (lf 1035951068658057312) (lf 48929945346057) (lf 48929945346057)) (node (lf 11732696719070832476190) (lf 1008918473160097844) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 122610379350171) (lf 7969876220142187741192) (lf 122610379350171) (lf 122610379350171)) (node (lf 3244315) (lf 108864402407486) (lf 3244315) (lf 3244315))) (node (node (lf 106113677861009) (lf 9371927857734559154200) (lf 106113677861009) (lf 106113677861009)) (node (lf 117111747289283) (lf 9150611997831264501844) (lf 117111747289283) (lf 117111747289283)) (node (lf 17248821465) (lf 1071938082556788756) (lf 17248821465) (lf 17248821465)) (lf 3391829))) (node (node (node (lf 1368199) (lf 1143997877296545816) (lf 1368199) (lf 1368199)) (node (lf 11068532859376786292772) (lf 125358553464916) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6375989323) (lf 1071946879522947108) (lf 6375989323) (lf 6375989323)) (node (lf 974947) (lf 6272613645666841002010) (lf 974947) (lf 974947))) (node (node (lf 9731940489) (lf 918828887084204043) (lf 9731940489) (lf 9731940489)) (node (lf 12550824099) (lf 7379535393577343860780) (lf 12550824099) (lf 12550824099)) (node (lf 14967054535) (lf 7453178234893030866952) (lf 14967054535) (lf 14967054535)) (node (lf 2105599) (lf 8191246171619522560036) (lf 2105599) (lf 2105599))) (node (node (lf 828750302635262088) (lf 119856968712216) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 175926223028256) (lf 1117018059967332404) (lf 175926223028256) (lf 175926223028256)) (node (lf 15101305051) (lf 9395421196) (lf 15101305051) (lf 15101305051)) (node (lf 3195179) (lf 118760812511306) (lf 3195179) (lf 3195179))) (node (node (lf 6644097059) (lf 15033172008) (lf 6644097059) (lf 6644097059)) (node (lf 8412670170696942895236) (lf 1103463281693196296) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1859747) (lf 91269397528596) (lf 1859747) (lf 1859747)) (lf 3375457)))) (node (node (node (node (lf 548883) (lf 3482023) (lf 548883) (lf 548883)) (node (lf 88255274414891845003001860) (lf 13690830900) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 48933166948361) (lf 134700106694676) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407143526599) (lf 792718200033984534) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1155211) (lf 13691314252) (lf 1155211) (lf 1155211)) (node (lf 3288719399) (lf 900814488306286632) (lf 3288719399) (lf 3288719399)) (node (lf 15101173961) (lf 909831586588475454) (lf 15101173961) (lf 15101173961)) (node (lf 958549) (lf 107762474844186) (lf 958549) (lf 958549))) (node (node (lf 14161240211) (lf 918836587625283642) (lf 14161240211) (lf 14161240211)) (node (lf 136352328261784) (lf 9371927868729675431980) (lf 136352328261784) (lf 136352328261784)) (node (lf 14564368585) (lf 6494001586253917896712) (lf 14564368585) (lf 14564368585)) (node (lf 3211529) (lf 12349423658) (lf 3211529) (lf 3211529))) (node (node (lf 2214846487) (lf 918817891967991832) (lf 2214846487) (lf 2214846487)) (node (lf 9445602263833815416992) (lf 9150503904843137646664) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 17114603743) (lf 7453250294686092181516) (lf 17114603743) (lf 17114603743)) (lf 3391803))) (node (node (node (lf 7158066364012550996100) (lf 3391869) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26940786663461) (lf 136351925076026) (lf 26940786663461) (lf 26940786663461)) (node (lf 12175256455500754599946) (lf 134701985955862) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 130857051963562) (lf 1071946878649925654) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 385041) (lf 15301640203) (lf 385041) (lf 385041)) (node (lf 16040452267) (lf 981886979388424232) (lf 16040452267) (lf 16040452267)) (node (lf 1794259) (lf 6124949611188743929864) (lf 1794259) (lf 1794259)) (node (lf 1153058410180837560) (lf 882806692772347936) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 116558434312324) (lf 1144026463994478603) (lf 116558434312324) (lf 116558434312324)) (node (lf 846779546229620890) (lf 981890277923356724) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 123709622395033) (lf 7969786148149640167432) (lf 123709622395033) (lf 123709622395033)) (node (lf 3227925) (lf 13154844740) (lf 3227925) (lf 3227925))) (node (node (lf 1318945) (lf 9371846792941266337816) (lf 1318945) (lf 1318945)) (node (lf 55530236715075) (lf 8412697194487219961932) (lf 55530236715075) (lf 55530236715075)) (node (lf 12986944728738600517664) (lf 108861046964236) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3227975))) (node (node (node (lf 11074117765) (lf 10201653272) (lf 11074117765) (lf 11074117765)) (node (lf 11611234467) (lf 126457259802696) (lf 11611234467) (lf 11611234467)) (node (lf 13758980293) (lf 972865488294707232) (lf 13758980293) (lf 13758980293)) (node (lf 16040911023) (lf 122058139484182) (lf 16040911023) (lf 16040911023))) (node (node (lf 1695879) (lf 112155286634507) (lf 1695879) (lf 1695879)) (node (lf 12953460909) (lf 1144034160575987752) (lf 12953460909) (lf 12953460909)) (node (lf 102762974726248130400518164) (lf 720650709317632008) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2089087) (lf 122056528871456) (lf 2089087) (lf 2089087))) (node (node (lf 48930482233353) (lf 1144039658134208523) (lf 48930482233353) (lf 48930482233353)) (node (lf 17114341567) (lf 981901273039798324) (lf 17114341567) (lf 17114341567)) (node (lf 999920078253867210) (lf 7969885227341442498568) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3211553) (lf 8191246189211708604484) (lf 3211553) (lf 3211553))) (node (node (lf 864779649745617040) (lf 9371954879332323426328) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 125907840344261) (lf 8486511200076538052698) (lf 125907840344261) (lf 125907840344261)) (node (lf 1859683) (lf 828750302298767380) (lf 1859683) (lf 1859683)) (lf 3539285))) (node (node (node (lf 79790579942186610048679940) (lf 11543085063) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 103915728511147) (lf 123159932829786) (lf 103915728511147) (lf 103915728511147)) (node (lf 7449862223) (lf 1103492970520854566) (lf 7449862223) (lf 7449862223)) (node (lf 1007699) (lf 87971265249306) (lf 1007699) (lf 1007699))) (node (node (lf 10805715081) (lf 1026915279751708683) (lf 10805715081) (lf 10805715081)) (node (lf 1387172460461703188) (lf 9150422824656682041388) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14497235142) (lf 6125039683181291503624) (lf 14497235142) (lf 14497235142)) (node (lf 17249018081) (lf 118758262374436) (lf 17249018081) (lf 17249018081))) (node (node (lf 972878685320454280) (lf 136349643374616) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 106115691421857) (lf 8043699252721969889338) (lf 106115691421857) (lf 106115691421857)) (node (lf 15101305037) (lf 7969687071156861091852) (lf 15101305037) (lf 15101305037)) (lf 3391789)) (node (node (lf 15235063971) (lf 17046683688) (lf 15235063971) (lf 15235063971)) (node (lf 56630151028807) (lf 1103473177297993736) (lf 56630151028807) (lf 56630151028807)) (node (lf 13134604257418382426180) (lf 7969786154746709934100) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3514795)))) (node (node (node (node (lf 1204357) (lf 3162487) (lf 1204357) (lf 1204357)) (node (lf 125355869642914) (lf 15301640244) (lf 125355869642914) (lf 125355869642914)) (node (lf 110514274869385) (lf 1103472078591655956) (lf 110514274869385) (lf 110514274869385)) (node (lf 130857387704518) (lf 972862187813158934) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 1155085) (lf 14228185172) (lf 1155085) (lf 1155085)) (node (lf 4228243499) (lf 1026915279751708712) (lf 4228243499) (lf 4228243499)) (node (lf 1679505) (lf 1103500669115629636) (lf 1679505) (lf 1679505)) (node (lf 2007253) (lf 8781623041275036631066) (lf 2007253) (lf 2007253))) (node (node (lf 46732801155093) (lf 1026922976333217803) (lf 46732801155093) (lf 46732801155093)) (node (lf 11585104751532957909034) (lf 9150611975841031946284) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 16711950553) (lf 7305658325498614562824) (lf 16711950553) (lf 16711950553)) (node (lf 3178765) (lf 882806693846089776) (lf 3178765) (lf 3178765))) (node (node (lf 4228112411) (lf 1026904284635496472) (lf 4228112411) (lf 4228112411)) (node (lf 13356277955) (lf 9150539933640156676168) (lf 13356277955) (lf 13356277955)) (node (lf 14967070927) (lf 7969786150348663422988) (lf 14967070927) (lf 14967070927)) (lf 3162431))) (node (node (node (lf 2483101701) (lf 3506557) (lf 2483101701) (lf 2483101701)) (node (lf 1333091880732508196) (lf 116561118134336) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 120410282221763) (lf 134703328296982) (lf 120410282221763) (lf 120410282221763)) (node (lf 1639370194458083372) (lf 792726996127137814) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 647215) (lf 16643981319) (lf 647215) (lf 647215)) (node (lf 1450033) (lf 1144019866924613672) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 7231754255613330292744) (lf 14698569875) (lf 14698569875)) (node (lf 1007675) (lf 999900283084193824) (lf 1007675) (lf 1007675))) (node (node (lf 1252017190694215686) (lf 1035944471588290644) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 12953559213) (lf 954873077803057204) (lf 12953559213) (lf 12953559213)) (node (lf 52232909905947) (lf 999900281473581064) (lf 52232909905947) (lf 52232909905947)) (node (lf 3277079) (lf 1071965575314260038) (lf 3277079) (lf 3277079))) (node (node (lf 53330676293657) (lf 8412634115505134338072) (lf 53330676293657) (lf 53330676293657)) (node (lf 55530505183301) (lf 9150611993433217990732) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101321437) (lf 8781623033578455236620) (lf 15101321437) (lf 15101321437)) (lf 3457353))) (node (node (node (lf 13221798021) (lf 774702701744422923) (lf 13221798021) (lf 13221798021)) (node (lf 6862972516324592599178) (lf 119860458373196) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 112713566560397) (lf 1103478676735262756) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911023) (lf 999906875724562454) (lf 16040911023) (lf 16040911023))) (node (node (lf 7600842271574581133446) (lf 125353386082344) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1466419) (lf 1144039658134208552) (lf 1466419) (lf 1466419)) (node (lf 121510330671253) (lf 891787497707847688) (lf 121510330671253) (lf 121510330671253)) (node (lf 14093884496544902398014) (lf 828755800930730020) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 119307817394325) (lf 10200875032) (lf 119307817394325) (lf 119307817394325)) (node (lf 12819325087) (lf 1117009263874179124) (lf 12819325087) (lf 12819325087)) (node (lf 999919527894007962) (lf 8191327221019652587528) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3227941) (lf 118760409858116) (lf 3227941) (lf 3227941))) (node (node (lf 8265006124671624741008) (lf 11543085096) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 125907571875973) (lf 9150612004428334268512) (lf 125907571875973) (lf 125907571875973)) (node (lf 15504023779) (lf 6125057704176870785044) (lf 15504023779) (lf 15504023779)) (lf 3440987))) (node (node (node (lf 110511187370117) (lf 425995) (lf 110511187370117) (lf 110511187370117)) (node (lf 103915460059277) (lf 139652607492186) (lf 103915460059277) (lf 103915460059277)) (node (lf 1958095) (lf 1103478677137915946) (lf 1958095) (lf 1958095)) (node (lf 679987) (lf 6494019610548032061466) (lf 679987) (lf 679987))) (node (node (lf 1319057) (lf 105562444922932) (lf 1319057) (lf 1319057)) (node (lf 12416606375) (lf 9150485875051465343020) (lf 12416606375) (lf 12416606375)) (node (lf 53332287332425) (lf 7010483398720960593928) (lf 53332287332425) (lf 53332287332425)) (node (lf 17248821441) (lf 12349390886) (lf 17248821441) (lf 17248821441))) (node (node (lf 10404224882845061103626) (lf 900803493189976088) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 106115691323553) (lf 8412670162993851039802) (lf 106115691323553) (lf 106115691323553)) (node (lf 53332690034767) (lf 87970325725196) (lf 53332690034767) (lf 53332690034767)) (lf 3522863)) (node (node (lf 12013887651) (lf 109962706092076) (lf 12013887651) (lf 12013887651)) (node (lf 12027736546106338197510) (lf 1103490769484300296) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13134604257418382180388) (lf 12349243412) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3424613)))) (node (node (node (node (lf 1335431) (lf 3424633) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 105565599039546) (lf 1368103) (lf 1368103)) (node (lf 14564270277) (lf 1103478675661520916) (lf 14564270277) (lf 14564270277)) (node (lf 16040878283) (lf 882793492458504214) (lf 16040878283) (lf 16040878283))) (node (node (lf 9887797121270128132100) (lf 14630838362) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 7449600047) (lf 109955995041832) (lf 7449600047) (lf 7449600047)) (node (lf 1843345) (lf 16443293766) (lf 1843345) (lf 1843345)) (node (lf 1684415537923154022) (lf 90170691190816) (lf 1684415537923154022) (lf 1684415537923154022))) (node (node (lf 10182981059645284720644) (lf 900825487650652224) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 105016045559963) (lf 918836583665713204) (lf 105016045559963) (lf 105016045559963)) (node (lf 16711884953) (lf 7305676339897124077576) (lf 16711884953) (lf 16711884953)) (node (lf 3293453) (lf 104465416306736) (lf 3293453) (lf 3293453))) (node (node (lf 6375858207) (lf 7379535382582227583000) (lf 6375858207) (lf 6375858207)) (node (lf 13624729795) (lf 9150593976835685220424) (lf 13624729795) (lf 13624729795)) (node (lf 17114587295) (lf 909828289194442764) (lf 17114587295) (lf 17114587295)) (lf 3375425))) (node (node (node (lf 2483200005) (lf 3408255) (lf 2483200005) (lf 2483200005)) (node (lf 1400875) (lf 126456722931776) (lf 1400875) (lf 1400875)) (node (lf 14698504387) (lf 134706147213334) (lf 14698504387) (lf 14698504387)) (node (lf 1648378493358686254) (lf 891809487940616214) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1302673) (lf 17046683655) (lf 1302673) (lf 1302673)) (node (lf 35737416572945) (lf 1144024264971190312) (lf 35737416572945) (lf 35737416572945)) (node (lf 51132995624981) (lf 8190984947447971807240) (lf 51132995624981) (lf 51132995624981)) (node (lf 1711434936395595868) (lf 7969876233336327274528) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 13745439023113) (lf 1026940570868416602) (lf 13745439023113) (lf 13745439023113)) (node (lf 69823350956091) (lf 1117002666804314164) (lf 69823350956091) (lf 69823350956091)) (node (lf 104576584825608357357895706) (lf 7969849198544423469064) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3490073) (lf 14497022040) (lf 3490073) (lf 3490073))) (node (node (lf 87046201075363972919787536) (lf 8412670144302153367576) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 97926681115941660810297348) (lf 9371927890719907987540) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101321377) (lf 882786895388655636) (lf 15101321377) (lf 15101321377)) (lf 3391821))) (node (node (node (lf 188423) (lf 1008889888475185176) (lf 188423) (lf 188423)) (node (lf 24741897609229) (lf 136353133035596) (lf 24741897609229) (lf 24741897609229)) (node (lf 14832738445) (lf 1103500666968145956) (lf 14832738445) (lf 14832738445)) (node (lf 1958065) (lf 999917870841004054) (lf 1958065) (lf 1958065))) (node (node (lf 3288473613) (lf 94561490010123) (lf 3288473613) (lf 3288473613)) (node (lf 3959840803) (lf 954857684640104492) (lf 3959840803) (lf 3959840803)) (node (lf 9003002017000365523092) (lf 5903651732698609958920) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140754603065534) (lf 7305703376888051138596) (lf 140754603065534) (lf 140754603065534))) (node (node (lf 101715631349897) (lf 105563317338136) (lf 101715631349897) (lf 101715631349897)) (node (lf 9371810785588751483038) (lf 1144034160575987764) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 6241869901) (lf 81373255860236) (lf 6241869901) (lf 6241869901)) (node (lf 3408169) (lf 8191327255104513048646) (lf 3408169) (lf 3408169))) (node (node (lf 2885984291) (lf 13422362664) (lf 2885984291) (lf 2885984291)) (node (lf 125908377182341) (lf 9371981942711529554020) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892579) (lf 7969732111551181389844) (lf 1892579) (lf 1892579)) (lf 3244383))) (node (node (node (lf 900799099506311300) (lf 12483387450) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 103915460010125) (lf 139653010145376) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966972615) (lf 1103490772168654896) (lf 14966972615) (lf 14966972615)) (node (lf 2007219) (lf 828759098794573850) (lf 2007219) (lf 2007219))) (node (node (lf 1812111379) (lf 119856096297012) (lf 1812111379) (lf 1812111379)) (node (lf 12752191666) (lf 8265060173910305767468) (lf 12752191666) (lf 12752191666)) (node (lf 48933972287513) (lf 7969714090555602108424) (lf 48933972287513) (lf 48933972287513)) (node (lf 3252619) (lf 7969903258232626429990) (lf 3252619) (lf 3252619))) (node (node (lf 120409073868947) (lf 774702702281457688) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115288670369) (lf 8265060184905422045248) (lf 106115288670369) (lf 106115288670369)) (node (lf 69825364451407) (lf 7453223273088327909388) (lf 69825364451407) (lf 69825364451407)) (lf 3309873)) (node (node (lf 29140078338083) (lf 123156845821996) (lf 29140078338083) (lf 29140078338083)) (node (lf 13893165251) (lf 1103512759717183496) (lf 13893165251) (lf 13893165251)) (node (lf 1099004218327990436) (lf 107762072190996) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3359079))))) (node (node (node (node (node (lf 286725) (lf 3285391) (lf 286725) (lf 286725)) (node (lf 55528894341157) (lf 12482723892) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933166964805) (lf 1103490769752735756) (lf 48933166964805) (lf 48933166964805)) (node (lf 13208400242012121219110) (lf 130851816718356) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 221195) (lf 13422362635) (lf 221195) (lf 221195)) (node (lf 846773498580074636) (lf 139653412798566) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 15101190345) (lf 134703329247300) (lf 15101190345) (lf 15101190345)) (node (lf 2007157) (lf 12349292570) (lf 2007157) (lf 2007157))) (node (node (lf 12013707411) (lf 136348502523956) (lf 12013707411) (lf 12013707411)) (node (lf 16711688377) (lf 9150539918246993887276) (lf 16711688377) (lf 16711688377)) (node (lf 66526426767385) (lf 7453223270889304653832) (lf 66526426767385) (lf 66526426767385)) (node (lf 3514795) (lf 7969786166841337839658) (lf 3514795) (lf 3514795))) (node (node (lf 8043618172539877081226) (lf 9371720692151699734552) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9445602264933595545760) (lf 9371954901322555981888) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 140202833862875) (lf 7969741114352389636108) (lf 140202833862875) (lf 140202833862875)) (lf 3506485))) (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (node (lf 15503515811) (lf 123157785346106) (lf 15503515811) (lf 15503515811)) (node (lf 1663051) (lf 134701180551190) (lf 1663051) (lf 1663051)) (node (lf 15973761194) (lf 972867685371379734) (lf 15973761194) (lf 15973761194))) (node (node (lf 918813498284261508) (lf 15033171979) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16040468655) (lf 864793387331960872) (lf 16040468655) (lf 16040468655)) (node (lf 14698586323) (lf 630578716099051528) (lf 14698586323) (lf 14698586323)) (node (lf 206716307144792) (lf 828759099197227040) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 116558434312338) (lf 1026932871938015243) (lf 116558434312338) (lf 116558434312338)) (node (lf 102816351084699) (lf 900825483422728244) (lf 102816351084699) (lf 102816351084699)) (node (lf 119311307448473) (lf 7231916385199915925512) (lf 119311307448473) (lf 119311307448473)) (node (lf 3293455) (lf 118759067680816) (lf 3293455) (lf 3293455))) (node (node (lf 14966579355) (lf 8265042148516679974936) (lf 14966579355) (lf 14966579355)) (node (lf 8338874188302428700867) (lf 8265096220299510841420) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332690018337) (lf 8191237151226128269324) (lf 53332690018337) (lf 53332690018337)) (lf 3547567))) (node (node (node (lf 11074084997) (lf 116557292929035) (lf 11074084997) (lf 11074084997)) (node (lf 102816082665643) (lf 119860189937736) (lf 102816082665643) (lf 102816082665643)) (node (lf 12249124504285601153092) (lf 1071941381964808218) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1958095) (lf 107764488110102) (lf 1958095) (lf 1958095))) (node (node (lf 1695883) (lf 3489988619) (lf 1695883) (lf 1695883)) (node (lf 11879702701) (lf 1026937269984591912) (lf 11879702701) (lf 11879702701)) (node (lf 102762974726248130400632852) (lf 7969660047360073564168) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007229) (lf 108862389141536) (lf 2007229) (lf 2007229))) (node (node (lf 18143619751945) (lf 1117015861950873696) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953575611) (lf 1026932871938015284) (lf 12953575611) (lf 12953575611)) (node (lf 121510733373595) (lf 8191237149027105013768) (lf 121510733373595) (lf 121510733373595)) (node (lf 3277083) (lf 7969903271426765963326) (lf 3277083) (lf 3277083))) (node (node (lf 123705863905425) (lf 8412724187497681911832) (lf 123705863905425) (lf 123705863905425)) (node (lf 125907840311491) (lf 9371972926716181774420) (lf 125907840311491) (lf 125907840311491)) (node (lf 15101272225) (lf 7969687075554907602964) (lf 15101272225) (lf 15101272225)) (lf 3424597))) (node (node (node (lf 1630343) (lf 1105960) (lf 1630343) (lf 1630343)) (node (lf 11068532857727317475340) (lf 126458065109076) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7449731147) (lf 1103475378334548006) (lf 7449731147) (lf 7449731147)) (node (lf 974931) (lf 7453205266386399789082) (lf 974931) (lf 974931))) (node (node (lf 10805715085) (lf 954857684640038923) (lf 10805715085) (lf 10805715085)) (node (lf 12550824083) (lf 7527109346167288709164) (lf 12550824083) (lf 12550824083)) (node (lf 14967005383) (lf 7969687068957837836296) (lf 14967005383) (lf 14967005383)) (node (lf 17249067233) (lf 108862657576996) (lf 17249067233) (lf 17249067233))) (node (node (lf 972865490711117960) (lf 123155503644696) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 175926222913568) (lf 1144039658134208564) (lf 175926222913568) (lf 175926222913568)) (node (lf 14832853205) (lf 6051225687487578062860) (lf 14832853205) (lf 14832853205)) (node (lf 3244331) (lf 122060286967896) (lf 3244331) (lf 3244331))) (node (node (lf 11208532131) (lf 15301640232) (lf 11208532131) (lf 11208532131)) (node (lf 8412670172895966150788) (lf 134699301388296) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876069) (lf 7453250299084138692628) (lf 1876069) (lf 1876069)) (lf 3408225)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359091) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125905692565667) (lf 14227767348) (lf 125905692565667) (lf 125905692565667)) (node (lf 1477229061188648968) (lf 1103466581033435156) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 131407143526567) (lf 101165404733462) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1269899) (lf 13690830859) (lf 1269899) (lf 1269899)) (node (lf 4228259887) (lf 918828887084204072) (lf 4228259887) (lf 4228259887)) (node (lf 1679561) (lf 1103500668712976446) (lf 1679561) (lf 1679561)) (node (lf 958517) (lf 7969903251635556663322) (lf 958517) (lf 958517))) (node (node (lf 945853788618653843) (lf 918836583665713163) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 1531963) (lf 8412724198492798189612) (lf 1531963) (lf 1531963)) (node (lf 16711885013) (lf 828753600028393480) (lf 16711885013) (lf 16711885013)) (node (lf 3227913) (lf 7969849217236121141290) (lf 3227913) (lf 3227913))) (node (node (lf 4228128799) (lf 954846689523826712) (lf 4228128799) (lf 4228128799)) (node (lf 4765294659) (lf 9371864833728054919240) (lf 4765294659) (lf 4765294659)) (node (lf 15101321375) (lf 7969759128750899150860) (lf 15101321375) (lf 15101321375)) (lf 3440955))) (node (node (node (lf 1089541) (lf 3416479) (lf 1089541) (lf 1089541)) (node (lf 22542605918217) (lf 139650460008506) (lf 22542605918217) (lf 22542605918217)) (node (lf 113813212455107) (lf 96765278027798) (lf 113813212455107) (lf 113813212455107)) (node (lf 7315693645) (lf 792724797103849494) (lf 7315693645) (lf 7315693645))) (node (node (lf 647185) (lf 15301959780) (lf 647185) (lf 647185)) (node (lf 12819226791) (lf 1035930175722176552) (lf 12819226791) (lf 12819226791)) (node (lf 1728707) (lf 6272523563778688778248) (lf 1728707) (lf 1728707)) (node (lf 136905573990584) (lf 891813892027105312) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 10256524826167014998022) (lf 1008922873824018516) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 855786745484361882) (lf 1008911876090232884) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 136904298930329) (lf 96766150443016) (lf 136904298930329) (lf 136904298930329)) (node (lf 3162391) (lf 1071964475802632260) (lf 3162391) (lf 3162391))) (node (node (lf 35736342749209) (lf 7822338305145354944536) (lf 35736342749209) (lf 35736342749209)) (node (lf 46734412128323) (lf 9371927886321861476428) (lf 46734412128323) (lf 46734412128323)) (node (lf 1585320401457348640) (lf 7969903243938975268876) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3260743))) (node (node (node (lf 13221601413) (lf 10200743947) (lf 13221601413) (lf 13221601413)) (node (lf 12550774955) (lf 136352864600136) (lf 12550774955) (lf 12550774955)) (node (lf 14832738507) (lf 1103500666699710496) (lf 14832738507) (lf 14832738507)) (node (lf 17114718415) (lf 1507350) (lf 17114718415) (lf 17114718415))) (node (node (lf 1433759) (lf 116553870016523) (lf 1433759) (lf 1433759)) (node (lf 11879686289) (lf 1026943867054456872) (lf 11879686289) (lf 11879686289)) (node (lf 121510599237829) (lf 792708304429301768) (lf 121510599237829) (lf 121510599237829)) (node (lf 69826438225983) (lf 828753601907441700) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10330573015638421438472) (lf 1117019160485757030) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 140200686117039) (lf 1008922871206674484) (lf 140200686117039) (lf 140200686117039)) (node (lf 999920078253867162) (lf 108860778528776) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3244321) (lf 108864805060676) (lf 3244321) (lf 3244321))) (node (node (lf 1008894837821472912) (lf 9150611964845915668504) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 112713432342661) (lf 9371954915616207143002) (lf 112713432342661) (lf 112713432342661)) (node (lf 6913040483) (lf 7231844334202947633172) (lf 6913040483) (lf 6913040483)) (lf 3178841))) (node (node (node (lf 79791760533807327459983364) (lf 11543085067) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 97318390292621) (lf 125358956118106) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695947) (lf 1103500667102363686) (lf 1695947) (lf 1695947)) (node (lf 1007667) (lf 7969732114849716273178) (lf 1007667) (lf 1007667))) (node (node (lf 11879456905) (lf 1035922481355735084) (lf 11879456905) (lf 11879456905)) (node (lf 11363716796102272647188) (lf 9371810775139363586092) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14899937478) (lf 6272613635771236352008) (lf 14899937478) (lf 14899937478)) (node (lf 17249018049) (lf 828759099599880230) (lf 17249018049) (lf 17249018049))) (node (node (lf 1269787) (lf 139648178307096) (lf 1269787) (lf 1269787)) (node (lf 106115691389105) (lf 8265060181606887161914) (lf 106115691389105) (lf 106115691389105)) (node (lf 14832804045) (lf 6493974566855176880140) (lf 14832804045) (lf 14832804045)) (lf 3440941)) (node (node (lf 11476983971) (lf 11543150636) (lf 11476983971) (lf 11476983971)) (node (lf 12027628456416746422278) (lf 1103475376321282056) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 13134604257418382426148) (lf 96766955749396) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3539297)))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 1335429) (lf 1335429)) (node (lf 125355399856260) (lf 15435874356) (lf 125355399856260) (lf 125355399856260)) (node (lf 14564270279) (lf 738671711003901972) (lf 14564270279) (lf 14564270279)) (node (lf 130857387704486) (lf 999883785980035094) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 9887652990688889487364) (lf 14227767307) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7449468971) (lf 1116987273641295912) (lf 7449468971) (lf 7449468971)) (node (lf 1843401) (lf 13154295876) (lf 1843401) (lf 1843401)) (node (lf 8523817079) (lf 828752502127362080) (lf 8523817079) (lf 8523817079))) (node (node (lf 46732801122309) (lf 1035930177937129530) (lf 46732801122309) (lf 46732801122309)) (node (lf 11585104751532957909018) (lf 9371972904725949218860) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101272217) (lf 7453232278088559411208) (lf 15101272217) (lf 15101272217)) (node (lf 3195149) (lf 891813893100847152) (lf 3195149) (lf 3195149))) (node (node (lf 6375596059) (lf 1035911484024455192) (lf 6375596059) (lf 6375596059)) (node (lf 13624713411) (lf 9371900862525073948744) (lf 13624713411) (lf 13624713411)) (node (lf 17114587355) (lf 96766418878476) (lf 17114587355) (lf 17114587355)) (lf 3277119))) (node (node (node (lf 4630585349) (lf 3539325) (lf 4630585349) (lf 4630585349)) (node (lf 1333088032240467976) (lf 119859653066816) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 13758980291) (lf 134704670638102) (lf 13758980291) (lf 13758980291)) (node (lf 1957999) (lf 972870983906312214) (lf 1957999) (lf 1957999))) (node (node (lf 81605370723245044590002182) (lf 16644104312) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 35737416622125) (lf 918844280247222312) (lf 35737416622125) (lf 35737416622125)) (node (lf 1744981) (lf 7305541231908302716936) (lf 1744981) (lf 1744981)) (node (lf 1007725) (lf 12349341728) (lf 1007725) (lf 1007725))) (node (node (lf 1252017190627065862) (lf 1117009264881107028) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 105565801365676) (lf 1008916274136809524) (lf 105565801365676) (lf 105565801365676)) (node (lf 52232909840411) (lf 12349145096) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293463) (lf 972888582535184458) (lf 3293463) (lf 3293463))) (node (node (lf 53330676293649) (lf 9150503878454858579992) (lf 53330676293649) (lf 53330676293649)) (node (lf 55531042054213) (lf 9371972922318135263308) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101321433) (lf 122055186694156) (lf 15101321433) (lf 15101321433)) (lf 3162443))) (node (node (node (lf 7231862348606289805445) (lf 83571943833624) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1417261) (lf 123158993305676) (lf 1417261) (lf 1417261)) (node (lf 121509793849485) (lf 134702523777060) (lf 121509793849485) (lf 121509793849485)) (node (lf 17114718415) (lf 13153894422) (lf 17114718415) (lf 17114718415))) (node (node (lf 1187857) (lf 126452897726504) (lf 1187857) (lf 1187857)) (node (lf 3959857203) (lf 1144050653250650152) (lf 3959857203) (lf 3959857203)) (node (lf 9003002018649834406084) (lf 909801896485765128) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 14093884496544365527102) (lf 7453250307880231714852) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 101715094446217) (lf 94568200896536) (lf 101715094446217) (lf 101715094446217)) (node (lf 17114325179) (lf 1144030862041055284) (lf 17114325179) (lf 17114325179)) (node (lf 1810525) (lf 118756383326216) (lf 1810525) (lf 1810525)) (node (lf 3162407) (lf 122058944790596) (lf 3162407) (lf 3162407))) (node (node (lf 1008911880453030032) (lf 426024) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 125908377247941) (lf 9371972933313251541088) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876195) (lf 6493992585651732906004) (lf 1876195) (lf 1876195)) (lf 3490139))) (node (node (node (lf 110511187435657) (lf 1138740) (lf 110511187435657) (lf 110511187435657)) (node (lf 103915728511141) (lf 125359358771296) (lf 103915728511141) (lf 103915728511141)) (node (lf 13893198023) (lf 792727001160351786) (lf 13893198023) (lf 13893198023)) (node (lf 111830139851395718072385586) (lf 828755800259641370) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1450129) (lf 109960223064116) (lf 1450129) (lf 1450129)) (node (lf 12819308711) (lf 9371846803936382615596) (lf 12819308711) (lf 12819308711)) (node (lf 66526963769429) (lf 7231844327605877866504) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162371) (lf 104464745218086) (lf 3162371) (lf 3162371))) (node (node (lf 10404368998033136959498) (lf 918817891967893528) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 141300197744801) (lf 9371927876426256826426) (lf 141300197744801) (lf 141300197744801)) (node (lf 69825498701915) (lf 6272631652368769122316) (lf 69825498701915) (lf 69825498701915)) (lf 3178801)) (node (node (lf 15235113123) (lf 112161729380396) (lf 15235113123) (lf 15235113123)) (node (lf 13490512067) (lf 1103492968507588616) (lf 13490512067) (lf 13490512067)) (node (lf 125909316706469) (lf 104463537258516) (lf 125909316706469) (lf 125909316706469)) (lf 3457381)))) (node (node (node (node (lf 1597575) (lf 3449251) (lf 1597575) (lf 1597575)) (node (lf 25841275035683) (lf 109963645616186) (lf 25841275035683) (lf 25841275035683)) (node (lf 13490495625) (lf 134702523645972) (lf 13490495625) (lf 13490495625)) (node (lf 16040878251) (lf 972865486348091414) (lf 16040878251) (lf 16040878251))) (node (node (lf 95117487743109) (lf 14630469643) (lf 95117487743109) (lf 95117487743109)) (node (lf 91277957943850287122169894) (lf 116553870114856) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1008919579920498832) (lf 16443326538) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 2039929) (lf 8781388857392947822624) (lf 2039929) (lf 2039929))) (node (node (lf 117108257235091) (lf 918839886428602432) (lf 117108257235091) (lf 117108257235091)) (node (lf 103916399648939) (lf 981886979388424244) (lf 103916399648939) (lf 103916399648939)) (node (lf 123709622493385) (lf 7453250292487068925960) (lf 123709622493385) (lf 123709622493385)) (node (lf 3162383) (lf 107763951239216) (lf 3162383) (lf 3162383))) (node (node (lf 10805829787) (lf 7527109335172172431384) (lf 10805829787) (lf 10805829787)) (node (lf 14161600707) (lf 9371954905720602493000) (lf 14161600707) (lf 14161600707)) (node (lf 9371954918371161129118) (lf 972878683977744396) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3408193))) (node (node (node (lf 4630683653) (lf 3441023) (lf 4630683653) (lf 4630683653)) (node (lf 32438747488291) (lf 136352327729216) (lf 32438747488291) (lf 32438747488291)) (node (lf 8043708269824413548682) (lf 134702523695130) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1648386740299874350) (lf 909823886718533654) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 1433745) (lf 17046683659) (lf 1433745) (lf 1433745)) (node (lf 91880723694654925561987088) (lf 954875276826345512) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 51133264076821) (lf 76974940848136) (lf 51133264076821) (lf 51133264076821)) (node (lf 2105589) (lf 8191237162221244547104) (lf 2105589) (lf 2105589))) (node (node (lf 48929945346069) (lf 1026940568519524363) (lf 48929945346069) (lf 48929945346069)) (node (lf 69823350956079) (lf 1144024264971190324) (lf 69823350956079) (lf 69823350956079)) (node (lf 104576584816600607743361050) (lf 104462731952136) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3522841) (lf 14899675230) (lf 3522841) (lf 3522841))) (node (node (lf 106113677910169) (lf 8486457120597125791768) (lf 106113677910169) (lf 106113677910169)) (node (lf 97926681115943860034904068) (lf 8412724220483030745172) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 141302345490593) (lf 972858889278242836) (lf 141302345490593) (lf 141302345490593)) (lf 3457357))) (node (node (node (lf 319495) (lf 1026904286984699928) (lf 319495) (lf 319495)) (node (lf 26941055082509) (lf 139651667968076) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793800333) (lf 1103503965503078436) (lf 121509793800333) (lf 121509793800333)) (node (lf 2105521) (lf 14496235542) (lf 2105521) (lf 2105521))) (node (node (lf 2214731785) (lf 837764092583575563) (lf 2214731785) (lf 2214731785)) (node (lf 1532083) (lf 1008900880973856812) (lf 1532083) (lf 1532083)) (node (lf 9003002018649834291348) (lf 6272586614173472079880) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 140754602934462) (lf 96768029491236) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 119307817394313) (lf 109961363914776) (lf 119307817394313) (lf 119307817394313)) (node (lf 1581121) (lf 1026943867054456884) (lf 1581121) (lf 1581121)) (node (lf 6510321749) (lf 101164465176588) (lf 6510321749) (lf 6510321749)) (node (lf 3457321) (lf 118760544075846) (lf 3457321) (lf 3457321))) (node (node (lf 6644080675) (lf 13690830888) (lf 6644080675) (lf 6644080675)) (node (lf 8412670172896167502018) (lf 9372063007504822370404) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15504007363) (lf 90169885884436) (lf 15504007363) (lf 15504007363)) (lf 3277151))) (node (node (node (lf 900803497552822404) (lf 12885426187) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 846773498580123812) (lf 126459138850916) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 16040714439) (lf 909823890007081008) (lf 16040714439) (lf 16040714439)) (node (lf 1859795) (lf 7453277323980437848090) (lf 1859795) (lf 1859795))) (node (node (lf 3422724115) (lf 123154362794036) (lf 3422724115) (lf 3422724115)) (node (lf 12349489318) (lf 9150503889449974857772) (lf 12349489318) (lf 12349489318)) (node (lf 66526426865689) (lf 87970057289736) (lf 66526426865689) (lf 66526426865689)) (node (lf 3260675) (lf 8191327237512327004198) (lf 3260675) (lf 3260675))) (node (node (lf 837756402512576650) (lf 7379472332187444281368) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 141300197695665) (lf 8412634137495366893632) (lf 141300197695665) (lf 141300197695665)) (node (lf 12913153249393756454942) (lf 7969732107153134878732) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3375413)) (node (node (lf 55528894275619) (lf 125355869110316) (lf 55528894275619) (lf 55528894275619)) (node (lf 15503777987) (lf 1103472078054785036) (lf 15503777987) (lf 15503777987)) (node (lf 134155788124324) (lf 108861583835156) (lf 134155788124324) (lf 134155788124324)) (lf 3457383))))) (node (node (node (node (node (lf 155659) (lf 3309935) (lf 155659) (lf 155659)) (node (lf 55528894275589) (lf 12885426228) (lf 55528894275589) (lf 55528894275589)) (node (lf 40136939708425) (lf 1103500665357533196) (lf 40136939708425) (lf 40136939708425)) (node (lf 13208364209366475784230) (lf 720660604922314774) (lf 13208364209366475784230) (lf 13208364209366475784230))) (node (node (lf 352267) (lf 13422911560) (lf 352267) (lf 352267)) (node (lf 1433647) (lf 139654620758136) (lf 1433647) (lf 1433647)) (node (lf 1695945) (lf 134704671424600) (lf 1695945) (lf 1695945)) (node (lf 991349) (lf 7969849208440028119066) (lf 991349) (lf 991349))) (node (node (lf 14161191059) (lf 139646432870411) (lf 14161191059) (lf 14161191059)) (node (lf 16711622809) (lf 9371900847131911159852) (lf 16711622809) (lf 16711622809)) (node (lf 12691792317210304249880) (lf 7969732104954111623176) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3383707) (lf 96768432144426) (lf 3383707) (lf 3383707))) (node (node (lf 1302559) (lf 837753097467363352) (lf 1302559) (lf 1302559)) (node (lf 9445602264933595480224) (lf 9150611986836148224064) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 123710025195679) (lf 91268860657676) (lf 123710025195679) (lf 123710025195679)) (lf 3522869))) (node (node (node (lf 1597587) (lf 3219847) (lf 1597587) (lf 1597587)) (node (lf 15503581351) (lf 125356808634426) (lf 15503581351) (lf 15503581351)) (node (lf 99739700883462732043010058) (lf 90168208162838) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15973564586) (lf 999889283538255894) (lf 15973564586) (lf 15973564586))) (node (node (lf 7527046280383705464964) (lf 15033524320) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11745452199) (lf 918836583665713192) (lf 11745452199) (lf 11745452199)) (node (lf 14295916739) (lf 5682227753418909384712) (lf 14295916739) (lf 14295916739)) (node (lf 140754200461528) (lf 7969786161343779700768) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 954846693886673028) (lf 1035940073541779532) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 855787295844221098) (lf 918839882200645684) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 136903762026649) (lf 7305703361494888349704) (lf 136903762026649) (lf 136903762026649)) (node (lf 3178773) (lf 12752191550) (lf 3178773) (lf 3178773))) (node (node (lf 14966841503) (lf 8486403077401597247512) (lf 14966841503) (lf 14966841503)) (node (lf 1613893) (lf 8412670172889455689804) (lf 1613893) (lf 1613893)) (node (lf 53332555800609) (lf 107761535320076) (lf 53332555800609) (lf 53332555800609)) (lf 3195205))) (node (node (node (lf 13221568645) (lf 123154362793995) (lf 13221568645) (lf 13221568645)) (node (lf 11745468587) (lf 123158724870216) (lf 11745468587) (lf 11745468587)) (node (lf 12249124504285601153036) (lf 1103472079396962336) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1958063) (lf 108863999754262) (lf 1958063) (lf 1958063))) (node (node (lf 1302663) (lf 102263641554984) (lf 1302663) (lf 1302663)) (node (lf 12953460911) (lf 1117009263874179112) (lf 12953460911) (lf 12953460911)) (node (lf 102762974708232082422267924) (lf 81372987424776) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1810621) (lf 7969903254934091546656) (lf 1810621) (lf 1810621))) (node (node (lf 48930482233365) (lf 1144037459110920203) (lf 48930482233365) (lf 48930482233365)) (node (lf 12953575599) (lf 1035940071326974004) (lf 12953575599) (lf 12953575599)) (node (lf 122610245066955) (lf 107761266884616) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293467) (lf 8191327250706466537534) (lf 3293467) (lf 3293467))) (node (node (lf 123708011454617) (lf 8486511163792654336024) (lf 123708011454617) (lf 123708011454617)) (node (lf 125908377182403) (lf 9371981933915436531796) (lf 125908377182403) (lf 125908377182403)) (node (lf 17248821409) (lf 84672327663636) (lf 17248821409) (lf 17248821409)) (lf 3473749))) (node (node (node (lf 1122313) (lf 327691) (lf 1122313) (lf 1122313)) (node (lf 11068532859376786243596) (lf 136353669906516) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6375989319) (lf 792724802137096230) (lf 6375989319) (lf 6375989319)) (node (lf 974899) (lf 7969714100451206758426) (lf 974899) (lf 974899))) (node (node (lf 11879456909) (lf 981879282806915083) (lf 11879456909) (lf 11879456909)) (node (lf 29140480991253) (lf 8043618180232095678508) (lf 29140480991253) (lf 29140480991253)) (node (lf 122060287918278) (lf 84671522357256) (lf 122060287918278) (lf 122060287918278)) (node (lf 17249067201) (lf 7969903257133114802212) (lf 17249067201) (lf 17249067201))) (node (node (lf 972878685320454292) (lf 125354526933016) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 106115691421881) (lf 9371846811632964010042) (lf 106115691421881) (lf 106115691421881)) (node (lf 14832853197) (lf 6272586616372495335436) (lf 14832853197) (lf 14832853197)) (node (lf 3260715) (lf 130856380121176) (lf 3260715) (lf 3260715))) (node (node (lf 11476967587) (lf 15435874344) (lf 11476967587) (lf 11476967587)) (node (lf 8412670172896167501956) (lf 1103469878763061256) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 59930162520101) (lf 7969759133148945661972) (lf 59930162520101) (lf 59930162520101)) (lf 3440993)))) (node (node (node (node (lf 1106053) (lf 3391859) (lf 1106053) (lf 1106053)) (node (lf 125905692565637) (lf 14630469684) (lf 125905692565637) (lf 125905692565637)) (node (lf 13490512069) (lf 1103469879568367636) (lf 13490512069) (lf 13490512069)) (node (lf 127008828350631) (lf 855768595756695574) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1400971) (lf 13691347020) (lf 1400971) (lf 1400971)) (node (lf 7449485359) (lf 954857684640038952) (lf 7449485359) (lf 7449485359)) (node (lf 1843405) (lf 16443228222) (lf 1843405) (lf 1843405)) (node (lf 2040053) (lf 8191327230915257237530) (lf 2040053) (lf 2040053))) (node (node (lf 1220629) (lf 954865381221548043) (lf 1220629) (lf 1220629)) (node (lf 34638576115739) (lf 9150593961442522431532) (lf 34638576115739) (lf 34638576115739)) (node (lf 14564368537) (lf 7010510420318724866056) (lf 14564368537) (lf 14564368537)) (node (lf 3260681) (lf 7969903260431649685546) (lf 3260681) (lf 3260681))) (node (node (lf 6375612447) (lf 981868287690702872) (lf 6375612447) (lf 6375612447)) (node (lf 5033730115) (lf 8265096218100487585864) (lf 5033730115) (lf 5033730115)) (node (lf 140202833862863) (lf 93467883945996) (lf 140202833862863) (lf 140202833862863)) (lf 3506491))) (node (node (node (lf 872488965) (lf 3441021) (lf 872488965) (lf 872488965)) (node (lf 26940786663433) (lf 109964048269376) (lf 26940786663433) (lf 26940786663433)) (node (lf 120410416455883) (lf 16443179030) (lf 120410416455883) (lf 120410416455883)) (node (lf 7315693613) (lf 891803990382395414) (lf 7315693613) (lf 7315693613))) (node (node (lf 253963) (lf 15436144742) (lf 253963) (lf 253963)) (node (lf 16040452263) (lf 954868679756480552) (lf 16040452263) (lf 16040452263)) (node (lf 1728659) (lf 6493884492663606050824) (lf 1728659) (lf 1728659)) (node (lf 1040507) (lf 909828290536620064) (lf 1040507) (lf 1040507))) (node (node (lf 10256524826167014998022) (lf 1026937272333533268) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12953559227) (lf 1026926274868150324) (lf 12953559227) (lf 12953559227)) (node (lf 9150593986187708924056) (lf 891813890416492552) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 3211543) (lf 999907981276201030) (lf 3211543) (lf 3211543))) (node (node (lf 53330676293663) (lf 8043699234030272217112) (lf 53330676293663) (lf 53330676293663)) (node (lf 55531042021443) (lf 8412724216084984234060) (lf 55531042021443) (lf 55531042021443)) (node (lf 1585320401457315872) (lf 8191327223218675843084) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3342663))) (node (node (node (lf 11074183301) (lf 10201686040) (lf 11074183301) (lf 11074183301)) (node (lf 12550791339) (lf 139651399532616) (lf 12550791339) (lf 12550791339)) (node (lf 13758980237) (lf 16442982432) (lf 13758980237) (lf 13758980237)) (node (lf 17114718383) (lf 972881979022753814) (lf 17114718383) (lf 17114718383))) (node (node (lf 1695903) (lf 119852807553035) (lf 1695903) (lf 1695903)) (node (lf 12953460881) (lf 1117015860944044072) (lf 12953460881) (lf 12953460881)) (node (lf 121510599237781) (lf 101164196741128) (lf 121510599237781) (lf 121510599237781)) (node (lf 14093884496544902529118) (lf 7305658340891777351716) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 88520954912905) (lf 1144040758250029158) (lf 88520954912905) (lf 88520954912905)) (node (lf 140200686117023) (lf 1026937269984591924) (lf 140200686117023) (lf 140200686117023)) (node (lf 999920078253801626) (lf 7969903241739952013320) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3277089) (lf 111063828348996) (lf 3277089) (lf 3277089))) (node (node (lf 1008911880453079192) (lf 9371981900930087698456) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 125908377215173) (lf 9371972930014716657754) (lf 125908377215173) (lf 125908377215173)) (node (lf 6913024035) (lf 7969714097152671875092) (lf 6913024035) (lf 6913024035)) (lf 3359067))) (node (node (node (lf 79791760605864921497911300) (lf 425991) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 103915460059301) (lf 126458467762266) (lf 103915460059301) (lf 103915460059301)) (node (lf 1695943) (lf 16443031590) (lf 1695943) (lf 1695943)) (node (lf 811091) (lf 6272640667264605274138) (lf 811091) (lf 811091))) (node (node (lf 1187977) (lf 1144008871808172043) (lf 1187977) (lf 1187977)) (node (lf 1387172460461588500) (lf 7822320301741961707564) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14899888326) (lf 6493974564656153624584) (lf 14899888326) (lf 14899888326)) (node (lf 2105569) (lf 7305703377987562766374) (lf 2105569) (lf 2105569))) (node (node (lf 50031738740763) (lf 774702701744554008) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691389089) (lf 8412634134196832010298) (lf 106115691389089) (lf 106115691389089)) (node (lf 1008927827197329612) (lf 828750301761896460) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3457325)) (node (node (lf 12013854883) (lf 102266124582956) (lf 12013854883) (lf 12013854883)) (node (lf 98531217785703672605851654) (lf 134702523547656) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13134604253569890156580) (lf 891813891221798932) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3162467)))) (node (node (node (node (lf 1597573) (lf 3375481) (lf 1597573) (lf 1597573)) (node (lf 1026915284114751620) (lf 16643981364) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13490512009) (lf 1103473178103300116) (lf 13490512009) (lf 13490512009)) (node (lf 127008761233574) (lf 101165807435798) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 9887797105876965343236) (lf 14228217940) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 4228243495) (lf 1144008871808172072) (lf 4228243495) (lf 4228243495)) (node (lf 15101141137) (lf 16443277380) (lf 15101141137) (lf 15101141137)) (node (lf 8121147495) (lf 7231862355198526914592) (lf 8121147495) (lf 8121147495))) (node (node (lf 10182836929063844724740) (lf 1116994971229945914) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11585104751532957843482) (lf 9371981911925203976236) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16711885001) (lf 91268592222216) (lf 16711885001) (lf 16711885001)) (node (lf 3244301) (lf 12349472816) (lf 3244301) (lf 3244301))) (node (node (lf 4228112407) (lf 1116976278525083672) (lf 4228112407) (lf 4228112407)) (node (lf 14161584323) (lf 9371927884122838220872) (lf 14161584323) (lf 14161584323)) (node (lf 14967070879) (lf 882806691430170636) (lf 14967070879) (lf 14967070879)) (lf 3326271))) (node (node (node (lf 1409392645) (lf 3359103) (lf 1409392645) (lf 1409392645)) (node (lf 1333091880732508168) (lf 123158187999296) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 14698520779) (lf 134705073340438) (lf 14698520779) (lf 14698520779)) (node (lf 69826438291535) (lf 101166881308694) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1187979) (lf 16643981323) (lf 1187979) (lf 1187979)) (node (lf 35737416622121) (lf 954873077803057192) (lf 35737416622121) (lf 35737416622121)) (node (lf 48933972369429) (lf 7453115184498247565320) (lf 48933972369429) (lf 48933972369429)) (node (lf 1007709) (lf 7231979448788838760480) (lf 1007709) (lf 1007709))) (node (node (lf 1253401) (lf 1144030862041055243) (lf 1253401) (lf 1253401)) (node (lf 1564735) (lf 1026930672914726964) (lf 1564735) (lf 1564735)) (node (lf 104576584825608357357961290) (lf 1071957875511640072) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3326231) (lf 13557497930) (lf 3326231) (lf 3326231))) (node (node (lf 10625612834976808763408) (lf 9371864807339775852568) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 55531042086981) (lf 9371981929517390020684) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025179297) (lf 101165002047508) (lf 123710025179297) (lf 123710025179297)) (lf 3195211))) (node (node (node (lf 1105927) (lf 954846692946640920) (lf 1105927) (lf 1105927)) (node (lf 26941055131685) (lf 125358016593996) (lf 26941055131685) (lf 26941055131685)) (node (lf 14832738501) (lf 1103486373316771876) (lf 14832738501) (lf 14832738501)) (node (lf 17114718383) (lf 13288128534) (lf 17114718383) (lf 17114718383))) (node (node (lf 1140957193) (lf 136348502523944) (lf 1140957193) (lf 1140957193)) (node (lf 3557187619) (lf 900814488306352172) (lf 3557187619) (lf 3557187619)) (node (lf 9003002018649834406036) (lf 972852292208476168) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 140203773386943) (lf 93469494558756) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 119307280490633) (lf 10200973336) (lf 119307280490633) (lf 119307280490633)) (node (lf 17114325167) (lf 1008926169741606964) (lf 17114325167) (lf 17114325167)) (node (lf 6510321755) (lf 122054918258696) (lf 6510321755) (lf 6510321755)) (node (lf 3227943) (lf 130855037943876) (lf 3227943) (lf 3227943))) (node (node (lf 1335331) (lf 12482723880) (lf 1335331) (lf 1335331)) (node (lf 117111747289221) (lf 9371981940512506298464) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369789635) (lf 7010501419716539875348) (lf 15369789635) (lf 15369789635)) (lf 3539291))) (node (node (node (lf 684626317392527492) (lf 12483354682) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 97318390243469) (lf 126458870415456) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972619) (lf 1103500667370799146) (lf 14966972619) (lf 14966972619)) (node (lf 2007267) (lf 7453250302382673575962) (lf 2007267) (lf 2007267))) (node (node (lf 1204243) (lf 116553870114827) (lf 1204243) (lf 1204243)) (node (lf 12819259559) (lf 7822338316140471222316) (lf 12819259559) (lf 12819259559)) (node (lf 53332287332377) (lf 7305631303900850290696) (lf 53332287332377) (lf 53332287332377)) (node (lf 3195139) (lf 107763280150566) (lf 3195139) (lf 3195139))) (node (node (lf 120407194820755) (lf 954846689523728408) (lf 120407194820755) (lf 120407194820755)) (node (lf 106115557171377) (lf 9150611983537613340730) (lf 106115557171377) (lf 106115557171377)) (node (lf 69825498701903) (lf 828752500785184780) (lf 69825498701903) (lf 69825498701903)) (lf 3211569)) (node (node (lf 8338730055520019054755) (lf 116559775957036) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13893181639) (lf 1103500665089097736) (lf 13893181639) (lf 13893181639)) (node (lf 134155788370116) (lf 7969876226739257507860) (lf 134155788370116) (lf 134155788370116)) (lf 3506533)))) (node (node (node (node (lf 1204363) (lf 3473785) (lf 1204363) (lf 1204363)) (node (lf 10846892702916925472774) (lf 112162668904506) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 119310502109321) (lf 1103486372243030036) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040681643) (lf 999887084514967574) (lf 16040681643) (lf 16040681643))) (node (node (lf 112711552868493) (lf 14630871130) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879702699) (lf 123151745187880) (lf 11879702699) (lf 11879702699)) (node (lf 1728595) (lf 16443441240) (lf 1728595) (lf 1728595)) (node (lf 1693419988264583256) (lf 7969741125347505913888) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 117108257235077) (lf 1008911878707740736) (lf 117108257235077) (lf 117108257235077)) (node (lf 103916399583387) (lf 1008908577555300404) (lf 103916399583387) (lf 103916399583387)) (node (lf 136904298930389) (lf 7969759126551875895304) (lf 136904298930389) (lf 136904298930389)) (node (lf 3211535) (lf 108863462883376) (lf 3211535) (lf 3211535))) (node (node (lf 12819112095) (lf 7822257240352062128152) (lf 12819112095) (lf 12819112095)) (node (lf 15235342531) (lf 9150611991234194735176) (lf 15235342531) (lf 15235342531)) (node (lf 1843297) (lf 12349177868) (lf 1843297) (lf 1843297)) (lf 3440961))) (node (node (node (lf 4630814725) (lf 3539327) (lf 4630814725) (lf 4630814725)) (node (lf 90067113590792198824411146) (lf 139650862661696) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1679437) (lf 909811795379175450) (lf 1679437) (lf 1679437)) (node (lf 13503584176538181550126) (lf 972874282441244694) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1695889) (lf 94560953106443) (lf 1695889) (lf 1695889)) (node (lf 11215841098488869093392) (lf 1026932871938015272) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48933972254741) (lf 5903624711100845686792) (lf 48933972254741) (lf 48933972254741)) (node (lf 2105565) (lf 107762877497376) (lf 2105565) (lf 2105565))) (node (node (lf 18143619768329) (lf 1144034161180262490) (lf 18143619768329) (lf 18143619768329)) (node (lf 69823350956063) (lf 954875276826345524) (lf 69823350956063) (lf 69823350956063)) (node (lf 104576584825607806998102042) (lf 7305793433487435923464) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3162395) (lf 15973417070) (lf 3162395) (lf 3162395))) (node (node (lf 123705863954585) (lf 9150539907251877609496) (lf 123705863954585) (lf 123705863954585)) (node (lf 117111478853827) (lf 9150593983432754987092) (lf 117111478853827) (lf 117111478853827)) (node (lf 15101305049) (lf 999880487445118996) (lf 15101305049) (lf 15101305049)) (lf 3490125))) (node (node (node (lf 581639) (lf 1035911486239457304) (lf 581639) (lf 581639)) (node (lf 59926672416781) (lf 119860995244116) (lf 59926672416781) (lf 59926672416781)) (node (lf 990904631520952460) (lf 16443015204) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17181819056) (lf 14898937878) (lf 17181819056) (lf 17181819056))) (node (node (lf 3288473609) (lf 837764098019508268) (lf 3288473609) (lf 3288473609)) (node (lf 1466531) (lf 1116987273641361452) (lf 1466531) (lf 1466531)) (node (lf 14967054547) (lf 828747002958528520) (lf 14967054547) (lf 14967054547)) (node (lf 140203706269886) (lf 882806693040783396) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 119309428072601) (lf 112160387203096) (lf 119309428072601) (lf 119309428072601)) (node (lf 35738356162593) (lf 1117015860944044084) (lf 35738356162593) (lf 35738356162593)) (node (lf 6510321741) (lf 891789696731103244) (lf 6510321741) (lf 6510321741)) (node (lf 3522857) (lf 122059079008326) (lf 3522857) (lf 3522857))) (node (node (lf 2886000675) (lf 14227767336) (lf 2886000675) (lf 2886000675)) (node (lf 7822338331541218279556) (lf 2007163) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15504007331) (lf 8781388850795878055956) (lf 15504007331) (lf 15504007331)) (lf 3318163))) (node (node (node (lf 900803498022609030) (lf 12886040640) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 792728653582860428) (lf 136354743648356) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040845519) (lf 1103500667773452336) (lf 16040845519) (lf 16040845519)) (node (lf 1859763) (lf 7969786158045244817434) (lf 1859763) (lf 1859763))) (node (node (lf 5570207763) (lf 123154631229492) (lf 5570207763) (lf 5570207763)) (node (lf 12752191654) (lf 9371864818334892130348) (lf 12752191654) (lf 12752191654)) (node (lf 66526963769417) (lf 6493992579054663139336) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293443) (lf 118758396592166) (lf 3293443) (lf 3293443))) (node (node (lf 981871590588432522) (lf 7822194189957278826520) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 141300197695649) (lf 8486421113790339317824) (lf 141300197695649) (lf 141300197695649)) (node (lf 12913288357382577569822) (lf 90169349013516) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3391797)) (node (node (lf 29140078370853) (lf 126455380754476) (lf 29140078370853) (lf 29140078370853)) (node (lf 15503843527) (lf 1103475376589717516) (lf 15503843527) (lf 15503843527)) (node (lf 1892455) (lf 111060607123476) (lf 1892455) (lf 1892455)) (lf 3195245))))) (node (node (node (node (node (lf 286739) (lf 3342703) (lf 286739) (lf 286739)) (node (lf 88255274378863047984037892) (lf 13422362676) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933166964745) (lf 16442818572) (lf 48933166964745) (lf 48933166964745)) (node (lf 13208400242012120989734) (lf 765696601867108374) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 614411) (lf 13690830855) (lf 614411) (lf 614411)) (node (lf 3288719403) (lf 94561490010152) (lf 3288719403) (lf 3288719403)) (node (lf 1843407) (lf 2007224) (lf 1843407) (lf 1843407)) (node (lf 958565) (lf 8191210137324945391642) (lf 958565) (lf 958565))) (node (node (lf 12013756563) (lf 139647305891892) (lf 12013756563) (lf 12013756563)) (node (lf 136902151184537) (lf 8412697176895033917484) (lf 136902151184537) (lf 136902151184537)) (node (lf 15101272277) (lf 90169080578056) (lf 15101272277) (lf 15101272277)) (node (lf 3178761) (lf 999900283755282474) (lf 3178761) (lf 3178761))) (node (node (lf 2214846491) (lf 900803493190074392) (lf 2214846491) (lf 2214846491)) (node (lf 9445602264933327044768) (lf 9372062987713613070400) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15101321423) (lf 828755799320117260) (lf 15101321423) (lf 15101321423)) (lf 3359035))) (node (node (node (lf 1597603) (lf 3375485) (lf 1597603) (lf 1597603)) (node (lf 1035923583015338118) (lf 126456320278586) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12175202411205714526218) (lf 93466743095318) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 15168258218) (lf 11006148630) (lf 15168258218) (lf 15168258218))) (node (node (lf 253969) (lf 15301640199) (lf 253969) (lf 253969)) (node (lf 12819226795) (lf 954865381221548072) (lf 12819226795) (lf 12819226795)) (node (lf 14295916691) (lf 5903588682303826657288) (lf 14295916691) (lf 14295916691)) (node (lf 140754200461496) (lf 96767761055776) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 116558232961156) (lf 1117004866834595916) (lf 116558232961156) (lf 116558232961156)) (node (lf 855787295844221082) (lf 954868679756480564) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 136904298930377) (lf 7453277314084833198088) (lf 136904298930377) (lf 136904298930377)) (node (lf 3195157) (lf 999906881764573252) (lf 3195157) (lf 3195157))) (node (node (lf 999903581619609754) (lf 9150485864056349065240) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 46734143692867) (lf 9150539935839179931724) (lf 46734143692867) (lf 46734143692867)) (node (lf 1585320401457348696) (lf 8781532961585907662860) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3211591))) (node (node (node (lf 10000375941) (lf 10200743943) (lf 10000375941) (lf 10000375941)) (node (lf 102815948431523) (lf 125357748158536) (lf 102815948431523) (lf 102815948431523)) (node (lf 100344827939107644646129676) (lf 134702523744288) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 17114718439) (lf 118759604551702) (lf 17114718439) (lf 17114718439))) (node (node (lf 1433735) (lf 102258474024971) (lf 1433735) (lf 1433735)) (node (lf 106114751766673) (lf 1144030862041055272) (lf 106114751766673) (lf 106114751766673)) (node (lf 102762974726246480931749908) (lf 693629111150755848) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 140753864720572) (lf 118757993938976) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 48929945329673) (lf 1035953267681312868) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953575583) (lf 1144026463994478644) (lf 12953575583) (lf 12953575583)) (node (lf 122610245001371) (lf 7453376393276635529224) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178785) (lf 118760007204926) (lf 3178785) (lf 3178785))) (node (node (lf 123708011454609) (lf 9150593950447406153752) (lf 123708011454609) (lf 123708011454609)) (node (lf 117111747322053) (lf 9372062998708729348180) (lf 117111747322053) (lf 117111747322053)) (node (lf 9445746397716005191840) (lf 6051252713483388846100) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3490133))) (node (node (node (lf 40134926082057) (lf 1138728) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318390292645) (lf 139652204838996) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731143) (lf 134702523793446) (lf 7449731143) (lf 7449731143)) (node (lf 1007715) (lf 8191075029336124031002) (lf 1007715) (lf 1007715))) (node (node (lf 1187981) (lf 1008900880973791243) (lf 1187981) (lf 1187981)) (node (lf 1387172460461703204) (lf 8412553061706957799468) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14899937490) (lf 6051252706886319079432) (lf 14899937490) (lf 14899937490)) (node (lf 2105593) (lf 8191327236412815376420) (lf 2105593) (lf 2105593))) (node (node (lf 972878684850651272) (lf 126454038577176) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 106115691421873) (lf 7822338323837052616762) (lf 106115691421873) (lf 106115691421873)) (node (lf 15101305045) (lf 7453178237092054122508) (lf 15101305045) (lf 15101305045)) (node (lf 3309867) (lf 130856782774366) (lf 3309867) (lf 3309867))) (node (node (lf 12013838499) (lf 16643981352) (lf 12013838499) (lf 12013838499)) (node (lf 56629748359235) (lf 1103472077786349576) (lf 56629748359235) (lf 56629748359235)) (node (lf 59930162274341) (lf 93468420816916) (lf 59930162274341) (lf 59930162274341)) (lf 3490145)))) (node (node (node (node (lf 1138821) (lf 3506547) (lf 1138821) (lf 1138821)) (node (lf 94569074278532) (lf 15033172020) (lf 94569074278532) (lf 94569074278532)) (node (lf 119310502125765) (lf 720657312494387220) (lf 119310502125765) (lf 119310502125765)) (node (lf 131407143297191) (lf 909811792090447894) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1663115) (lf 14227767303) (lf 1663115) (lf 1663115)) (node (lf 3154468903) (lf 1008900880973791272) (lf 3154468903) (lf 3154468903)) (node (lf 15101173905) (lf 1071961173174108222) (lf 15101173905) (lf 15101173905)) (node (lf 2007269) (lf 118757591285786) (lf 2007269) (lf 2007269))) (node (node (lf 46732801122323) (lf 981886979388424203) (lf 46732801122323) (lf 46732801122323)) (node (lf 34638576050203) (lf 9371954890327439704108) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101272265) (lf 7231871349203642138632) (lf 15101272265) (lf 15101272265)) (node (lf 3293449) (lf 8191327239711350259754) (lf 3293449) (lf 3293449))) (node (node (lf 2080595991) (lf 1008889885857579032) (lf 2080595991) (lf 2080595991)) (node (lf 5033746499) (lf 8412670170690432434248) (lf 5033746499) (lf 5033746499)) (node (lf 140202833862815) (lf 828759097855049740) (lf 140202833862815) (lf 140202833862815)) (lf 3522875))) (node (node (node (lf 1409359877) (lf 3473789) (lf 1409359877) (lf 1409359877)) (node (lf 26940786647049) (lf 112163071557696) (lf 26940786647049) (lf 26940786647049)) (node (lf 13893214411) (lf 134702925594646) (lf 13893214411) (lf 13893214411)) (node (lf 7315497005) (lf 11140382742) (lf 7315497005) (lf 7315497005))) (node (node (lf 385055) (lf 15435874315) (lf 385055) (lf 385055)) (node (lf 16040583343) (lf 1035933474257109032) (lf 16040583343) (lf 16040583343)) (node (lf 14698569923) (lf 828739306377019400) (lf 14698569923) (lf 14698569923)) (node (lf 1007707) (lf 972878685319921696) (lf 1007707) (lf 1007707))) (node (node (lf 1252013892092182534) (lf 1026937269984591883) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 12685107373) (lf 918844280247222324) (lf 12685107373) (lf 12685107373)) (node (lf 1794139) (lf 972878683709308936) (lf 1794139) (lf 1794139)) (node (lf 3227927) (lf 13289062470) (lf 3227927) (lf 3227927))) (node (node (lf 35736342700049) (lf 8265060162915189489688) (lf 35736342700049) (lf 35736342700049)) (node (lf 46734412161093) (lf 9371954907919625748556) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401323098144) (lf 118756651761676) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3424585))) (node (node (node (lf 13221666949) (lf 774702707851493400) (lf 13221666949) (lf 13221666949)) (node (lf 12550758563) (lf 116561923440716) (lf 12550758563) (lf 12550758563)) (node (lf 121509793849541) (lf 1103475378200330276) (lf 121509793849541) (lf 121509793849541)) (node (lf 17114718439) (lf 999903577189629974) (lf 17114718439) (lf 17114718439))) (node (node (lf 1695919) (lf 123154362794024) (lf 1695919) (lf 1695919)) (node (lf 864788446912544912) (lf 1117018059967332392) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 119311307415701) (lf 882780298318888968) (lf 119311307415701) (lf 119311307415701)) (node (lf 14093884496544902529086) (lf 91270471270436) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 101715631349909) (lf 1144040758518464614) (lf 101715631349909) (lf 101715631349909)) (node (lf 12819325103) (lf 1035944469373550644) (lf 12819325103) (lf 12819325103)) (node (lf 990912328639266970) (lf 111059801817096) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3195173) (lf 8191327254005001420868) (lf 3195173) (lf 3195173))) (node (node (lf 1008911880453079184) (lf 9372062965723380514840) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 117111478853765) (lf 9371981937213971415130) (lf 117111478853765) (lf 117111478853765)) (node (lf 13060754226330580041762) (lf 87970862596116) (lf 13060754226330580041762) (lf 13060754226330580041762)) (lf 3391835))) (node (node (node (lf 84122371432581) (lf 1105972) (lf 84122371432581) (lf 84122371432581)) (node (lf 95119232770189) (lf 136354072559706) (lf 95119232770189) (lf 95119232770189)) (node (lf 1827023) (lf 1071947979034574886) (lf 1827023) (lf 1827023)) (node (lf 811059) (lf 7969741122048971030554) (lf 811059) (lf 811059))) (node (node (lf 11879587985) (lf 102258474123275) (lf 11879587985) (lf 11879587985)) (node (lf 12819308723) (lf 8265042159511796252716) (lf 12819308723) (lf 12819308723)) (node (lf 1777753) (lf 828750301493461000) (lf 1777753) (lf 1777753)) (node (lf 2105537) (lf 96768163708966) (lf 2105537) (lf 2105537))) (node (node (lf 50031738707987) (lf 83566373699608) (lf 50031738707987) (lf 50031738707987)) (node (lf 141300197744825) (lf 9371864826031473524794) (lf 141300197744825) (lf 141300197744825)) (node (lf 1826911) (lf 7969714092754625363980) (lf 1826911) (lf 1826911)) (lf 3522861)) (node (node (lf 15235080355) (lf 105564659515436) (lf 15235080355) (lf 15235080355)) (node (lf 12027736546106405347334) (lf 1103489669972656136) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 107598678076771388835266596) (lf 972878684514615316) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3391845)))) (node (node (node (node (lf 1204359) (lf 3408249) (lf 1204359) (lf 1204359)) (node (lf 125355869642884) (lf 17046683700) (lf 125355869642884) (lf 125355869642884)) (node (lf 119310502125705) (lf 1103475377126588436) (lf 119310502125705) (lf 119310502125705)) (node (lf 130857387475110) (lf 855771894291628054) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 81000834017446539126980612) (lf 14630469639) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449468967) (lf 105557411659816) (lf 7449468967) (lf 7449468967)) (node (lf 1646737) (lf 1103500669249847366) (lf 1646737) (lf 1646737)) (node (lf 8523800679) (lf 7969732118148251156512) (lf 8523800679) (lf 8523800679))) (node (node (lf 10182981044251920580612) (lf 1144016568389681163) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11585104749883086422042) (lf 9372062976718496792620) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14564270233) (lf 6494019600652427411464) (lf 14564270233) (lf 14564270233)) (node (lf 3260685) (lf 1071957878195994672) (lf 3260685) (lf 3260685))) (node (node (lf 6375596055) (lf 1143997876691959832) (lf 6375596055) (lf 6375596055)) (node (lf 15235326147) (lf 8412724213885960978504) (lf 15235326147) (lf 15235326147)) (node (lf 17114587343) (lf 891813890684928012) (lf 17114587343) (lf 17114587343)) (lf 3350935))) (node (node (node (lf 2483134469) (lf 3383707) (lf 2483134469) (lf 2483134469)) (node (lf 1333091880732491784) (lf 125357211287616) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 14698537163) (lf 2007062) (lf 14698537163) (lf 14698537163)) (node (lf 69826438291503) (lf 882802288551657494) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1187975) (lf 16644137080) (lf 1187975) (lf 1187975)) (node (lf 35737416605737) (lf 1026930672914726952) (lf 35737416605737) (lf 35737416605737)) (node (lf 51132995625029) (lf 7969624018563054534664) (lf 51132995625029) (lf 51132995625029)) (node (lf 893021) (lf 7969849211738563002400) (lf 893021) (lf 893021))) (node (node (lf 18143619768341) (lf 1008926172627337306) (lf 18143619768341) (lf 18143619768341)) (node (lf 35738356244527) (lf 1035937872303685684) (lf 35738356244527) (lf 35738356244527)) (node (lf 104576584825608357357961242) (lf 7305766411889671651336) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3408153) (lf 999917876880851032) (lf 3408153) (lf 3408153))) (node (node (lf 10625756950164884619280) (lf 8265096191712208519192) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 55531042021381) (lf 8412697198885266473044) (lf 55531042021381) (lf 55531042021381)) (node (lf 17248821471) (lf 855765297221779476) (lf 17248821471) (lf 17248821471)) (lf 3293515))) (node (node (node (lf 73735) (lf 981868290710913048) (lf 73735) (lf 73735)) (node (lf 26941055131661) (lf 126457528238156) (lf 26941055131661) (lf 26941055131661)) (node (lf 13758931085) (lf 1103490771363348516) (lf 13758931085) (lf 13758931085)) (node (lf 2105583) (lf 972888576092618774) (lf 2105583) (lf 2105583))) (node (node (lf 2214731789) (lf 139646432772107) (lf 2214731789) (lf 2214731789)) (node (lf 3557187603) (lf 918828887084269612) (lf 3557187603) (lf 3557187603)) (node (lf 9002984002601856041108) (lf 9126985736) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 140754603065566) (lf 828759099465662500) (lf 140754603065566) (lf 140754603065566))) (node (node (lf 119309428007061) (lf 102264782405656) (lf 119309428007061) (lf 119309428007061)) (node (lf 17114325151) (lf 1026940568519524404) (lf 17114325151) (lf 17114325151)) (node (lf 6241869909) (lf 130851011411976) (lf 6241869909) (lf 6241869909)) (node (lf 3309863) (lf 111063962566726) (lf 3309863) (lf 3309863))) (node (node (lf 2617548835) (lf 12885426216) (lf 2617548835) (lf 2617548835)) (node (lf 125907840311429) (lf 9372063005305799114848) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369789603) (lf 7305649324896429572116) (lf 15369789603) (lf 15369789603)) (lf 3162463))) (node (node (node (lf 7379382255801213173892) (lf 12482723851) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 103915728511117) (lf 136354475212896) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040714443) (lf 1071950178057830442) (lf 16040714443) (lf 16040714443)) (node (lf 2007251) (lf 7969759136447480545306) (lf 2007251) (lf 2007251))) (node (node (lf 1543675923) (lf 119852807651339) (lf 1543675923) (lf 1543675923)) (node (lf 104465954128038) (lf 8043699245025388494892) (lf 104465954128038) (lf 104465954128038)) (node (lf 66526426865737) (lf 7453205256490795139080) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227907) (lf 108862791794726) (lf 3227907) (lf 3227907))) (node (node (lf 120409073901723) (lf 1026904284635398168) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115557171361) (lf 9372062984415078187066) (lf 106115557171361) (lf 106115557171361)) (node (lf 69825498701855) (lf 7010501415318493364236) (lf 69825498701855) (lf 69825498701855)) (lf 3244337)) (node (node (lf 1351717) (lf 119858310889516) (lf 1351717) (lf 1351717)) (node (lf 15503794375) (lf 16442785800) (lf 15503794375) (lf 15503794375)) (node (lf 134155788370084) (lf 8191237155624174780436) (lf 134155788370084) (lf 134155788370084)) (lf 3539301)))) (node (node (node (node (lf 1335435) (lf 3506553) (lf 1335435) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 116560715481146) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564270217) (lf 1103500665894404116) (lf 14564270217) (lf 14564270217)) (node (lf 15235375275) (lf 10737680406) (lf 15235375275) (lf 15235375275))) (node (node (lf 112711552835717) (lf 15033171975) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879702695) (lf 136347495333928) (lf 11879702695) (lf 11879702695)) (node (lf 6107603027) (lf 14496522328) (lf 6107603027) (lf 6107603027)) (node (lf 206716307161204) (lf 91270202834976) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 83572884127876) (lf 1144024264971190283) (lf 83572884127876) (lf 83572884127876)) (node (lf 105015911276699) (lf 1026922976333217844) (lf 105015911276699) (lf 105015911276699)) (node (lf 123709622493337) (lf 828759097586614280) (lf 123709622493337) (lf 123709622493337)) (node (lf 3244303) (lf 7969903263730184568880) (lf 3244303) (lf 3244303))) (node (node (lf 14966595743) (lf 7822284261949826400280) (lf 14966595743) (lf 14966595743)) (node (lf 14161633475) (lf 9371981927318366765128) (lf 14161633475) (lf 14161633475)) (node (lf 53332690051161) (lf 7231979437793722482700) (lf 53332690051161) (lf 53332690051161)) (lf 3506497))) (node (node (node (lf 9463472261) (lf 83571943604235) (lf 9463472261) (lf 9463472261)) (node (lf 10994466657705893576714) (lf 112163608428616) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 42336231399437) (lf 1103500666297057306) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958119) (lf 11811553302) (lf 1958119) (lf 1958119))) (node (node (lf 1302667) (lf 94567328481320) (lf 1302667) (lf 1302667)) (node (lf 11215908654132681342992) (lf 1117004865827602472) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 51132995510293) (lf 6051198663690790535176) (lf 51132995510293) (lf 51132995510293)) (node (lf 2105533) (lf 8781532972581023940640) (lf 2105533) (lf 2105533))) (node (node (lf 48930482233367) (lf 1144034161448697946) (lf 48930482233367) (lf 48930482233367)) (node (lf 11732417495893935505438) (lf 981896874993221684) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 122610379350219) (lf 7453367386077380771848) (lf 122610379350219) (lf 122610379350219)) (node (lf 3195163) (lf 107764890763326) (lf 3195163) (lf 3195163))) (node (node (lf 123708011454623) (lf 9371900836136794882072) (lf 123708011454623) (lf 123708011454623)) (node (lf 125907571876035) (lf 9371954912317672259668) (lf 125907571876035) (lf 125907571876035)) (node (lf 15101304993) (lf 9932292116) (lf 15101304993) (lf 15101304993)) (lf 3375445))) (node (node (node (lf 1122439) (lf 1116976279532273688) (lf 1122439) (lf 1122439)) (node (lf 11068262641749675245580) (lf 123159530176596) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5302214727) (lf 1103512761596231716) (lf 5302214727) (lf 5302214727)) (node (lf 1007735) (lf 15972810774) (lf 1007735) (lf 1007735))) (node (node (lf 3288604689) (lf 900814488306286603) (lf 3288604689) (lf 3288604689)) (node (lf 1466515) (lf 1144008871808237612) (lf 1466515) (lf 1466515)) (node (lf 14564352199) (lf 7305604282303086018568) (lf 14564352199) (lf 14564352199)) (node (lf 17249067257) (lf 12349374500) (lf 17249067257) (lf 17249067257))) (node (node (lf 119309428007049) (lf 116558433779736) (lf 119309428007049) (lf 119309428007049)) (node (lf 175926223028272) (lf 1144037459110920244) (lf 175926223028272) (lf 175926223028272)) (node (lf 6241820749) (lf 972854491231731724) (lf 6241820749) (lf 6241820749)) (node (lf 3162411) (lf 130855172161606) (lf 3162411) (lf 3162411))) (node (node (lf 3422871587) (lf 14630469672) (lf 3422871587) (lf 3422871587)) (node (lf 8412634141899923931268) (lf 1103458883646619656) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1859779) (lf 828753600833699860) (lf 1859779) (lf 1859779)) (lf 3342687))) (node (node (node (lf 1138699) (lf 13422362631) (lf 1138699) (lf 1138699)) (node (lf 846773498580123788) (lf 139653278580836) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 15101190349) (lf 16443113520) (lf 15101190349) (lf 15101190349)) (node (lf 1728691) (lf 972878684917268506) (lf 1728691) (lf 1728691))) (node (node (lf 1812127763) (lf 125351036878859) (lf 1812127763) (lf 1812127763)) (node (lf 12752142502) (lf 8265096202707324796972) (lf 12752142502) (lf 12752142502)) (node (lf 53332287234073) (lf 828752500516749320) (lf 53332287234073) (lf 53332287234073)) (node (lf 3318163) (lf 122056931524646) (lf 3318163) (lf 3318163))) (node (node (lf 981886983952621706) (lf 8264916047727113371672) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 7121298999747529801888) (lf 9150503900445091135552) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15101321435) (lf 8781388846397831544844) (lf 15101321435) (lf 15101321435)) (lf 3424565)) (node (node (lf 55528357437477) (lf 136350985551916) (lf 55528357437477) (lf 55528357437477)) (node (lf 8486430125394151096454) (lf 1103478675124649996) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61029808136231) (lf 118757188632596) (lf 61029808136231) (lf 61029808136231)) (lf 3244397))))))
set_option maxRecDepth 524288 in
private def p30268 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f602f807c8147022405140a1811202822fac68f0be917ee34785fa8bf31a3c2fc44db8d22136a26bc69109ad134e34884d289b31a4426c407980be01e2353c68d0d4d1aae34686aa9edb022c7b6417d811605f20bdc08b02f5060604581809f27010c7c9503da07a01a2853c08301f205c2852c5df00511db63c088090ed93dfe06e8f7ea0d30cc413d46a58a2a1a9282ac19100b641a27dbc59b0e8712a42a74387a0aa1d0a1bfc3870d7e0dfa3abc0431f6d1cf6411873c8dfb002c37e8756825703dc09b812aa14700941f147db83c6084a390c3f709d102ce059872110061f6c2bd4f87808a3e1a84fc05f213d428620a841f09d1427e02180789f3700fc7cd509d8e4202ca84dc0431f354266079846d01a1425e079909588de034282bd05703713ffe1478ffea12705240db50918f4e1ed641287b4a11f023414e80d0a11b0b2c068474781fe04b4395c72b10461d1a845c2ff2113018414f80d0a10f00b404b508589220342841c6cb068104b602b813d025942061ad82ce8f2702cc39088030f260cfa38dc71b01652036415880d0ce541fe19a82fea0fb055c08f507b80ae08ac0188068a05b1c2c3bb5009827a036c11682890e1d18f6365863c8e1f015c38787dd0eae0874003800320111c3e02b870f0e6640b283cc72f0e81404e00580b320261bd23b3c7dd0ecd41de0f2827e8f5b1e5c3d65075809209bc839c1e5041d1c7638e80b2a07b40f40da507186d60bfa82cc13d20b141be51b8339144941b602b80d5012601ac835c70b0e2941a607f812a847b0c3c11e50678a2e058a832c1a120c70a841ac5061810a08f2825c6852095417e15b8362a0bb0ce41af505b90721e264158788a0b3015c06d8189036a04ac82bc72f0e95415640187648e331d9c3ee8718a0a720643ce46fd8fba1bf2828c69f209f1ae440b882b10511d6e404875a8d431a1424f84fb0aae1a82381c7030f8d41367e085a8a0971a4c34f47cf90561f3a824c51109cd206640d88188e471c8c05947c190561f02823c68b05a60ba2822c2d305cd410e0719024906b20dc41a8fe4a08311c4068503f88fa166a810c0e120413fee05c80bf1ff540de345903680eb017c03a503785a640da3b0c23f0166404c3b0475f90461d7a3aac8130ea901d60768074a07b1d2c385c8130e153dfe02d822d1efd40ee02c812ca07304f40da46f980b21be281bc2e71fa20c4a3c3c8370f0d40d634582e71fc61a7a3bac7610eea0af27bfc02f00d11c4e41287128ee71dcc15e47058ce61ae47bf880a8da31c1436850338d0a1c147f25031904a1d82817c0d904b60af2810c08920411c7e38f80b28f53204c3d4502d80d20004095502b8e261dd64128774a053023c813c46b01a11de63bc80b28e5f204c39747798e5e204c38f46f981661c7c37c872f02650afe15f86ff8dfe1de2812c0891ff5408e411872aa04300fc050500d80b2403280fc0590062036c09e8ffd80d202cc7fe8706a03b200c3a1500581661c7c37c875504391d4e8028752a037063c095501985560bea80bc8230ea5405602f80748e7f209439f5013904a1c72808c37106b11d1e3a381b6a01f02e4167500d81fe402e059871f0df21cbc0965009825601a4803c72b200b208c38350038e921c9e4128726a003105427242178dfe1d5a108c2110026085a0bfc08b02fd3ffe0ee821c8ee702cc3b98ffd90461c6a7fdc04701413fe6150865c9fef144c273407b80be01ea7fac0610556078c1134ff38d261b3c7b8cf710d393fc62b985a69fdf0054013820e9f1b01147c64705906a1c14413c8270d71060e04581829ee71a4c7b94fed8dc23fae32386d89fd31a441e3856b09a53f467e8878683db07b40f786808d43130c3e386a10e071c0c40f4fe78d2a1a727f2c6931fa93f2e7e587869fc7205c3bec82b0ef91c0640c87010f3a0d7a7f0c2b106bd3f7e07881ce8d531a3437583030d513f7634686e70d493f6e7d180289fb306c41b04fd78b4e1f0441587e29fab1ab4368477f8efe0d84380879c9fa720d47e8c8370ef53f3e1748fa58d723e943bf47c390361f0a39cc7030e713f363df87cd906e1f327e5c83710293f2634686a49f8f206c3bf42c5859a0b140684fc5854e09427e1c5a71f83206440d87e49f7f1b7c3534fbd802200941ee4fbb83ce07941944fb983ca09b41284fb780be03ac03a4fb58206047a7d9c331065a2b8a7c8c3991f213ec608f802304253ebe19783288f23208c3c84fad86621b1a7d5c0bd019a072a7d4c7ab0e63200c3984fa78d721fc47d2c81b10593e8e0f381e90d013e860ae852c9f3f11f40684f9d8cf6139a7cdc0e900be056403a47d790461f5a7ccc0b703a703140e741cd83a602e40e64f978d1a1aa27cac0cb039d3e4e02f80eb00f13e460478473087517162e285bf0d8d16de2db85b10d8d3e1604783931f093e3e2368063081a0e441ff4f8d80be03b420d80789f17067c2dc846f0b353e2602f846d082a0ffa7c3c05f01da106c03b4f85889211ac21d4f838d720d7c414882b0f353e0629a86b90f9a3dfe41b88269efb07ac1284f7b8d0a1a7c2f588170fdf20ac3f74f7984c21ae43b68809105d3dde2b486c69eeb155429b4483890612540684f738d3e1b3c7b8c8151edf20dc41a4f6d821205f27b5c68509fa1a8a7b4c4a5094e00a234ec6850d39) (ReplayFast.packedGroup 6 0x463e1cc83fe87cb0bac33785ee87b70f6c00a83e4a31b1b9c363518b87260f728c4c7c71015461e2b985550b5146162b184a309a9460e3e087ef0bd219b426044478abe0ed422351818942141c26a517f894613628bec339062945ce2b286930ba610d42a491730c4145ee31986cca2f30f4c26c5177879a45d625084d6a2e718cc2b786cc872b19ec2fb85f500a20e541ee5171894213528b7c3d30bf145b621a910ea2d71e2c7e39046a2d3092c7d751678ba618828b2c335064d458e2b284350a9145863f185a6a2bf1434273515d8bae00a28adc5730a7145663e3881f0d391f4604180872256127c3e891578f86130a8aac6930d39454e1538358a2a31bbc363514f8fc61f943e088190986198c34e514d836216ba8a3d14705d1452e1d285e8a293175c2ea8028a28f199434e5145894615228a1c4a90a954236161908ca2830cbc363512b8aae44aa89fc64d01a144f68298360a277092c3115139904e0b4c3c38316a26f092c192513585a60c5a290c5211fb944ce827869ca2631f44897c8190d3944b6237849901a144ae24f853aa253021c231871aa24f022407180d09d0f15942a74e4f8096028a709c04d04253836706818f1c9d38367098e0d032e3a1a709c1950322066470950e581e24392727c1930322393a84ac19f01e24252892c03500b2035c0499123825644868118710a23f1a3c109511d8bb218823c9c28b06ba1e4a88dc5610ad205f400880a2a23300fc0515117802e05f288ac591095215223a4c0930e9206da889c35d031640f2888c1952075443e25485610afe1522886c1012217066c0bd510984aa407a883c41f00f942962f090a4a20b1824340510381de0722880c39d07361a0287fc46d07fd43f625084d2a163075c858907aa1f70a540eb821ca1f3039481250f786ea1b1a87ac6e30b121b6a879c6530dad43c607590b8a1df174c2fa50ed8c82189285cc041217141563b1872f20a943ae32d86c6a1d3033c24d50e781de171424d50e58b72073a871c56b0d8d438616d8328a1bf07a42e98212a1af0a8486b4751834a3e7a103c1d9047e1d4410350dd836e1d3400550db8bb2189a86cc50909423fa286bc1a5212d43560db80950e931c4c3a450d39fe60f82868c55f0d713e7e1578f9ea19f174c31350cd8e521c52865c2d3062143268228fd10621431e2b584d4a18b11b424d50c38e0e3dfa860c2790d8d42fe397901a86df0dbc3635087a10e1c1a85ec39107b942ee25e81168eeb037c3ba50b982a6405241bc8370e4942de00c820ea16b3e8c10a47538ea63ffa859c47b07220ffa7b9c18f1ee542c63839017043942be0219014a15b00d40494775850e1dd2855cfa70bdd4266397812ca10f408c09640a581ce115c052506d87220f8203ac04300e940de38a90338e5e40ea80fc28703b21dd63ba823ea01315a40e74ff3872e0e543404fb1a00e406a7bac6e30b121b5a7b9c707106f408c81d47518ea21d8a419c0e9029a010480a48318fce169a417c0f1093520b63de880a905704f480d482981fe04ca31ec4690c791b4635686d0904b062480f423d810a08f2411c6ad2065206e040906c90271ab47b94811809a3ec2095c1890255203e0319098825b0624096480983124022403c081210d201635890369007013410748018d5a3fca036c05700d901a602b806880d7015c035453d8d5e14f229cc6af0a7114d635785348bdb1a1c2f645ef8d0e17ba0b8c08302e1087602d821c812f020404b40998102026211fc085047d05ce041817287db01741f640938102024a213c087084d0fae02e83ea87e301741f843ef80ba0fba10fc05b043d088602d822082670164099412f80b204ba098c059026110960438424812b020404a42eb8d160baa174c68b05d10bb634582ec898b1a2426244c98d121322263c689098d130e34484c285cf1a2c1734241810a0902214c08708511a7e342869e8d9b1ab436643118d620c4229dc6af0a7514de35785368fff1abc7ba43178d620c5a18ac6b106290c4e35883128d471a1435144c18d121302367c6ad0d9d1b4e35686d28be31a1c2f845e98d0e17a22f5c6870bd51a9634686a48f5f206c3d747f190361fc23f4c82b0ffd1ee641587b88ed320ac3b446f790261bda3a8c8130ea11ca640987288d33208c34c45cf9046173a38dc8230e351bce41186f28f67208c40047a390461eca14dc7a305351e863d187a08f1f1e8c3c747858f461e123b7c7a30edd1d763d1875c8e771e8c39d47e78fd21f9a3e9c7e90fa51f1e3f487c68f7b1fa43de47fb90121fea3ddc8090f751ec640487b08fe720243f94771906e1dc23fcc8370ff11e5e3cb88068fbf1e5c3ef47dd8fba20123a6c8030e9918c641286308deb209437a47a5904a1e923a7c8250e9d1ae641986b8901720c435c47ff90521ae23fec82f0d711fb641686b88d33204434c4673901e19ca3b8c80b0ce518c63fe86308df71ffc31845cf8fda173a14dc7710535002e37d800a8def1bdc00546f58dea002a379c6f3001540f606d805720793ffe02d8ffea03703fc02c901aa14f061c85350a981c200fc80a50458d1641127e2c08d1f893efe3468fbe9f6b01347da4fb9811a3ee221dc08f0875029604480a48bef1a3c2fb422780c2089a128c08d04a13df60468f7c89ab1a4426a43ff80c60ffa03bc05f00ed)) (q (ReplayFast.packedGroup 6 0x53c7b352d5880e494c200815125a24aa406480b70936115c6d780d508923d8422f808700c23bf47b1840525a6015409e88ad0bfe4aac7b28f470daa4a32969ce5b2552394a968c1510802032405b8061259210142038de11bf2126c2248457087a37f46ac808708be0e3c01680d525a2380c38bc2970bfe1c5a968cdff1b7e01846f092cf8cb237ac1168289259a4b0c6e752cd80aa49f40c48ffca5971df41765091871e117c06480c50bfa49e42cd852f21220fc2964c0631bf54b1e2b59170a58705747b35271805a3ff20a8cdf124e24b0c0a88f66a587018c95fcf39080e3cba938c40124a64afc09a84ff24e21014961852d258b133c721ce43027a3aa2961ce47027a3aba95fd25300be4afc0b4885f09fa3ce295fd2bf10914b0679484051e5d4afe28692baa57b018c79752bb802e003409352b9805a40dc04a52b78d1e1b1a95ad24f0d4545e6250856b22f14ace34986cca5631adc2a9855b0aaa215442b84a109b20f4c42d85e90b92172c42e863f255f10d431052ad84ee0b3a955c2950ef14aa60ab84cf0a594a9e2ff88aca123424421252a586723f92951c017001a047a950c18f2019445e0629116a53f205c94ec77d05cd4a6e1009044a44348843515281818a02dc09a81d1250d433604a90cd022d3efe7df9280a533156c2d452318c5a48c294bc12503964a1e02f92868dd70c0c3754eed82221322766c06300c2017c6888ecd045e3bb294ac06309d14a4e90882e6a51b03240628063251a166a929d2531fb94a46031928f894213a2946c4a909d14a2e697813f19994a1e94192871982017c944c13719994a1e941805f19dd4a0e941813d028636d2941cdc902723852929d283026a3d9c2859253250e050c09c8e1ea50f4a0c28581351ece4a14929927d1b9d494e09a928500be494c6625285802e00340924f67818a02dc0e54eff9dfe3d742ff8f66a5071464424519da33a1f82940c0c7018a018417e82fb0dd60b6c1ac527f845234aa93ec13d028636fa93dcfc70fc949e603180610c8e185a93bd253109149d68fe9046a4e701841a982db05fd49c6031805f1c8a34b409e8eaaa4df08b41158ed6a4db018c030926b8ba21852934c61d0c3e1842933d007026149961978326a4c70e2c20183eaa4c3075c14b821ea4bf00fc0708076a4bb11ec1ff46298bb218a23dbcea7045a3a7a3b3c6e121e51d162288719872610ea38bc4270c721f743db4171861e095c38b81710002001c38c47178e8a40743b38717047a000c049508383320a648414719850e1c62414c18f105110b62b2842d2229496e07080788e471c8c31c525987b201342fc513da27a1a8a92bc50f2376120a916c5072459467e196919ea4ab28444b2811114c1494e4378111112149460308227003e0342927c8170fde17a2926c32d0d8d492e32386d6a49318bc221524389421a027d6c62b248519b63788fac87cb0ecc1f284c50cda19c42f7921105d10f963e287c90fe61e141f25247a4464912900c6630cca48028fbc34923ed49162548549231e13b2921c3b10bd149060ce91b4a323174c86791910c4148fe21a845ca47b17442fa47bd8b9618ac2f484430f7a1fd28c5c5f70bea01448c5523b8aaa15cc29a5239877e0f4401450a38022428a86dc62d03fe0adc1324f31811e023486d4f2b9e5634d42028f309f4b1a2c7d252378ba20fdc30a46eb8dd61a9a91acfc705cd48ce7848d9d04ae3c526c3c25b1b0d48c60ff85f0a45f202c2d4522d89421624273522b8ce648a63e384c0a44f18cc36752258c7e1972911c51709cd482e2b0920aa443205c3be9046a43f1a448a8521d85d2486e3c288210d39453e8a785a8a4330224007808d003e084c14052178112023413f52158a36134a909c5eb24231fcc3c0520f8662022404682c904fd46062b391808e471f743914fa59f4a4112906c8170efa4112905c08f0116160c2a6520989ea481e24f84c2a40b142c7e451fb811e022c2b191faa407213443981111129480626191ff85d247f63c287c8a3f7128c2a751f9805a01a28fbc6e50db547d636f8fc8a3e71ff43f985e8a3e3174434051ef850247b6007801f042547ae047808d21d947a600e800f024d479e2c485c6a3cb0b4c7e751e3811e022c3a1438986620b241c45157a2ae1fb28c4d189098147863f787e90cce17aa0f5c2a503d6089a8efc29f23b547765618abb07622ad20f8c1f103e61a028edc1e3044d476602d81d70de5475e231838f0bfe0fc28eac5ff07dd474e04384610e35329e06c80df194d47460a08130a39f1a5c36751cd81de472e0ce80d0a39303bc0cf80d0a38f0a7413391c583ca09428e1c0e9215d470641a8814a37f3d9477e85ff1eb546f68da80d101160ca28ddc06309d5418623d86d68c1313841ce86d70c120ffa38cc25701261c6483051b9831e03fc0b851b785420b3a405c7e7101542ee01d90baa36b023415380d0a3670e348d8c6f50e1146be3848713012540ce02c900a8e8303dc0c790330e8205c28d6c051005146ae37186d6a353176c34051a7850e076412a823ea31f11cc8c7477983121de409851a586423f128d1c5070a1e0f728d0cfc70f39467e1a182db064946767b786cca337172c2f551998ace1b1a8cbc56709a5465637386a6825304040bd41238252004409151938946134a8c8c2a91f71) (ReplayFast.packedGroup 6 0x34dc1358d011a4a08a414480df057934de05b800d04de028266fc08503ba1bd2499c035106f035c04a430780c6017c1838d490e8305742ddc0c5016e170c0e5430780be018c6688401018a02dc00d800d09de04ec41b84b309e212f427b8d3d07ba445c2dd8569039e072c18389428b77017c0318bf10e821b1c1be8f990b7646ea3a0c05f00c6334407b80611a22031400b837720fa40ec39690310e82337c0bd90c106160c7469b8d19052a0774120474180be018c66880f720761cb4389801b001a0f7421e874108ae32ca3a0c0350e8202641858253066520de02f806319a204ec0868933106e32cc27780b7001a028c9638890a22f017c0318cd1027613bc08692ce906f017c0318cd101ee445c66f818f106e43da499c4ef00c64614275857f24a624ae49584fd126543de01a8116a183031400b9004a0fb017c0318cd1018a005c0ca818f1a6e337c802c31902f53d3e00d800d0ace4b9a7a5c00d003243041074dfd806a035c8664ce58cf61362000cce5000237f402f8017001a41f46624dfd80023d3a2e0c5c10d8d37ee03180610c291ea624680a280031ea40008ce500c64b0403192d11bf5233e12d80968f53000403192c119ca000420287a902ae37e23d4c001080a4a8c6fc41518af61f7c39a400199ca0004200801b001a032405b8121a346126a000c7a919ca005c0068121091a054400088ce8f4f0a2411680dd200a001c37c437b86f643da000d2dd087a119403080551bc236fc2248457032e37f46ac8087071e00b406a87a723ae380c32c8deb045a0a2400092cd026a3d9c6e747a78f4e1ed421347038e061a8a7a4c67b09d9233e3d48ce5119e4b223d4c0631e961ea47a450918f0a0bb23d4c7a91e9f017c69947a982a21194200801b001a3d2c1ee84570892339403080551be23cd47258ef11b3a021c0cb80d50f523c54000813525511ea60308ef11c96006c00683dd08923cd402a86591e7a4a1414b91d7026a1ea27a5cce5099e37c27a4d2bb1bd93cde33f84ec99cb054447dc56f2375200e34f8fe305d1000606e822d05121c6c8198707000201a22d8cf4b08123d6a268c405080e3d420a8d09102a223ec6728f4925d61004202840709a2324437686c71e6e018400c88031dd23b1c77e8e5b006208ac06d813d00d21c1c80b86591eca17fc93044d189a216c47a752eba122054447d8ce51e92101c79b80611d8e3bf472d88091e453cde2dc92eb1e6d4b1690885f099234b94648480384e6200a7a4d2bd19ca054484888fb1e9216e42d880631d86018c72a813d01b6018477b88091e3a4a8c0318c9900c23bdc06380b706020b3c32c90eb04e63d7c7718297216308ac8584f59856208b47664f498dda10040318f591e5a10247a492c525d6171a977c1950e1d4bb68e0904aa5d7053c95144d18036003426892e78ad20f72672c15111f646ec9738ce4a5b70cbc0bd4ce599ca017c9758cba99cb018402f8d1525b6018c02f92ef1a9602042dc805f00aa335c67d813f0312035c67286591aae0a5c23385ff25d9339602f85b919f6035c66b813f018a005c695857f02fa3e1467252ef80c6017c6a2cd4b08063512976d0330f5200241f852eb816e0034051500d8942465a672c06100be335c68a8cfb1a9e33941448189010e117c80652e7891a0542972c01b001a1a4434783e0a58b006c006845509a20f72903c557240d23ee0a888fb2121486e90d9046a553133c94248cf899e233a47dc5072575233e0ab92848243133c0ab812082a342440a8840124a6250c97392e509de4aa44a086950d3a205c3be87c125d6101446788fb0a5a21647b392c491f713bc286892b098a19c417488faa5d74b949759090a5534b9484892a925d7017c9688d32a5531004031801b001a4aa496084cf24da0f82467c157119d4b9697292bb21214ba62028f50a5cf424495d92e725ca054428688cea5cf4244972806300be4b4469652e5a5ca100406480b7093615ac87e52e5a1224aec84884cf25214b8e33282e8a5c3100406480b709354b3e0b18848a1234b240a88401019202dc03092dd080a101c6ff8df91be237846df8e010b66211424d843d0892115c6fe8d5908be424401680d5128217fc9678e02919f216403388cea5bf494c926c5110dd23f220f0c51302c5077e0f081df0ee105462ce8151249a4b723d4c7ab0f521cc438f800520754b7602f8cc4a49b1674929924d2546054402f8d3302ae054496dc05f1aa54b66351885ea5af17442fb52d58cf613a293fd27f1a294016144805520094b460ab92a29927172c2f443e9852a1c3a0a8d2d102a2494c1f492a925a6324c27e84f1252224ca969c401019202dc20284071ea23d8c24d843d089242447b052a980c2018c30b840124a613bc954815725aa10149698ef50cb23d9c78d88091d794b5603080630c2e3bdc72a86591ece3c744048ec29927018c7ac927925190fa6968815107d2494c649924d89fa22ca79fc6ef2499324e0318e5500c23bdc7ae925300aa3d6c0ab8f671d86036c09e885d10be20fc7f38695102a207c7b787e70b4e155442b859310c23f94366863525550fa696881510802494c0308055080a101c96992d51ea23bd46498f5302ae3d9c75e80db027a22b442f883f0bfe0fa49558f551e7e204c36a8860a5ab101c96881510802494c95492d51d8e))) (q (q (ReplayFast.packedGroup 6 0x409a81d10242100406480b706ee34041f8849b087a04b472a844d0e5619647a68f5508be0e3c38b472b9caa3c6a096c401019202dc24d843d080a04b42e6c18901b603dc95c8da4825b100406480b7093610f468080db005e4b94096872d0e621c4c386883720f6364c87586ff04e635f21f8c0db026a006c006859d0b66147c1f8848d07b90fc60c480f70e5636047a94377852e101400081d10802144c01780c9016e018402a849b087a0ddc6c29123106d0dde06480b70936018422b8ef4843f075c115808101aa41ec3839023202e476481d83e7015e087a0efc7c1098107461bb800103a204e414b8405005e101c07b810d00c2017c02a884502c620fc47d87a7230216242bf885510c2215c344849f0d5a155c26087bf0f9a14d429b845f071e063c81d872d0e6a1cfc37a87ad07e21a5c2e681df0ee23a7416c90a6908b35241bb47a7852e101c7b1437791f60a5c3d381d1000204e4090810d00be494c42f816306ee494c2008407080a324406480b700c2126c42286c71dfa4b4c32b894b0bfe3d92422c3011a6d0dde06280b706ee073a3d3c297125623ec02f8001021a074409c885902c606a420080c9016e126c20392e908aa3b64422812100c6018400d800d1dfa3d8422f92d312824a448df869507c2196432b869d256e3c8c41083770f4e1e8448e819506c124ae20080c9016e126c21e829703a2101c000813901ee1a8c40f87e709a239546d780d5060e16b40cb92b883a7100400d800d12564a441ee41d18002074408681d31a92100406480b7093624ae9639253125613c427b894283a704ec086805f259d07460e8805f000204340e992ce9a7b0a2468cc0df2065074e0908d4903a60c047b341d3816e35240e945bb8dc21b1a1b6c7e70f3d074602f8001018a02dc09a813719f20db42dd8d4903a116ee0868f670b7e136c69e436d80be000409b8cf9026a031405b836d03950df633f82fe86db1004000812100be04dc67c8bf51e9e0db41be83770d8d0db602f8001026a04dc67c80c5016e0722090c00100be04841b685bb027204ec69745bb86da0a5c02f8ccd080e391a1b6c121000204d408685bb250d048602f81211a650c1e01a80f7031240dc41b41218802032405b80630242035406d92c1257e367475984570b86126a090c0632582100406480b700c6006c00692bf060e3cd42248120860f0a5c1b6800100c23bc47bf8f1520f63b7c72580f700c64afc017806900aa021c22f838f1a321cb48888f25060e04ac7594307818a02dc2e183069a33392c0308ef1018e02dc02a86f519be086c784900b04ce06240ca82cf1d660dc4792436d852e100406480b700c61c1c3d192c1257e0db42e1849b087a112479a845f071e109a1b6c7072046000414b840700aa0db4757812b1c8d344607b903a86db017c000810d02c210043848713052e10140178407019202dc688849b10b210f422b8d1906da15bc92992d9102e207c3f787e72562169a68cce15106e356a688c70d0e9a16742d9836d1c2a39240c681b686db0004383902301ee0db46c08eb086db3444000429780c60a5c797430786e2073a14bc297060e00040318d1906da3c72659c02f0e2602521b6ce2d1aba0a5c0008307196603dc09c80dd021a1004062806300c2015476c8ef71eae0a247bf8707204644447a0836d21ca3b347ae4ed9803600342248f85230a0f72766c19723a5395605b800d08ae028a716c741052d36a612d80929b03065c81d4d5d852e0c1c03187410b6135262dc91ba9a7b071493b4d25845a0a249774d199a32018c0868401019202dc00d800d1a7a34942d8849b21ce0f741ef85bf09aa19ec2fb8d4784e61ea269ec379018a02dc24681ce87d306541f44d2586f2349269bc0c5016e4022692c0c5016e05740e44d1980c6326214bc29700c63b0a680c0f71a01344607b90869a03421c7bf4cf5818a02dc00b800d25b6028214bc297031232ce0318e54852f0c1c000802f0802032405b806319ea126c21e8cb31a020a5c6888715106e36a2688c06300aa3954397812a852f032405b84010936018c22684591932018c36390eb0cae3d7c14b814301b6018c02a8f571e3a44a48614d0180c6018477b4cb39966100406480b719ea126c21e8307000200bc03180611a0238b46c080f7106e426438a4d019966100406480b719ea126c21e83070002340403192bd045a08ac6888f1d04e63b8a688c6c50d86018c3d486ff1db134060a180db005e018c03487070e12408c38988371aba04b607b812c99670c1c000814301b600bc659870d0e9a06d41ad8d1110c61b1436186bf1e963402688c0c7016e4ab2680cf5900c63b341158ed899671b1436186bf018e02dc03492bd1e9632cc1bd92ac99673d640318cb28b8316f42e04cf5860e00040a1810d00be07844244cb39d9a41ec76c47a9801a42da37fc0c7016e0dec167430780c6017c00080b7001a34b466880f7060e33d409b818920761cbc3a586ff1a02035c3d48cb29a03167402f806319a2062409b81b68dff017c0318cd1000234b41838cf5031203dc09b903b0e661bfc396840100be018c67a80c9016e126c6808035007632cc22b8d3c9a0310f4389805f00c6334407b80611a22015441b8cb308ae34f42268d011a8e34641c68cde9a0302dc00680a104a60184031805f1a22) (ReplayFast.packedGroup 6 0xe263778388994f03746534cd381ce028a3e8c5570fa1333e0cf90e482570164095480781aa201a559c6e5156532ee370924a807f00fc92d4cb98dbe1b6265ac2a51ef932ce28490fc9963020c0429134995b11f4655c2a901a132a635687fc994b080c1314ca3821a0bb2648c2db05ed30c628d84a3232d2ace1a486d89287145c275494183fe18b48cd492b8fde1d6248ec0230022084a47dc379039d22b62e985f6911319fc17d485b828600bc889485988fa069436a859a90af12a42c984e4909f164c8a148458dc61b6a421c04d024d20fe2ab855f14a120de4af895b09ee25a2405c56709a91ec667d8cbb19ae449466247a9876a0ecc5594617805a185a3d3c05f01c23e7a3a3c0e122311d06251854a8253068c094472b8d023fcc37fc5dd0051185e06a91af00d116f60c7813d0e8d109e36b8358880f11d42a3859a860f177c2198620852f0a5c18389eb040227ea183c1fd03fe284214bc9d113c6080c4e941df802a047a0e9c24b04f506660e5866d0391048631585e880ab1a542e5924f0d3d006e2e5869f102e1fbc40686b30bd10006000829700aa006c09084071cb5048602f810d19aa100c66781d32376017c66a810d0b72058c66481451091006e090801b00aa0a5c20081df080a0664970830700c6018436386571c5e397c30b92a6860f1154729412180aa0a5c02f8121080a335a090c12100364b0c02f8055052e000420080c9016e0c1c6648ccf0936395421e84491946334c01a845f071e20dc38887a3084d0c1e3a08e531c3e100472a80c9016e126c21e802f00c2036c0a18d611c5e20dc38a870b20f63dfc7138d471c7d006e02a8121052e000420081df080a006c2e08199a5ca30c200dc5b30b86006c0cc818d1cb9066606280171c3a064c0cc8e05200a385a00dc5c31c3e101400d8e531caa358200dc14301b61b0c01785bd0b3a018486a81b70e9210f43a582530e1601a437f87a9003608b41178e208037101400d800d234638da0efc05f00aa335a0e8c56b09b1015600081d100aa077c183810d0802032405b92530a5a128426c856b09351c5e2ab849f0981077e0e881210002077c38b813900be1d0467d471780aa21220efc3a500aa0744277800101ee04840868401026e06240ef859d0e2e14b496c84cb102e207481d87ef0f621cc4386872b22f2216c205802f01b601a4918884f06120cc490f472b83be1674970471780aa074428592770001077e000813700aa074442c8511000204dc02a8859080206241d281d109de03dc14b801b001a217c38b83e110aa40ec39a87df0f4e1cac34e84650af6205c2ab849f03bd1e9e34a926d10b91cae200805503a2000409b885f0e2e215400d800d07c23d3c41f8189074a13bc07b82970d3a205c40e88150f821ec47b7872b10c23f543668467053240cc06d840a8e57018c2c4926d09da491424e88570aae130238bc12d00010f767b886cc86ef00d486a4307a4ee04b6086918080ab000409081d1025a01541bb840102ba04d41ee843d060d0fc640585ae860f017c1838cfa86ef017c72a8cba843f151c0be4055825a0744090815d026a000407b82970802032405b805f043e015438b818907e2126c21e844d06ee32c481b893286ef100406480b70936113421e818901ee017c01d83770e2620dc65d45cd8cee13b21f8c13502ba0fc438b80f70b3a16cc28f85cd00761e9c0c4805f087a113439580ab08ca435465c472b80be1cac1838cac8e57062407b806100be037c86a8ca90e5632e22e6c18900c2017c6878d231a860a2406f84652065015614b81d1025a0fc410f812102ba04d400080f700c2017c02a85cd108a117c1c788431a1e33cc69182890312037c805484381ee018402f80550076210c6748ced19e20a240ca911120161cb465386f519be075c675907519cd210e01d80f700c2017c02a8189108634846849111052a1cb480586f519be035c0eb8d17195a41d467e484381ee018402f88431a1a0a2c420484381ee210a422c05f1a9d173614b81d1025a0fc410f812102ba04d400080f7018e018402f80550032173467b8d131a7e349c0c4838b0076037c1bb873f0e261bd466f81d71a36340c42291a504a2338418591b8908b094c13780931969210e0c48d3c9083062468c47cd841e17e23d3c891075e22222e6c2970242074409683f1043e057409a800101ee1732395c1971a79173602f871703121cac2e680df1a551cae030805f1a560a2468a471780be33ea2e6c45f20650fc62e6808700be0fc42268d4e87e30fc420080c9016e017c24d88410a3e170442183af17dd1736040805f19750fc60418081010a031402f801707e23294655831d02f50fc60418087016e017c0068cf50146113467043778e5a40ea10fc12d052e018c030805f0cb2185c6ab88ad0bfe3452096c1d10242057414b8405025a087c72a8ebc843f04b40e8812102ba018474f812d052e1014000802f03a204840ae80f706ee3af40ae813508024b941ee84551ae2087c74c90eb04e61bfa1bbc12d03a204840ae800106ee0fc406a80dd1ad50fc620083dd087a057409a83f11d4d0f7606480b70036003424d851f07b90fc66b88f7f19661c221bbc12d052e10140e8812102ba3af2096c297080a000409a81d10802032405b812d0b7a126c21e845508b21732096c297080a)) (q (ReplayFast.packedGroup 6 0x3dbc8b285369abb1a4c6ae532b8d0e080c3f687f11f8e0bb4173810d0cde4cac26c53378a1245c299ac051216946a625591a89a1313cc2ad86871a114cce37086471976435c32e53318f461c42997c6e10db1473610191cca65b142c8b851cda39a2b7a791c14505d91f0e27a81110fda3f3c3e18f22a6570e942f7519da33a16a23b7c76f0fed25be0ff896ea65313c41d98716a64f3f64992d1a105d14c8e2cb83f509d54c8627384e908f2166a98fc5f5263b0144107531b89fe2e4298cc0cd09354c5e25583f3074534363428d0c9f3f15547cf8534a62b1b9c352531389561a027ebcfd70e2d47fe33892ee99eb04448ff8cf4a6230e9438b5189875e4622987d2390be94c3618286aaa6170bcc19246d38fd220e4369530989521a02983c56f0b4d4bf62e892fca60b044467a530389f6375a980c5d10bf14bfe18082f8a5fb0fdc30852fb8ade1b6a97cc4f1075e130422187bb0f8947c67e1869c8fff127c3ff4d038cc646225dfc68f23e12d765ae89a6973313cc27b84fb13452d7627a84f917312ce65df84fd17252cce5df8501137d271e15b835e937b26f459c8b5d09e22d424dec9bd1a0613f459849bd966613dc5a549a7938e269c27889bca5ef1a1468452f58aba155459f52f385c20b8c0144fcf8d163f3a801c117200606da2ddc68f0b754bc6349921c87e313fc1f84f7d893a19c47be52ef83fa0b9a96dc4a125b53df67be84d8a5d705ac29d52e980520b8439552e78dbe1b5a6a3cd470cbe19ac90e52e5a0964b8e7bd88170cde4a72949c66525253b6676c86a29947328c8c252e18a163f7296ec20304022a3a96dc50b09a54b662ee8680a5a7080c1008a92a5a329dc2aa8a6e96ab2d042ac8b54a59f283c2aa8a0c9a8f1a146a34f3f8d2215ac79f52cd94f2155453852c99466155451a51338d0a44ca963c67d06494b0e16d8cf0a583158c25184d3230a0e4c02783dea57b1a4c95e50d58aba29d26a3d0d50fda19946a352bfa1aa4af634a8a82976b1a4c34a8bb4a57706c44b44acb83fa2b2a95cc3a5021a1362909d21305d94ac652c855d14ed4ab6539855d14a94aa62ae8a2ea54f29e42ae8a5aa53f283c2ae8a08a50f158c2518051009a13628b2cfe502d64592942c2b71f0549b634682db0d0149862ac8a4ea4b71a2c3f451d584064752923d24714b91c06380869ea49f3f0c8aa524b85b60caa923c55514bd490e31687e89d3f155c74f5229a4521fd274fc3b51d3d48fe2ab855f1751487e2ab855f167d430e01290c28987044426152158c560ed48c4520989e20ecc26052018fe21e728fec05107c1479e34a90d4a3cb1a5c36651d9876a460a8ebc5570ab629a26ebc1111a2537466e88ddd0bfe375a8eac1fd158513268ff84c8a39b080454a51c18abe1ff23fcc7f9102946fe2e586951ef545762fd85f707ae45727f0c3351fc146be356869321a90fc60d883f0a34714647e4518d8a323f728c4c68923114586088895aa2b7122c525484181ee21028acc55b141d44e625484e68e771f2439d814aa26b199434f513187ee1392293c5271fb944be34a869ea25313cc86a5091a1221ae21d0c027002a0e82891c65d22330a7c88bc0f3059d444623b80d08f9b0cb416d8343064d0e861d083930f99443687e8a4f0aba297a87ec55f0ab6294a263c04901450bae3fa87f70f0a1f1c26382eaa1ef0ac413d50e789e6344e9008d12a1cb09ec13f804919a5131e33884c6a1c318ac02a50d58d1644ca861c17d21c1430616d90b786a20c9284cce5502f9424e7d78325034205f283ecfa70bd5413e3c78871206f32c443b500b9db21a72804c6631fa93f067e0869ca00b1e2c349912e9fc7040408f4fd38d0a1a1c5b04fd1a21a171a48cc00112313f36342868b12053f2e0d083589f3f1f3c8b04f9981da01e27bec10d05d13dc634686e90d8d3d9e7e890ca9ebf1ac434591e49ebb0ce48258fcb21953d668238fe320953d5e1d083930be93b3634984f322623b326a4cd4910753d5625680289e9f3f4c3674f4b879248f2689c69d102e1df43e08d129e4719c42614f1da53e1a8a69ec6ad1a793c6e40b86a29dfb1fa43f688171f8e4b8c34f4ef786a20be277ac11112d53b6696588169d9b127c91d4eb1895a1a0274fc49f22563f342604e5f866a4bb272ac4ad09d938b608889589c4319ec0854e1d895a042a70bc57325d93816346918c9b530054109485787ee215a6c0d159099135c67e086a29ad744d47e890449ac342341414d5da3821a726adc33916e9353e10685f89a9320648254d479f8e0ba26a1c6850d122d4269fc19b01a134f63f4881720951de602c87789a6f04444b148f3800223ca695c4f109e6292a693c4f109e62e72691c8170d39220600088809a4313248fe82ec9a3706c44aa4d198ba2491268bc19b039d344e261867105d1343e35891389a1b1ab434991329a13413c3514d0389e213cc59c499589e613d44ca4171851605c23a4c0d70e9116f606d85bc9a03037c6d4437781ae0dda67ec4a9248d1ef61d887bc99ef036c84948fb81de23ea3d3c0890f4d233e07c90f68b6300dc46744d189a216c267ac557241133ce2b2923e99e31a449214ced88ce4752675c2a1239933a637191e699cf15548ad423d852208f240dc02d1035204e342881299bf159c90a44078346101a10fc1a3043d) (ReplayFast.packedGroup 6 0x1b641bf81c10c9550b634885630d8d32e697390d7197150ae2b992b2a85300d406b80930c5e24ca28fc51f09b5400e07b81892005509e3458a14a84b15840be515f8942457aa11d1810ace141ca10c04f09a5507e2ec938e820b0404082854aa83b18fc88e406d81aa01b2a0dc56b09b5506607885c6a82f1ba428e8fc8a82b005403c5413880612f45204a93959e2a7c1018a92a81f07f40ff8b609b0b08b46c2528b8062503a665c03100d505269458149027a391a09fc13f029204f471e413f999604fc694541183da089a816c1f104a10e5e1cb83de9f8b07c47e242bba05a0aea1b3c36721d5503e117806887db0e3c22f83eca81b00b403554078022501aa05c1a302f5359604280831ac950262f993f0a80f00941ef50578312415c81d510781da441aa02c0430bea084aa01ca7512ce06c451c5401949a29142b98a42a7ff010409253fd81e6105403c53fb947a29e40d8896aa7f311a42d353f7886a3a1a9fac5610b06152a9f9c58108d61522971c563109d1bfe97186610dfd4b8e971869e95c7411457153f180a208529f7c7c10fc616ba9f6c47508754fae33f84e692ff4fac4bf84f312f94fae28084fb15fd4fa62ec8612a7cf11ac3218620a7cb06ec9f1c34706fd4ce619882c926714f860289376a04f425423684e4807b066c04580f1204d002e1c6803d001540460ce9010917f0234044827d117d4f7e0cb8d10a4c7119493142a5811a0a9406843eb88be0e3c1f553dd81f2061c0b941f384a207cc3104cf78b46063467b51219266448409553db883e03b42d98f18a7b3039c235844d0146005421d53d78ba6188a9eac6410cb94f169e2879aa7a7190431147418ac61d0297dd2fb0b514f4619a92fa8bcb15bc2d442078bca081a9e7c5d922754f362ad90e6a7970b4c97853c98aba1fa29e3c4230c414f163c493c385a60c4a9e0c3cd0be93e9e7d38120a09b13f48268fe6a77f142494853bd827204dc67d4f7d8efa1ac416987710fd2154c7be4d0b9a1617fc69651b1a36201b29ddc6ef059219729dcc67d05fd44de1979136a48f0f3491e50fb8c1e2e3237ec1d70dfa43ea680c0351a01475e8eb92468f4f06943d341d3865e074a2d8c0d90b6142b606b90aca43f158490f4b738d5a2dca8c9c56323253f4e3458fd2a7631ba418293b08c7b0a6431e401b8d0e006a955c05b25551e4e0c58792a19b00d486652a181064a82921c0431fb547863439242858f1a1c8f042c1858e0b0406853b78ab21fb29dac51319d14ece9998feca76314ac7cb513f81e24102325c64b227d0d362c6876685470a8c8e4434b869a0d2c0685325a64a4d8a6f7c51702cd34be6f78d2f0272391a9d7c04500f54eb6044808f08b94eae045808f0a9d354e2688d52a75313a49b284e6a74f2c3475853a589ce4bd633f82f896ab4bd45aa53a38baa0f142fa53a18cfa0be29cfc73f0e114e762b785c6a737068c068539988d6126a9cbc5d7041617da944d3190b353d3e19c8f4f20892e8e2808ba2a43f15fc8a14b49a43e2d242ac8b3ca5074a0c677928919814e56169938696e71abc3588b72a7270ffc2cd84eca7230f1425284d8a71f18fc31153618cca3f5297cc23921953c06045808d06513b4619c9360905b156c97c84430cd220b26c3cf011b0e3b429bbc08f26ed4e362cd84072717069419353898d7e19729c3c33906254e162ad85aea7072c3498453819f6e15329bfc29d0546188a8e3c5d325ae18fc8e38622a63302e498c4eeb8ba617dc775937d80a217d29bdc2b7046d403e065900ea63f19f40f3931ea1d302ec87441838342060a9bccef91a9a08b478f5377872600a29bac39326e711ac21d5371887611d4275463b8c761e5c3ca536f85920a0a9b6c5731a910e7e1cf843a8eff1dfc17345318f12203429883129a871a2c6a1536b85f60be49b4c2ab044d4d9e73e835d1cc94d9623c83fea6c70ce41b05361938e4684822526f8ba6459c31381e526352106043846310813b2e9ab865c99ff2c3434043f18aba0fc2114c22919fe49bc765535f856e097a118c1fd04614d760fe9044a6b706942755359958e1c5c5645341817602e41ac531b8c4e3d96322825095db2bbc2798aec9dd7174c31390730bed2c3616e931a960701840639340814b012c0524af195e22c342788b02845308a47754f479eca3d1c3658f62a6af11c424d531b85be00a278cc46f09352ef678c8d3b045a3bca5c6c2ad044d268e4d189a10a022e324d1c4fb09e6268a1eec69307b92d762ae85ae934f2d744d3931b177908a611782291a154d566998f15045a3bc29a9d239174312b416f8680973715bc6a44b3997422e6c59c535189ce13ac25583fea69f216417f534d85a63c72687c68b1a1d2e865d08bc709e22f5a5cdc4f709e62e6a9a5c33906213bae775926f1a3d4d2608181050d014d1e0ce8358874712ac1d14f67a08a0ce47b35345a41a412a9a1c5731f3d4d06062835905f935266a492b2a427080c909497ba68213dc27d897aa6832bb4281897ca58b4b1417352e584064b9299fc07d00a546f6243849923794cf61a990f497130ed45c4476f8b1232ea132c76f04c92e261d98b88891f0ec4918447f891e11fc06853398dde0e12949c6930ae64ce237fd2930bd5176e34085db0dfd4cee1e084d8a65718b499553398d3a459640b88150f9e)))) (q (q (q (ReplayFast.packedGroup 6 0x423c21a8624994f09a431186250cfa023c86b82fe977b057c88347b79bd633141168de082e31b9c32e937f1f9216cc36292e108de4b7c65c86eb09ba329c24d9319105e039c7c58fb70c3218748c5926d26821edc0b88bbd032237123dbceef0422094c3d8c7b11d4e364c8928e3e8f631ec43db8d85045a44947174f8b8d8a1b9c3468407063242fc17f91411bcf041c0bd4ca78c8a11bc2488ca701164e6a653c43d1dde11bc9fb8f8b0b364d3c42c81850cfa0b6c7dc86271f0a1134877821104a605c465387b10f6e361411691211c5d329e7538d93224238fa0b8cdeb194e2ef46ac8de702e237129bfc6e70d4e3f24970815702454c6e3178262a1034dfc322865c8a7f1b9c34686c70a7e048c84080530cfa177c2f0810b005142fe9dc908086330c649a050818d1a1a0493682dd2635416607f813d01b600b485f809304a6420482c50bfa17e1c52992c0eb02be01f2973c04500f14b76075807ca3eb0f8401393f0997347d48f5864119724b9c2d99252a53b156c6895257912a157c2ad888d091a22928eac56b07a64eb28e1c2d319e9202e28d880aa3070c2417c43cd879a32ca8b7c0c3017e023c0459380a2cb0cb478050f5869243d2314c08f011a18a2866c2d32649422e046808b05b63eba835c08d01160d4c92550038942141c2744d61899e0f826a7c0c3017e49342cd455189521542672c56b07a633948b74c839446156c50f4b01804a12bc743940b0a912b6e197826b05420ca40d080d0959729942ad8a76953b1adca1c4a8d8ab629824e2ca210aae287a4ddca210aaa288a4d2c55d14450b8e2e9802504960b8c89d90cf1f5e11dc0bc843a9343023404790ce933b0f646a7499984960cbc0e989978502039405149938bae082c8b7498d8b261b5a4bec339278a4d8a324d06b100d0b060f190fa8037321c4be82c109de006ca2a88fa828b1fbc94e866f0bd904be31586fe80370b0400d8159028a04d45fb8c3718fe00bc07b80dd00d61c1c811812e88f319e4675908a828b25f4160801b09de19d435d868d0d2219dc2008001137a515427484e708f205140ac8bf708123254078945d1f1e192432e90890c25261e07b812e828b13bc08686c302ce03a401f830d00f2314c0078045190612f46b08144930b29fc10089e892fb13bc16086770b72139a4bdca9d16b607fc56d4975a5ba2b2c5854971840227823e5c20113cd141633782e6858313bc00d810d0582058a0a2c5050d1e1a440a28a8c8a0b1a3c34891d485830b0425e8f8d19290b0662682c1003604d4277867709d2139c20a803f180e30dc06b80ed1e3203dc21e90cc861b1a3c021821303ca0844361803f1f2609fa160c59d061a3134076801b026a0b0484f803f00f22fec01580d72006308a186c59d003600e462682c1007e04d460380d7200630da160c01b026a100428287cb204604ac61b414584022c0200dc01b028a3134277801b061a13ec94a850128961b0c4ba90a9238603a403e897112f6515492b81c9019e25f4160828292fb1a3c14b497b8d1e1a445dd8ac104022d2a4bac01b028e2fda4b8d1c318b90c36a2694508037006c34689688037512c277868f0cf21b0c346869112e2262c4ca88531322263c25e84b5097613dca378987132e518c349856f0afe2634a22899320964bb400d881722ca1f3c4c2830d0a6d25c6277947312e24a54277869112ea0804360897b074a25f44dd9445134213f41d89183091a26aa4bec6750cf21b0c3488695225e46fc81a88150c5a0b4c7b7897d133a44ec12586330c820c944df8335239d25ee3488975040225ec4dd869528d219c481a497b89de512c34889750cea51144d084fd136e51bc4df943d25ca26749c7897c92e313dc25a84bd28e6512c33a8691138a51c44b89469287a4b944d2899912f64e3e125938e938b51cca3a84b5097a13bca349445138951d62779295097612d425e9473289619e4361946f28c615bc2bf895112d62584a1e904b22ca255aa39c68f0d224952a31c67728c61392a38c4ef252a1a444d1946f135150ce3169432a8df1b0487a8f7519d20abca2a913ea8db092c8cf546b8cee165427354698b961a5434f801b102e0b943f785eca4af495c068544d8d1a13eca265467813a0a0aa32c45107c5393e07384571c9d518e2068c94a8c30654688545f837a162c2e347678b2e1d9a813d455252a19dc81380d0a8b31a3434889bd0d1e2bc41018d279782349c5e84b9789ee51625c7cb971a4e2e3aa2ec67528b702340478626a8b313f45dd54578d1e1a4483654558cee514e0cf84e6a4af161c92b54518d1a1a4453249c589e613ec4e2544f94ca51360888a14a8971a4490152958cee4a52a24c415007d511e33b84e8a88b19dc39046498c9244faa21c3fd09d5510627684e70a124972a1fc5d90c4550f610093449973190436f8cb90cb943de11c90f6a1930b4c864543b9d0e50d60948548a867080c37f5183a86613dca1a4d23a306348aa10d42122e150e610086fea86f15ac1e984d2a86b134c4db53a7a74e00a2151c47d054550ce27b84a1136d50c62cc86daa717068c9c5527f89520e7a777ceef24fe341a777ceef045a08ac76d4eef9d9e08bc7774cd180ae016402e8cd09993063c0c38cc8a85f0a1c84e4e1383c6384a15dd28b045e0aea972c6930c5a4b921bfd3e50692) (ReplayFast.packedGroup 6 0x9ac13a806b0d2205941a6c041024d09d60d480a7059205a4054426b84d6029c5fb426ba1e2308487880ab05e6094c00d8c3310c6322c095826b04ea1cb463a8c5920620764148823e8157029c16480ab17d20d346358c6721e22ac21a6cbf918cd05563468309182a006c64240ab80d61a441648253069a02ac3d988fb17f230b48928bdf02aa4ffa5fcc68d02be0c225efcc1502be306a47dcc2f02be30023d9c7b3288d02ae3d980a7059202a45f18bf1026a062409887350f5a19640558ced17f11ece1a680a70cf21a3434882c904a61ecc18482ff11f62f8c5ef912517c247a40ab80630cee435c27348fb8cea0b2c32c846d082a184c03c801507fd218e6028c33224a307a3d9c67905f50d361a680a728922fda23ccc59003630421a6c0a717ee00fc20f9446814f029c6268c3701b61ecc164868d190e0c2409a81890156499c665413980ca04340b140a785921a346438309027209ac04487b300d619e416582c302ba029c0de84791f5e0d3417f848721110d361799011186a218c1a68cea88f31b0433b817d27e64a5423c40a7990e1a34164830902ba053c09c826b0f660b2c12980a7183e305c60481d911f6345c0c2819d1816474460e881b8e5a40c411e40a7990e1a34164830902ba04d409c826b0f660b2c129801b18ea30cc0ec80f7014e40ec396903111f6345c0ce8c3f047a322a09cc81b026a04e240dc0ab04a6206c6034c35845631b2617c68d06123002555c04b0d1e1a445554c23809e049a555c39328c920ae02381268f67196433a8c5d04ce188a057c68f0d860b2c846908f011247ba035c68f123a317401280110d1e1a4403590a309160f82035caab05921a34057806b0612053c3d98c9505921a340578309026a01ac0a78101155620ac164868d015e0c2409a806b02ae04045558c3f015630cc7d88cca9057102466587072046313461b882b188102be5558011002e007416580af211a308c06a8c010902028a611cc2d15560b24165868f123a314c0578017003a42346118c47027a03d48438ca69847121c0e740af80d61a440578135024502be0668aab002e0074035868f123a314c0808c3b015e33ac62380db185a03d47b98ca6815f19e417c406b815e1a34164806b06121a3c48e8c53182a1a3c348925512aa18f61008950815f2aac164868d00d60c240578c1482730b243468309190d02be09c8c2c80d72aac347891d01ea19e433b8135015e0614085819b0c7a30446118c45005e40ec06d87310e1a02ac035463d8586008c05786790cee042c0d08aab03360bfc11385fd034604d407a8659015618f43838ccb0f67036c626463d830a408c3d9903b187230bc31e8c34815f0b0c0574ca78156332a057c017003a19dc407909709d9029e05780a7032a42c464582f318d53056346830918352fd600d8c1a959b08045664aab85962aac5fb4ab180363052555c01100f219dc8504097812e2f7a4b3c15d029e2fd400d8be0905f4054054406b80d6050c62647dda1ae13b23d8c1eb23be0a02055c0ab08021a3c33a8691192a0f6c32c84490c4102ae33a868d0592094c0558409193a1964643830902ae057461b8c21189a4494603826b0c4502ae3d88bf681531a341848bec812f1ccc3ee872d0e261b04129843d08ba025c4038659231e02a40558bf90bfa18e23d8c4010596094c03c807d00821ec23f0c07900fa04d40158041007e4c9428990c5087a306c3f08715013230023f0c72f1a2230b23d8c03f180e308461b801b193a44940ad8c4c8d9b18fc9f445bf9dbe3bc41158d328a833ebc0d083248a7f16fc41744dd837a171a1bac96714c6044450941718dce1a3497081710d8e16dc7e486a70a3213743758ccf0d9a19746f587e10a7e0dd45de86e70cba191409187b104a615023d8c7b10f6d0dd634686e7197205c42db8fc90d8e14643f086cd0cba18fc31986eb0ade2aac13f824b1f9213bc1ba4aab8dce3f24366865d1bd614fc26e86eb0c8a15062a08aaa955f3bd450b4aab85fe4c7c1084541997206941ac926d0ba6084229fc6e70d1a05c436385b70fc232e4366865d1f924b8428c84dd08de4b7c4568283155602d405c849101da166c1ed85410a7d2aae34681710b6e3c6434681710b6e1b9c36385650d9a19746f58fc909ba21643f08283089642fa3f0c0e708b23c62366ccb902e21b9c34685b71f921b1c26e846f25be19640798f190aca112c6a7859b283a188486b80cb1b0a4ee22d6c5ad12a10c662ad89dc82e31bac3738fc90a32329c31f863302e216cc27786c50ade32e4346831922820dd64a883750b5b27840d889d686eb27842d687e11ede0dd455891e5155d0dd64f487eb0f421f847b786cd26c61a5c55543198dce3f2426e8ca70c8a1a3418c861b205a0c6c34043198dce3f2426e8ca70b661b1423792df197238fc24d93190b360dd49a0831924da18643a1437586ea0bfc16d83329c7f1914362846f092238bc0d281a324960cca717c59b22de0342653c3750dce3f242d986a708de4b7c65c8ca70cb90dd637386a71f9237ac1ba865c9bd71b9c7e486450c7e13746c2c68d282105c63738fc90d4e1a340b883750cba191431f8d8486eb1a340798375053e0b3c134941f1b0b1374a0841718dce3f243538bbd0b6611bc96f8cb902e21964653c0f306ea3c64653900f0b36)) (q (ReplayFast.packedGroup 6 0xa8e37282a28c8f191c55951a183d60c928cec9412402417a8ccc1b109ea4a620fac22303e9462628e84d4a253157c8ec51118abe462269ec6851a792fae2388beaa217144c2754c178d22305a884d05326c5440e94390b48deb0cc437786f4a17f01448fa50b99f1a058a7becf7d00a9428e25f80549efb0e9489788171efa2052850c08100ae0354938508985b6041c885508788da017c14f93fd001e33ac84a93a4a0f3056403e5055879217d2828c56b09a51d8604287609ac3013c6b05041849e07d281dc6df234540e6267812285570be417d82ab28210a8e15186daa06b0e44274500f86860b6c17c50078d0a41427e0c59322713ede10c907e9f6308047824faf866a24f27cfc56519f93e2e2c98f778952458a1c3d0cb270e0e1c8d34f058d161ff435c87f30f0a3c127b9c62d04061fbc3be8f058a0a17aa77bc5c90cc2489c3114ed597da19ec9fb45a1867234348aa8d5d1042168476a45a585a61ab436284ef09aa043486685a51f9d3b6e28091549d4f0ce43498ea71faa357441e85a51dab1e849b14ea78ade16848a1816b12f938fe90691549c3b20f47ea4e158ab644a23e1c55b0d161f0a6f5c4fd22a936d685286269b2719f416f82dd261d36360888a309ab741141768111143d353e16992c49a5f128c21a943b09b1345e27e8575249d33b62e98bed0bf641d4679464b869602a43254383879217ea151c6e507060e0415186d899a705ec0c081a30a911ea63d48ab71579024604882571b0d334659783b516612ade8ee87a9075e2ada3d4c7a923b933362e985f70bea01448394ccb8c822aca660c1dd20aa08f2653c0b5017e073a333c7ed0cce17a22c3c58708da13aa645c32f04960b8c8494c85866250b2635d4350e85319e0238cd298a71bb43634c478a2e1c82622c641265d31062b9919c960f18bc3158b068e8b189c14084770e8930fe013825105520c1a61dc20117720bb261cc43521d930d637393151f92142c8c54c338bc22fb2617c04300f5099613285ea985b092c1978280983b0804169903498371bb47bb4c178dda46625e7c68b1f052f36a0e941f1f2249a25e5c2db1ded2f2631f93ce975709140684b958c8a41025acc5fb159317dc20892d483a30f540e84ab18cce3dea395c4a122e24a3c269811d02360fec586872a927b08e41884937956224f449b8695179222849d94ab1927a305c7ba493d982e1a4c3328661179624f45e68b591592080417387810fe617b42f58ab10c562e542458baa977348442f64ab1876630b460d49c18d7e1b14a2f493f809a010c0b3493d985e1a4c34a8bcf0ba22b24347893f127a2ee44e0861107ee2e5403392d7247a3e345588d32977330cc3498513185e1a545e785d10d1e24fc49e861117723ce4558923c97731a4c34a8bcf07ee2e541fd893f127a13dc60e8bb900a2128458683ea98671a4c34a92d7179d30be3498695179e17443094c1d89ee3074616c4a11771307627784f7232e2ee260bcc170d261a5431f8bce95630bc41118eb115610c3e7928f09061e3a0a60dc3a507662ee42839196982f1a543238a6c981b15547cf85a70cc63f020efc02503bd302e0888a0e98132974600c11114192f960478061055a44424d7cbe51b2635f412a8d8c828f0cb41c141419a5e05046da8147199905060a0813b198126ae4d589af09e626ca5c6cb8d0c451bd61648380872f459c1cb86208293052437a4bf9894250da5fac50d22e11db63b682e697e70f1ca0d4387870e05ca5f8c24b0c4d2fbe01485e1049e2fb621a862697d70abc8e54be9826a048c9414be7820205f25ddc0df17752f965f28f0504b23b6a5f2c25b04ae3b525f1c1e323be084498e923c97c3012c9bb4bdfa076401c9454bdb85b605ea5e1c06301a200841ff4b1781da2c5a5ddc28d0e3d2e6614f9250970f06348e94b838c3e1a025c0c2df1c390fae3068680826704cc7d483ea8c17182c34047ad81ba4a2a1f7c7350f5a0fba58bc415282a3e2257ec08505221c7a558cff323592aae0ce9102936f20a483c91b8934f271c8d092ee9347269c4b3c9a31732140c27e89b690c718b443148fb96c62f0c6898bda90c718ac57e482f89f614045dd47e186ba3a823eecac706722a9a3d9cd5b17091ec626f86808deb3abc67781411c2915065c08b8309e62e1a13acb17161e13cc5824097812e183c30c918f073202fc03090fb0026104c2458f9128d64e0a135c0db207107be28b830883ab0cbc2a0415589e628d20a6caaf137d02be58682f88157254c4fa811113d502a63709430814f037c8844097a1f607bc313406b8592029c04b806b01522f944b380a717da01ae03580970d1a0b24055830902b22fe4606801b189502ae04b8c47015632140ad910681572fd4035c09700d61a4416590b927fe0534623409782aa02ac0d480a70592075404b86790d1a0be4184815f17ed025e030846d015e061420980a70596094c13582f30fc2104c0158185014e0b2c16480a917c6058409a85130262011c0278097218909ae9fe82f317d9075632c81550156018405386750cf21b0c33b82cb05860b2430891df0f6207ac113808900260754417826b0fba0be2135c15f02ae2f8c5f88cd117ce2fac5f08039010a03dc095872d0dea0e2c1c78bef15562fca0aac06b059209ac13a87b30d224ffc0aa47b38352) (ReplayFast.packedGroup 6 0x1b341788b5e83df12a4273833103de12a43628549086a0cbc8a184ed09ce0cc49228b5f1bce0c24289931896bf1b0c1f582fe931b0cbc36291430f660cc435f90651f960abc32e47b389521b1436186bf0b26263442787b2963b44248aa4b03866228ea4dac1b11445266e689842d943e04444ab440fa5c2103c21686c5065e436425486c30d7e266c2c987b32272182630484ec93370cc419789b516061b0c362840f0862266c25493ab163a2d7c0e88029161a02bc17d810b044a3f2a5afc6c5065e103c254843518d52d6e1f582fa963b0cbc4da86c30d8a103c86c84a9248a0aac2ca8de727ed26d636186c5065e103c86c843113660cc418449b389522fd4595920d18d6474c8c749b18d7e19742488b94933712a416e81ed05f5103e19786c5081e14248c286bf1fa232cc1e783bd240a05d4198899b1656006425486c527561b0c2f09382933746140869133020a15bc2c98a5913362d1c5928b5b1631266e35b89b11366266c823877b1ede4a94517499b933614045b549b38d6e26c4349921b143926c64da8baf27f62dbc28085a924f6411a207c6bf240a103c0ba84a9065e0cc4362926d163a4b0427785070a1a07344d984d9021a29644d88b5f27f62d1c75e85e71db12d7e8aa88170efa28748238b2516b72d048d68988936326c45bd8b6d176646b45d649b38662103c362832f163a4b04283850d039a05d435f920524da133c1c983df008a25ce1849283131226c44da89b3133650f44b94b1d895231ac669940709b1103e362840f078a2c749cb8b2a963b1b0c58e918522662cd62e98ba0963b0cc40ba840f07a61afc362832f240a0f3493683c507b212a49d586c309de2c742b785d314b629646ae8a2f067224249c14b1d8d8a0f3468c86c52286451420783d3078a0f641e684a90d8613b4340810720c1103e36286bf240a12a426c91930a1a0cc425486c30bf617d47da85d106120aaa0bac6c502ea103c9cb93a316562c748774b2b89524eac2868bf52522482258ec175081e0f649d186bf0d8a0cbc90283cd24da0cc4361830909524eac5819383161a174415549cb92b623ee51681b11489213e30c8548906b18cc5428a810d2e3d3a2bbd2d708323e3c96a440f82ea15dc35f86c30d8a0cbc2e987b3081e15fc2c885950bea420424b8419251a38ba3dbc3391ab9103e25484ed09ce103c2fa47b38952164c42786db0d0206846f3457782ea10f419785768c172c7459592a516bd15de2e985f7231646420bac62b0d6e1afc41a817509de15dc28785110a2649543058b4d24ce2d8459a83af0d263602305c62b106a05d42bb851324aa1adc2778511065e1afc53e8d1316e2493c9e588fa8aef05d427788350c5614bc19783310d7e182c51287b30a2e493c3db8a47139628dc53e862b14c20b4c315810f14fe29cc6f583391c7e2dd440b88210aee1e243d0838720b9272e3158a108f6f18ac35b88fb142218ac1978a25279629f23d9c62b144a495492786b711f61ecc9e589ca8c1720d40ba84a90a32048c3159255087a14541ed8df90d7e1a9c21e86c308821ea46ac874704ee1edc32e82ad1b0a0bc430549cb96c62f445ad417599fa44e42c884a90d8a272c3a1843909d20ffca0f826d04e205d267ed1390b2212a436293ab0b2a15fc2c9928d211a33f25d5c623092e2eaa67ec4a90d8a4eac35f8b85970a19724e5d1390b2615fc2b7862b065e0cc40b58407144a18ac4e58a11146e507419c939514f61e3c34b8e1c970b125c5ca485784d2197241ac43d09520cbc19886c50d7e2e14269918518d64b041c988350b26263442b9440906b1afc362832f06622e148c2843d095231ac9608cfd0ade20d267ec6c5095204148988cfd22653f4690f857f1fa12e163158509170a29fc936c593131a193c922526796c6493e320898c970b142c286850709de18ac53e8a7316ea15bc8a1816b170a2c7c5e8cb2d235a26425c2c62b22aa205c3c48b85272a28925c2c62b146d2dd635b924e906b18ac21e84a90d8a0cbc1989185021a31ac96089cb144a28dc5088339208e4c543bd883514f9272e3158a7e8f672dd45c28bd113961ecc5b082d3264d05d631f817501e64e241414175a83e0924122843d07fa50747c88f3107ee0fec03180d1218a1654376921f0ac200f40ba85c70052144c283812307b64cfa830c67d00c60f7c9bb81e70bed165e2cb906099a7334c2a74fe9948a3fa4529524b820e0602904c11b023a00a28e8c18723a144a6315912897d703c45f551ad836246b2580c55b241110c62188b0084d7062413551dda3ba3fb28c4c567231132163778c84a48715ac99d522b83d25022913c0d5281941a6164906880db00b4036520d8a1a4a3a808c2a1202104ee09d93de854b018415251f586024f928a2c563228935960408d64a3df1284a1145318d6214c28f4c05f248520b6344882ca3cb1a2491551df88ea4e32684c6af1a111e4e06f8792994b18b465251dda4f24cca8ecc33126dd474e16e92d88f7b15743de439b87220e6c26c4cab82a23442309c6210c4e11ec65540a381c6028a26fd18f09be0fac3094fdb809a3f6a8e8c0d7036d46e614f91c8a267047c091804f23253eb635188170fde20643428d472572199a691c55d076a13cc69147f18d0a1fb489987f10cc23eb28d6d36320a63b6a8d3c5932489))) (q (q (ReplayFast.packedGroup 6 0xe4c8c2810d06724ac486c8a77142a0b4c99389b312d11646254854b0ade509c3a1850d0a8e10d495845478d5a29dc95d922e89771b14254854b013a0cc451d809d14ca0cc419784a902ea02742b7852f097629dc5148d430d5a2b2c3f487e323320ce43688697150225a46238d2a8977350c3568acb104e1e1c5148a3b12fa0ce436986d10cc61994188829314ee020c3f487e3245e4fe40d681b31162299484e9157203a4f720bdc6ad0d8a12a40a6854b0ade0cc40ba868502f612ec2a381ef0fd21f8c2d386c5095205342a5856f02ea1a14198832f0f661ab40bd854703de1fa441c92b30c6616542c893ab09de4a343e1454782f60cc41978a19097605ec0a6833102ea151c086918509de1b143a18d0d086a4aa22a3c4bb02f60cc42a384fd140a0b4c30592a921b228b2305c6ad02ea3f3a2a3c17b06624f2c50244bb82f60cc451a417b8d0a1ab436284a9029a152c2b7874306620cbc3d9817502f612ec30588390fd210d494f44bb82f61ab436284a9029a152c2b7832f02ea280c95283391072208c4d8929f1416436450384fd0b41105e0f682fe82f71b140a68743065e05ec20b855d1d4e10d450e441782f61b14254814d0a9615bc20b92a505a61edc41c84ef0efa0ba408684bb230a297a20bc32f144505ee34286ad0d8a12a40a6854b0b2a16442b7832f0f6605d49d587e9235e20e427792b3251a2dba0a6c32f02ea12a436293ab02d605342b785910b2a04a42a3817b002e105c3428b210d5a2d443f4883925662dbe31987c296a30cc419781750d8a2d445078a23146a4a9482d939496a312a42ae8b51145e07bc8c284d922f213bc1d28a3707ba0154319911d14712d462ad8b511406282c8d691850a1a25525a8c55d09523a9c6418a1d230a13648bc84ef074a28941ee80550c6644745134b21882e1b0c254832f029a16546f386810b9204a43d981750d8a2c849538a790ab6299c8c284d922f213bc1d292b514fd2c8619787b314560cbc3d98a17082e05d459084ef0d624bda590c6b102ea0cbc3d984170d0a209c3c3816b27860cd40a685951bce04a425484e9230a29e453384f316be4afa20bc32f013a1ecc542832f029a04a42b7816b013a0cc40ba841692fb0ce435688270da21e1c3329386882f105c8c2850d145228ec50a897d257629da20bc6ad1a862b2c3f4882710721e1c5148a3b06724d849c3414d865e05ac04e83310f6605d425484e716de142428b814d15962a145d187b3150a1ab45908b8516a10536254832f09da139c5b78517082e142419881cd09de05ac04e87b302ea2ed49fd830902462fa40a68dc8976b1ab48aa8d0d102e320c0f785a116c226c45a54ba38d5a1a2c413878714764e545144b6f865e1b0c25484ed09ce1b1492285d90f62379c8b1931896b71b0c5ad47c38d7e2dba04ec32f070e1ecc04e4387895215fc824409d865e02740ba8331070e280c198832f02ea02741c386bf240a28ac5118a1f0d5a1f0c8d18956870f1afc3589205070e282c4d8879b234626aa1c3d205262a14bc8d1868b0d620e1c5278a3114be29041f8895e870f0b4c34586b121fa3e9441386b91f9e2e8c3c387a1021e0dd40888ef50d2e256419c86d120ba4d8c0c68386813b1afc98a809d1f912e8e16986891f4a1ae47e781f70f42044477a92d712b249549b182010b592e164d8879b1357255450b8a0f135628124d8c68922b21fa24d5c3391fb126360f78339190510c67b791ce881f373c9de8e1e87e719f4155409d8a22142c25486c527560cbc361916327ee10d42ca8de702f6494c34080110ba6434c6798271013a2e5431241ef9462156c51a417588624c544d8843103de15fc2b7832f0f66103c0ba84a90d8a4eac19886c307e64e5c4c68517251a26ac5bdc5d3261126ae33e82df261d26364c689ab14b213ec5d143f388620fcc4b9c3f7283a49a4a0f43f3886207bc2ca85910afe0cbc3d984a90d8a4eac35f83f30a2e4a348468b8487e726c40f7856f065e1ecc0ba833107e613bc4c643f3866207bc2bf81cd081e048c4d88431065e1ecc0ba84a909d20fcc7c4897296eb39c47308e6d1c0e202466d49b1891610c6254843109d21b14198832f03de26c43a1918f0f6615fc94685950b224eac35f908d24492dae7fc8358936316543d984a90d861afc6f3910126ca2d7c88290650cb926365178a5b16ea2962218c9b1131a07bc2ca840f095210c24d8c9b103de05d40b88a5893632dec20781ef0afe263419784ef0b2a15bc3d9817509520cbc1988b6b08631b141978431275610d4669801700220f84679827713612dae35b8a2f176a1a7440f87e714b61edc2d38b6a96f707bc362832f09de15bc3d9817509520cc436185d91742334c21a8a2f14b62dd63db8a1c96df423432e498d83de1b1419784ef0f66103c0ba83310d8626345b784a9086a174c5d08cd296df29645178a1d0ade2dbc2e88bb50d3a20547b792a514b52dbe2548ba12316334a4c6c6c5065e12a44c680250baa10c461a8cd2931b07bc2bf92530d8a12a49d586c310ae174c9c14857841a22b20f7c98d09521b142a4832f228613b41cc8063275607bc05782f905fa004c6f380cb10ae0fdc113485783de12a436284ed131a0bf4922860f10ad2d86802939490af1afc42b943e83df263425486c509da139c0f78515248a) (ReplayFast.packedGroup 6 0x54c66a41af8b122dcc2dc856f0a2604d470d901b0e5a1cc439f87130e4e1c340d7815319f2201c913843d080207b475c843f080a3b147c88ec083db3ef461141af9c36063c07f8c49026a373485c8173119e00d475c8557093e0264220843f1f01066609a81ae815f40640574129827e0cbc1298513201a457c2dc9181025216740cc81531cfe144c806859d2302457c2dc819902a6393c6cd918102a6144c8af85b9026a16740d7ce4720361cbc3a591d11d5d066672786c3035e066490641c981aa47e20ccc4a100c63e3c1c881990bb21a020ccc169026a0bbc0e4920903da07c40cc41c9811a0bc40ccc1991abe36846c58cc11b0506660cc81c919aa386c01687488393406c397874b23a23adc7508cc11d3906be0948e8e833306440c78e4c82df118c37c414d9cca38447458e7d1d2204dc420413f829a0cbc19886c50d7e04fc439886f02de1b4450b416f940628140b7924d142905be36286bf02dd05d6a0c81c90b8d04fe0a6809d065e0cc436286bf0da606642b7813f066a05d46ae924d145105d60a686c50d7e0664198832f013a1b4c2b781750f6e06bc8c086a0835f053436286bf0332162c198832f0d86027436986c9027e0d6415080c70182454c09181df0942465c8f78b0d1c9e1a0413e85f3102105d60a686c50d7e06642c58331065e027436986c9027e0d64157915302ea208c25091971f0a189209fc32f013a06642c5817f0d7e1b14198814d0da605d42ce82530f3a06bc250919723de46047c3810d2546047c00e8103027e411c3bd87850efa1e1c410879b22aa16f49268a3a8b7b0ce49ca93631a7216f4726413f943204fc73289b71c3504fe09f8d39027a393209fc35d027e425c216c29f05fd06be2c5817f024610b441181af0d411e762dc81998d7e1b14198832f013a053436981750332171c0d4879d024610b44008823946628c46c687b290032c74350d24d0d4110b62168dbb136e370a369c8010da621e451588750da1200644e88990da229c2369c2d3100216243698a67230204341748785104248143518a84900350642e381c9033a50c43698a670f3b128427346d3955e1eca0bac84d12ae21240ba896b0da3162436b85a58db62fac6744175a49a05d22c8c95f093e155c3c487c10f9e0c4438b853504720ecc21190cf12c905d64ac896902df2c743db81a9273905362ce809d065e094c288850f0a0e05340ba86c90b221a84349869d035e205c410896112be255c425884712b61b443c487c10f421ecc38b811305a60ce471f8b1d20ba05bc1d380df0b491a86537860b14ca1ecc51441af8d261a7440b877d1ab606bc4e2899b143d06be349869d10421e8440b87890efa0b4c19c904716c22c743db905d062220040888c0902da06bc2bc828d03b2223c3b04591941a28545058a070d261a7440b87c10e2e0ebc2468a0888ff0d843cd879d0efa20648a341758a0e143c288809d0d7e22040ba8a0d142e28545058a0712aa162436b86db055e11fc35086951976284a23fca0b0b2221cc40b87c10e2e0ebc504835708fd05d6288850f11020534283809d065e1afc3698a67143e299444a85890dae1b6c16982af066a208c0ba869d102e20843be87890f420b9c188835f03ee08e4158827d08e2039c1ab80d082eb1a540ba4823a4361a5465d8a628da716743698a6f12c2288449b8c0124351b4e2ab86d3133628a2369c7b30da6182a3d9d275240d1b4e16985570b3a344c77a81130222043c2c486db1096211c4ad83350b22205c410877d0f821e84173871706c20d7c1d380df0f121696189831102da076486e45919fce05d665d8374829b141c288809d066228cc5188a3b140a25642ab8dd6813b0cbc19886c50d7e02743d9814d243e15fc25d81750b2206642778a3d14762864502895905a6363497841998d8a1b0c35f94190b8e066c0cc4591829a06ae2bf84a91fed05d60a685910a2613bc35f86c5065e12ec90f816b0b3a1ecc29785a502ea1b440d5842d02222d8453341758b4a05342c8851309de0cbc90f816b0b3a1ecc29786d102ea06ae50b8a0310e221b48aa83390f6e2c74410880108d206ac0d787a101660a3482e4175865e1ecc0a6921f02d6164427785a502ea1afc36284bb0a1e15fc3618d470da6299c2af916d14b51b4e8aa92f116c2205c33882d1143e286c3e084c507664c2468c8a248da325ac4aa8b6112ad169604e86bf0d8a0cbc0a684bb0b22144c287921f0afe0cc425484ed248a0c242d2460ba89e25a22d2c12316b6379c84480b900fa4a0c4b44591829a151e2bf91388977141c7e8918082f713cc505414d813a0cbc3d9817502f6053454287b314f228ac53386b10ab613cc97b414d82f61b140a68743013a0cc419787b302ea12ec2a385910a121a1453c8a2b147a25ac52686b107e210d452d45918f6612a48c2810d2266040c2748a3d14f2285c515896b05a61404993921d066a1a545af8a828a8f0cbc362814d0e8612a42a587b30a1a4a342c844bb8f662a120bdc14d013a0cc4197817502f612ec51d854714ee12a451485a5142916468c284a90d8a134c027839327561b0c9c185e11655151e25d86c50952152c2b78743013a0cbc0ba86c314520ce4a13859109a60e4c30585470da22cac34b91d31501182e3628743095212ec361832f02ea0274514859109a6)) (q (ReplayFast.packedGroup 6 0x28aa0bac4f3144505263208f850c41031e320856f0dad02be811812a805b11dc21d400b801613bc016848d090e0274057941c80ef2b1c56984f7157100b600584ef00ee162c016900d1f1e400a03bc1af09d500b635f86c50662002c2778077005a333c0ba4077801613bc19783310d8a1afc67485c70b0e162c24c807703720d64274867f05fe0a945cc827080ef002c27785870d8a1afc24c85c70b1600b419880c1018e07c403b84e90cfe0bfc3a887c280ef1afc24c84930d8643fc00a910100ee13bc10b82ef0291085e10b82fc83e3031c060800b09de161c36286bf0b8e162c0f8402d801613bc016823d090e126424982a517324d4413880c1047a121c00584ef09264d440168499054a2e6403081f104e108f600584ef066208f413b8ccf035d09de00584ef0662333c275423d805a002c277832f06621b149da849304f213a433f8277047a0bfa13cd0ff162e049c0b142778d8a0cc4197802d276a1afc33f8b6b05fd09c6030912d23b609a6044827c847b0abc1ac4217a49a0c220a4cf97029107c615687c28293052441b41b98932124c5e141af89ce124c25590fe83330d84829904a81eb03d42fa4191955e299a0a8c2450c49049e0128015024d053e33e8e208253003400b805f025105360b2834d02d104e65d08cf1023e04e4586413fa6ca4b5209cc391241903d68a4820d0bf503669cb930e8167089417e40af9f220e7c274403781822c34057400b865e027409f802d02fe144c0058e7f01ea0cbc04e813f005a05fc13b800b04e6094c01b80d9016500de2898e111ad239ac01b81350b3a39940c487488167002c09f8513065e0274016817f01ea09a473b8e85052209dc6b28d6901e604d41988ccf029e05648dd8e8d1b8638442758f9d1c1a338ca3080590332035439780b31d1504a6093816681eb0cbc04e813f005a05fc289800b1c2239f409a859d0662094c73f812901ea04e467180dd057605340ca8131057e1cca0a6ce7f1d0a0bcc737822d1546201454b4139826a05640a98e651b86037c07b905682530a2c1448e8505e639ba07ac32f013a04fc016817f0a26002c70886c50d7e094c07a8ce302b2054c2e38e6526ce370c8928e851ad24f643d3814c81eb0cbc04e813f005a05fc289800b1c2239f409a833101ba03d474282f31cde20241168e650e1e333c0cb8e8c81eb0cbc04e813f005a05fc289800b1c22016409a8331066a06549b381310386333c39791bb1d1a13ac9f58f9d08da0bfc0cc82a51d1639dc2308afc8167118438f402d8a262702005c02d027e1afc28986c5001613748dd85c72832167404e84eb1f3a06640b58e0d026a4e940a78f631bfe396c7b0853308c232aa016c02d027e1afc28986c5001613748dd85c7283204d42ce809d065e13ac7ce81990166036680886591ee902ce7908f1f016638f2016c13f0d7e144c362800b09ba46ec2e39419013a00b42758f9d01b206647b040d9a37613ac23692411f3a108c31340b3832604a2016c13f0a261b1435f800b0b8e04d42ce809d04a600b49ec827104f202cc0c880d9027203d478781291c6504e67738e23025314cc2308151203503d609a81d9047a1d8c385872f0f5a406c66a81591c8d03667868ee51cae076440d901a81673d147a181930a6611842bd87d90e5e406c726402d827e1afc28986c5001613748dd9419026a167404e802d1e8a064c72684eb1f3a406c0cc87351e861f7c29984610af500b609f86bf0a261b1400584dd0b8e506401693a501b20a2c0c882b1027e1afc28986c5001613748dd85c7283204d42ce809d02b213ac7ce846d01ea04a40598139033340a41cc8f9109120914311865121fd04e69bc8e571a9a0fa477c41299cb235446928efa81eb0ac4152827d03c643ec31140b3810614cc23080b32542015c66a402d851604d46d68d9b029e05646ac8d5f196e406c06e873125421c3423084691efe36ac6d88be51b05002e09f8513005a002c6cd813f0a2616e4005819902d1002e01685b9010604a409f8513026a02740058057027206bc6b78dcd27b209c413c82771056393c7628ea11d2e3a9407a8eb903b200c48d987ac835f167409f85130b161624016800b026a0cbc1988253030e036c0d78d5f20361cb4399872f0e6240c410b874b0e1a06e40f88d9104d209cc6c58d7b03b241ec11e8d831b420a7c1ac41f18f5a0d746bd8da104da0bcc6c58d83045a3ffa0d7c5b9027e002c032851302c61234633400b805a16e409f8513026a16740d7800b0e62406c0f841af827e144c01681350e961cbc80d8cd50332357a005c59d027e144c2dc802d001604d40d781f19c36061c0db80df1abe09dc71e41af8eca043401685b90b12162c09f8513026a16740c78163035e0664197833104a635bc0db80df1b2209a46c5823d20c636820d7c18f026a16740d78d6f036e037c6c8826904e6362c0ec8d7a835f04340b181998e8e122401f400b826a02740f6901b0e5e1cc43a5800b0332054c65b827104f234740ec8d048333356413882791bca07646ec400b833207b40c780ff00b2020c09a800b02a6373406f81b6801732dc9ec82791c9e3534682800b1a8106660cc81531ab209dc6f44199996e09dc694402d8b7204a409f8513026a167404e832f04a606640d7818723a21d243a58035005a1cbc80d81ed9b76) (ReplayFast.packedGroup 6 0x76c5868155029e33c20edc08d011e23e487688fd11e207644834155961a00a42f08cf082930cc40ba86b10072002c04e92cf0d8a043499b917109de0cbc0a481db16462c940aa8b2c83b71b14197809d001604340ba803902924cdc5fa86b10d0a25545038a0f1422282431583f082ab18ac3f84149a66e23cc25084d927220f6443981da8073043404e832f06621b1401c814902aa128426c83cd27220f6443e891903b712845868cf1177e45240a7817f019a068c0ccc3ff09d90556198803914620cc404e80391466127c005815502924b240ba82d30d6206640fb85fb25ae17dc1d28a390b921a548f24199866200e4005815502ea0b4c8228e3f0ef61e1451e878710421a7434a84631471052601c817500160cc40a48155146e275c100934c829300e41988199146e0cc401c8175029228f4a1e89d682930cc401c86c5021a128426c800b013a4b2499b917109de0cbc35f8641029247ac36b867d0bbe17842cc817f021604347d689190c5600a40e88a2e83330cc401c8a3082e70ce40cc40398d8a043401c933702ea05cc13b81db13ba09c453186950d3e205c3be904503ee080410b42718a2e4c8c448889507ee4b544a185990c9e2eaa0edc09d00161b140868039266e475c0ba81db1142229453489e104e212f413e88170d3e198434a8a75037229cc1008bb9208909f6005877d208a07dc10088ad14e509c678d86b10d0a1df43e087e9208a09c438b427782e6027400586c5021a00e499b91d704ee076c69b427794be257c280823d83620ab210bc8ad14c1081e3f1879b036209f47ec41db82e600e40ba82d3013a12cc279811103b6145c4b08951040e0dd478d82d30f12118a103c6950d3a3c7440b81f704021f0410b896483b705cc0ed86bf066a1b6c2b7823c83b7044c279855b02e605d404e825303b6219c4ef849f05760b4c35886850d2a479c34e881710421df43c4880d0f424114188835f050e081a0edc11109e6156c0b9803902ea0b4c086809d03b6258478e82ad03ee08040d48a6b16b2058a0edc4f302ea0b4c78e8173007208040ed823d89e6156c7e186a283b71afc2b786d70db607dc27984b3021a1a6c04e832f06620d5c0bf81db24aa0c2473f85331e6618647c285f883b715bc279855b09ce250c25583f7055a06a47c4816282e7043400586c502e613bc8b881db14f213cc53341db821a1b14277917102ea02740ed84f3047a15cc52e423d86724bb20edc69302ea0ce4005810d0d8a13bc8b882d30d0a297c25a904b0d62205c40a8789101a3dbc18881af84723bda0b9c17505a61a14005809d04a605cc0d7889f14f20ce43498b1d0f6e45542bc8e3f16c2061c40b88210f1214c43d0831103b6417414380df0ec106be0d786a283731b0c9cb923d0ba24d4a0d7c175013a002c0b981d90aaa00e40868817103e1df43f390450b5e07dc005833103524fec28b816316b226120b9c2d3112e226c5348a7106722c743db91550aea2d840d681b3102e208407c82bf02e500e60ba82d3013a06e413b8039021e06bc11e8339163a1edc8aa857516c207640d681b3102e20840418173112e0afe3c487a1203a0c44a17905c847b2934538849f057e29fc11e86a2857f1c0c58041af837202740ba82d3035e3c740fb82bf06b329ac10089de857f02742e981490bf506be01c8113021e06e404e800b0d8a04340d78bf523ae05d416986b1093e1a8c78e92f7102e07dc3c487c119621c5c1d285e7057e0e9c1d7844106b2118e35f864f0db23ebca1f44418d4607dc40b868504a61a5440685c903b617e445386f70df50d662fd8a7a857f17ec52342bba3ba279201cc27703721b1408681af17ea05d404e8a5d03b200e453341d98ae61eda01cc27703721a8c41087a1103e1f9c40b878902ea0b4c78e80390d8a04340d78bf5026a094c15d833527860c441af80f903b20a1c08b87250ebe08fa15dc09d0016475c35f93070db50ab6351881f0fce1afc89e827da7a216a213cc7e725f509de362810d035e2fd40058a5f00161b1408681af17ea06e404e91d702ea0b4c3588a690d464bdc40b87c10e2e3c74138c3a503ee179c2fd8a7283731b1408681af17ea002c0dc8a4509ee297a0dcc6c5021a06bc5fa84f309fa29020d7c10d0d36002c36281af09de45c44d141af837206bc0d8810d0d36002c13886c509421364198800b039a0c249d7928284e30cc40e6852d03e30c2475741b9910206bc0ba82d3021a027436286c312c2256c0f889650372257c13883750ba23dac40b8f1d0f8207dc38b83a50bf109c67f3823d9e3a205c0fb87c1042f4c442fd41b9909a12840dc84d883e318f478e41af801634dc450810d0d8a1b0c52f88a5094213640d78a7303730f649c88b0d0ba61a020d7c00b02ea0b4c4b88f1c82eb002c1978a23065e027400589bb0d8a0cc450c8175021a06bc5fa91710a12286c35f8957036228840dc85a9209a1f943f58a2710321e8476d8fd914560cd47f541b98ade15cc51586db066a44f20d7c32f03720274510849f0016288c0ba89bb035e286c0f883a50e0613020f8c32f091628748778a250c5634220d7c32f03720274510849f0016288c0ba89bb1ed6205c3e084c116020e94512832f0ba606bc2fd826d0c4506e61978a1e82eb1b14197800b021a13bc8b88175143d06be319864126da))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6c403381cd043629ac10090450efe1dec19c878708c629c210dc1350d7e1a9496b9205024630bc6048cbc837300e4005809d065e1afc0dc8a23141e29dc35291a3148a258c4f08067043629cc96b923d240a3f240fb83a523ae297c2778c0b1a41086e10090450f021d6c11982190d9906e635f8331065e002c01c821b04e2155435782770d4a28a445b88b3037229f413c87cb1f4909e6315848b14b109de35f8331065e002c01c821b04e209dc13c91a31fba4b844ab895b109a13bc8ee82d312d615cc19c85910fc60aea13cc6bf065e00e4198800b043609c413b88810aaa28a445b8969149609e4532849f1a560a6c3f182bb150a4c1c65d42bb8aaa3fc214dc77d0f82411458081f725ae29f213cc6c50d8609e213bc27709de13fc7ee8a4a84ef06c413b8361066a3fb414d87e30f824c1415692e114524d8c54242ad943e4d8c533429b8aaa16ba13bc5550f361e7c3e087e7260a461c2d4856f19762a149708a6684e32854501887310de1a948d18a0712aa13fc0d893b3142e26ac1b69186843728645028a3b146a0b4c50291a312b233d40edd20514610536250850d029905b61c8859707fd0536269920d0436457a01cc16d0072076c8238785104204e4005814d1ed6297c27b86a2829b05b401c81db208e1e14410813900020b4c00586c50d86053445288030d461a54277850314ea1cac4b1414d82da00e40ed90470f0a20847b5813982da076c16986b10072002c04e83310d8a1b0c35f82710272411c3c187e704ee05341e68cb321b20a6c2aa855d14a10a6e28490d909423f3c0ec827d0a0206c42f284e684fb2574315896483b31034906414d8942411c3be879b11022214521855503b23f640a6895a83b3221444090470f061f9c19a8339149a1b6c2b781d9243616a434a89cb149209e6286872a83b3221425084ef0a0245c426981d912b509de01c816d04e2027400591d721ce076c16986b11f9e411c3c28821112a2244520827714c206e48978a6284ef18ac2458a4e827309c40b680390016027419892c904ee439c5168a3102da00e40ed90470f0a2084005809d06624b2416986b11f9e1b14361850919660f3c99b90d9252228dc315912f12362df42ec8138829b1434906915f03e2134c1c891d326c9040e28b8165029a008c2568103188e4daa13bc00b013a0cc4964827102da00e43628277079a28b213bd0e7146109c60b6803903b6411c3c2882104e2002c4508a45114a06e48978a7484e3002c53982710c56002c522848b14a509c60b681db05a600e4005809d1ebe475c250904710061e1449b88210ab21a8c2778fe8847b16c4815902e84771a1477e41db80160cbc511809d065e002c4dd816d0072076c11d84f3143d08ee1978d13143d086e1c8936483b70cbc19881db143107c62508bf50a1a4834904839109a5076e250809d065e002c0b680390d8a1b0c35f887910ea076c277850109fa45c4269895714360e9486c83cd077a2874512920921c2474c51341db90ea288443c84a11376076c4da895717ea046c286811d09a607c440b877d05d20b442ed8f8f241907c6286887510f21a7434a872b144d076e23f833503b6487417486930f0609e451541db8cca1a7440f87e70b52461c2b786db1455076608e84a1241a04e41c8867d082e48220bac4f3240d05b600586c50d86283c439886f02da140427e84f312aa281c5058bf519660f341de8a112412436450483a5094243848e98a1282db0274506800b141e0cbc5018331140a4b3c0ec8a1702da08f44aa416d9e361b0c3628039013a283443788730f82481c50584a1241a14343958f8f09a5052628481228073052400580390d360cc413889bd02da073429682770d360cc45028955036207c20b6c09d04e2002c34d8149007226f4967833102ea043436286bf026a05b411d81a902c6283401f8a0510e2282c5038a0f10da274c7b581ad0366076440b8821142e1f040ed871701f20e9401d83a7075e0454504872508ba1bcc211821b1819085e0c08109004a085a11dc03900161a6c0a489bd013a4b3c0ba8331140a283c13e8a0c82db00e40a4809d141a282c09a800b0d36052401c8271137a0274967833102ea1afc5028871140e283c43689d303b23dac50b8817103e208415d82ad0f821f9c07c816d03661c5c01d83a7022a1c9437985a7043715bc2b886db0dae1c6c19a8633056a08ec10d829a857700e4138800b0d3605244de81750d7e1a8c40b87890f9e44ac3ff84230ade1b6c36b8335062a08e432986270cf61822138c039013a09c415d8a0c84e3002c01c814904e209dc04e92cf02ea0cc4593898b036246b428082ad16a50aee01c827112aa00e434d800b029209c413b8995013a4b3c0ba8331140a06c413ec1d9055a285a13bcb4b1816263a138c149001600e4138817b141d09c60058039141e00e404e8271141a0cc401c8a0502ea00e40ec8a1684e3052401c827704e2282a13bc09d00722832138c517026a002c04e8039259e05d435f86a303b6205c07c87c10e2e00ec08a87252046406c72d41db893e1a8c40b87890f9e14dc895856f08461b6c7ce8335062a08e431341498d8a0cc4197809d001604340ba8039266e128426c81490782076c10bd24b02fe03340d184ed03422d7c1ff41db8d8a4cdc47984a103a213641e0917109de) (ReplayFast.packedGroup 6 0x1be037807707fa056c0f680ed00be08948e593a483db056c84380ed0c1e067c2dc865d0dde073a03bc3fd00de03b40b28513093610f403c800f007e183c2c885b12602017c11280d103da4f8c03b82830ded07b611283fd02ca144c24d860f0cb607b403b82cf00d61b1c225941c83db10f498081ec879b2a3453941eda3b21bda0d3c97512f5061602f815b0c5200a406884ad28a502660458d3e80df0c04307806f00ef00e41e6406f860a0c0411286091f320bcc037802b0022003c01f815f02b2054c09a860f0b2216c4980821900ca194435e86d90df21b4414182b1101e45d425484e3030a069c3698077156a2b142d586a10d8a13f43d48569158101de182807715322a7c27b85aa80ef154c182867f093a04d40f6810f0df601dc3a4809880ef16ac03b84bd0c32369c3658d9e8df706044f389df1a564a4c4f44099826a1bec04c87150e521cbc4c38e1b2176386237dc43d156e186474a8ebf1d6a1b2c4c241ed860a04d46ac81ed02621cb438980930132035c21e8ab71b9507b60f68dc11b7a36dc36580768d43356404086a11be6380c6df8dcf08d20a6406b87788da745d49808bcd087a15a42d586d3046a26f459c82010eba349c410904a8da3183c35e86d08df3183c35e82530da30b3c32e4651807e05640a9860f0b2216c498086510da24474339843d0def0a5c369ce991bb6389c8908d7c8da300fc2c8865b05051b166d28ebd224a394a350ce5d1d9236cc8928e008ce711cc93f46518cee1b1a30ccda31ca23aec8928df68c13182417883ea8c1300fc2c885b126021b0c3048281052e3172304c03f0d8619e47cc82f30022057c3078609196a0c9c88e821f09cd1826361859100d60a0a2f2c2551ae916f696b83e08b630114208807907221044022945700be02d405e8b0d07fe088c30685968b23010c2c88f988b57396c7638daf224a37fa1f7c3ef0261169e04080871acd15162a28475073d169627492d50cfe165a2cccf6909b1165e98993a68b23107c7c681e3082a4b54a02458ba412135a258c681095f12c4257457b988e12ac7aa44af895e00a22bcc4eb0952166a1f7c46707dd14de02182128a631b8c2d2447797e211dc89d45198092084a26ec55d13c112d635686b116ed11fe0ab903888c74f749cf802e8883332466c8189198d105e2f082490c450fc6197824b04fd0f3635f912286db0234656431f83420c7c6f343158d22438a09fc13f1f390afe27b84f315dd0aee0c681971c3d0ab68e68aa103fe080456f427794ca157c52c41db978e13d45eb402f805e036c0a1806883b30214143871e83731b849ea40f581ea4e5c91c419984964f5a0a7c62d056e07fc13240c7818e2ec43178b10818f18b43158afa813b10d488e4039865e002e36286bf013a002c01c81b90332076c0a792d114ee28a413b8a65018e0ab40d881d912d10ab608690470efa1e6c3c187e714ee4b4435f90cd06c22a1419a86db0ade16aa063ca6f145245c45fa84ef12d206c4156879f0fce461c2d480c715090ab60d88fd926c60cd46228a8484ef053c197803914521ac4005809d25a2066413b82ad14fa3ec44f342ad84ee053c197803914521ac4005809d25a2066445681f71f4909de0a7803903320cbc51481db037209dc53e82ad03ee09b42e993d727a620d2156c14f007209dc4568a7c84ef09dc3e3809d029e00e4537849f001629dc3158b0122b6296213bc09d029e00e4537849f03320cbc51482d30d6206e4540868b055a09dc53e42ad8f0606640a7832f007228a414dc2d305ce09e60fb88ac84ef22cc45b85cb0c5619cc52c8697150a1d9c622835506ae4212138c697042f15cc7ea41d9894214340a681d909a5053e35f91a304ee09c404e800b0d7e0cbc90291d703b6066419881cd02460a6c13c8401029e287c4af81b109fe019c10b877d208e356c0fb820124aa17ec9d78cfa842f06c43cd82070559053e0cc81db065e1afc902827104ee0a6c0058331039a048c13c82bb12ae0b4c0a787c90f0a0b9c0fb8201115a25920a7c32f0332076c35f920504e209dc14d800b06620734091827905762134278849f0002100438b8b01074a259404e832f0bea03d410b814e857713c40d88067260a044439d429b93aa25448e189dc84f309e40d8829b19ea13d408882d31b9a145450d429ba62a290213cd31512b509de0ed8271013a002c35f920503320cc48d18a5d039a048c4b081b10222373a138c09d00160cbc0cc8a690d7e481451186bf14be09c48d189630f6613e498a8a4484e3468c69b41db813a0cc451986bf066200e413881db147509c635f827109de3f2401c8b0284e300e41988a3b06620cbc0cc86bf1432468c71687b284671abc3588b1a833308cc35f8fc90016283c1199315140e4b8450584f1013a283424f886f10e60cc40cc8a0502d64b3c28c812312aa06c49f78b01098228441d285f5029e03d20ccc2330372002c04e832f0662066450286bf2346255498a856f0212283c0d881cd1cd10666119800b06621afc0cc8a0f234625540d88a04833308cc98a81b90016027419783310d7e468c0b881cd1cce04260c0817f021200940668198846700e450a421b834605fa0dcc09d037200e453786bf0436468c4b0421b813a06e44ef86bf007229bc3528a43066228cc0058a69141a0cbc51082d3026a)) (q (ReplayFast.packedGroup 6 0x22864f8862f147d131e263827e913f1d8467844558dde115244ec3c30be922669dd87df0de9175e2eb87e2912b0a7ca0848918922120406846db817a03340e744558662115495b458f86ae163c36d48898b221082442c9c309e626e2440c62b279121d616d887490fb15843634875a3420bfa439c1eb23b609ea437c6ef08e2196424b80990709219e251856318d5218633d854890bf12a42ca84ec90bb039c765485589422152111c22305fd215628484d690a71a44251868089ab1a440f987a6890b121426a484d86aa0342424c04705050d3e1a7835101a1136e01c828089ab125c06844d38ad6136c26a84d307821f8a26dc56b094a07cc3f183d509b5211e13d851904fd138e33d84e30c21183633d860d09d920de8f7883690831a4c2aa857323e120de1ef900c9057128c41543c98ac20f220a3c343028d20d62ab8a6a8a631b8c298461584461852151c349054520ae3489102868f0d1c068482787ee48322edc4ab0bb512ee2b384ba9047461c19a81a92671206e283900c8ee711a43b948118da22932006c4fb0019203e370920482531b84320812918892036559864d069247dc90786fb26711b4e2e586950da5202627783a5021a45d2369c6851ef904a6369812885470c0415145318a621b5a082c1052265042e08581d10051201e522855d147d201605d8f949003193c36e47ff9532080c54447f1a37e2cda2ccc2cd030b1d9c0c24001800216621b6c00106d9026600080988b4b00042d244af800212ba298c0010a61165e00085968b1700042c5457b800215ea0f8c00103e1055600081548fd700047ed47e5800246e23f1c001241103d600080f4806f000401b46138002184a06cc00101b11f7e0008bea8547000415147d9800236d2395c0010e551f2e0008d928bb700042ed47c980022e520c2c00103091f0e00090288f6f00045f047b380024f823d6c00115b51e9e0008cfe8f3b00048a44787800238ba1bfc00106fd1dfe000913e807b000401e477980024dda3b2c00127051d8e00091bc8ec30004586475180024bca3a4c00125d11cfe000915c8e77000491c473580024902399c001211d1ca600091c88e3f00048da471b800233aa387c00121191c0e00091268df7000484a46f980021d42162c0010589034600080d0890700042414029800200a20f9c0011ed105a63208435187207cc1538c448243157c1da81690cc2198c91481208d8b13ec36246f78c823dd2369c2a703e615147e24129a1da04a49e946d18002190437081b923d61b6486b86d68d8b44a478d4545873e151487945339ea63d342998e88893700042e984350c4e093c24d84af07ae43ba350c3d50c11126e00093f702ee458c21a8565091a124424d8b95049a189232dc00127ee458c21a83210c4a12443a8465184964b1c5f8413982721ab4526464b87b2496426c44b1800226842e98141096233b209cc1390c531b8492744b197da0f5c127831b096118665c88b891739182600083df27ee05e45f745898d0214a600090a4879300042c1920b0a6205fe2c191aa8283159436341398d5e290a094c5df27d9032606e8bde818b0c840bf40b786e22aaa000d2df0001005e33f84e8801b044490d40019102005c00683010001005e9df84930251003624980c5016e005c00680c9026a4efc94b40c9a77e03244244129914222cc93b88910ab6439c43740c98a2e04a2030c56118a5017e2b1917e8003018402f800124a60c22030d24d00c1018e04380831c1d0186000830900bd006622c86c68003000428b88808003006430c888100be0c147e6800111aa230446888d3225e1a542e58815079214a493988c50d620b4c3b8849d0281000602f83051166000400c888100c6018489788170f9e03244a1920d028212a496a856f125a127433f893905fe155c29a84230792192a064c0010d2a0f242c4886e8003006430c888100be0c1400089471202252ca1c92950c5a18ac06488eb124a205c09c877d18364a6c294927312251626440805f0a5249cc18285cb040216242f5862b0916249c60e89088b131fdc3f98785103a4a6c89789148793124c44040c980c61a8c825894d128648342c48629126100664568881001a006410780c90cf60502064c0610c120bfc440868f0192018c34085f50792250c254803924fe16dc325c8590c41182630488808c331864440462989e6228230cd279092614a2304c67f028116c635793b68a53018c28b928d128505a63158d2282cf18ac2e58fa68283018c092c51709d1017e0a0805f024a16c442a41259102018c0308517111213a202fcfbf024a240c092814110a6017c45084b3110214a4094405f824a0504440805f024a0504429888109e6156c03185171286059c2b7810d229d017e0d4885300be145c0b441259102017c092810d1bde12cc93b41259f7e22040a0860909660494094885e824b46ec2b7806325aa12cc9e688a10b1204a40318061002e003409288611bda377c6fd885d0bfe3522304c4ef0a2e143c42f929d1141050609a888100be005c00685b1024a050428792808b634efc44045aba55e19ec8b1416780be059a24dc481092238ba1a5c6b71a410896291917683db175c0f185f681530d5c05441858c960d2c997407780720a0a037c0ed00de010403c406f81da0ff4307807700de007c00780c10309) (ReplayFast.packedGroup 6 0x2bfa5e8c1fd025a0bb247cc8ad13f62f4482588170efa1a4c356868517ae2bb45d890070a36278c50888f903fa328a5ebc8ad13f62f4482588170d5a1a145768b0917612f464568bb8978f50cc50b4bc58d5a4a7c8f04abd918a2af25e1c51b232626e48f04bc1876a17c25dcc90915da34f25dbca9d12592ed626e8abc96ab34f4a1c8b54976734f4a1c929e97634ab43f44bab915a29fa5b6d43913d526be5b689ae975334f453f46698c5618bc4fd44d58d1e47ec251919323a613521d7c55f09ee0ebc3344ba78c664f1a5cec9a10bf622dc1e2458b894214342c54b098ace05345ce46438ba6189c32193d68f3b1abc58446698d0a19a440b869d0cbe340a334c7c10cd1151634085450c410fce33d83f2878b0f641e2879c974b0c048074ba386e20bf20fac2dd03e9176e2ed80290cfe0fec27649a993520bfa5ccc4a1173245c25ced1810942141c5ccc1df27512e5e2e98764972b0d0c17f4b918c5e2822291c5230b1503ae0758282971f19049eb4b8d8c82459c314937484bb09746bd4b899a7a285a3a2cb4109fa2cba324c32f04961d120e4c64903912e164cc804b18592df609c880725ed2ab63578a708cd319a43f449c989e627224d4c1eb2615252e4a58b9309f626a23eec7dd15591bc6378887c8e2f13dc38b4b6d8c5618b45454ae796da18bc5734abd8d261ab48259007102e26bc8f0862b15152a462b0854a935f2a443178abc934b269450e40c3817e023405a80c10186494480a89ae96ef126406849af811226ba0dcc70f037126be4d78eef117d1d5e854875704fd109e2ef8641084e43b25b7d18f24ba18925b5c50d22e92d867b684e696bf10bc0684b5b83aa05f232ac15f1ddd194e32a865301a116b64f189e113ba04844ed42c38b5a3aca153c0bb05860a9c263845904fd2d66537855914b12d460ff8aae82cf0ed40b34ae59d32389c09e8d0695731abc3588ae48653092c19446199572186259bc68721552cd633d85df07be1362595c999008e30b2593c5c922952c963e4862296030ebc1d98a548dbb218c58044278dc24fb421d86dd019a109a591c1b113f12bee8fd8afa964319845574a638b96180a478ca6315a520064788a66863f0c7c4004b1d8ac63f0428491a682531b84320862902512c5e3708641025304a436b4b0d93ea155c4fb4b07874a265257cc62b0c5a2be2433d2c110cd2c0e51d81b114ed2c065d9862f16252bfe5838ba895f714a44294329865242dc5f34af18abe4852577d18f21661882531c02319a5103e2078a6319892bb63178a54956b33bc55a8ea895b7177c61f89ce95832e3c5cb8d26932f265c13d4ab995722b045e04ad38c4e3d943104ac1875e0ecc5d84ab987620ecc5d34ab78ab6257a55ac4051d552ac69b293ea955f1a1c83e4aab804a158c21c8cd2832f065c7404aa3a8b6165a4e7c4330c4d272627d89c883b7076c4e74a99886e445241bc50710363fcc41b4a97a83e463a207d27d081d13462688d52951b17642edceb10bb600a2544c5d919e129d601283e08fbf067c81f43818fbe0e02531d3bd19ad226644c83889493159c3364a27944e188251cc04f07c122669078898944f112c9cc41cb9e263c442028d1e819702ec06581ca89a313446a24a1981da01f244fd36905f51e763ce889e86bb0d740958e2a8ff31fe434f49e58aba156453449cb943a156451049c3941a155c5054835906a29824e0c22f0df926fe3158d3c937b1a7c333c81710321fbc33349bb807e0a0a4c7c10d131d264e67283d3132608340004281811a022414049b994121564506498f874a017a480c9010d01262e4c584f3131d26de82f8143046d267e7168d8d133d26d62028d32936745845034931926229421bfc30106fd048627981209337197c4cd473f913a1cfa062c1a10189194619786508b1f1b8c2c7489d8baa22722d3c0830b4d129625292428e571a4439547458e8a188a333c6870ccd1bf602b8ffc80b7016c37e49b180ae46c2132c62d04c926ae2aa8c408f5b02243d6437f8dde0dfa416c3af1059266e3598ab081230ac404849958aca34ba4c3c565287525f6078902692f71ac47d242bf857e2bc24bac19b0e0525c651b8965036229ca4b5cd1b141d258e3769140857f2bb415f84fd15fd240633f890127e925367f9804f07c5252e27b8503137d143e28784a90afe44c24a3c10d00bd24e6531855b14e924c62aa8a52925b282c2af8a08924f05dc492854d0cfe4e2a492c1770a9d246e24b8184923348fc5d28559176d22165e284f317a920be4178884922b299c2af8a5a922728c42af8a2e89bb13744ed490994c2157c52a48f38a46464a462c8c513b90c6647983191581213e2b0884e920f393c141490381c609fa433c867230924062c1831f108923f628684d28b2b12842b185490a9e214c2ca8de691f329ac2ac8a548cd319a426048f38ab62782478c55b14f1131e263827a91d7140c27b89b8909f19ec2c1884f02fd0dbe0f5836e9113222493547e19e161f8478148d5a2b2282a469c0a906aa1212468c4ad275119361aa80a911210d561aa864d265d13561e284d4918b157c4ed48c18be6165a1b7c227053e09ea1b2c36506dd13562e883d909a922c665985090ac622c427348b78d1e2cd2459c1eb1719190e32187189163069499048a78a2e2296256840d09d1))) (q (q (ReplayFast.packedGroup 6 0x43dc82e42d9847e01544568a11152a00e42a586f70573289453f83390d263d7487b8700856b01544568909142225949818a60847f028c4568055146d08ee01c8332835f163c32986d70db216344264055835e08ec02a82b88477015411f81af056a0d5ca1c823b0d621374404423b934a0b644de898f04750d5e58c929f16821ac480392f70d2a14045a2874513110ad615a80a300aa06bc1ab83c8863f2c742c992e3063e2a221abca5b111a06e662283570ece06e21e4c33315da218a11fc23f035e01549168a5a85b3272c40486af16d108fe0d78055014628242c09433048608fa15cc2430b0106be15c81af00aa44345298a5b149e13cc37086410d461b5c40f856f10610ae60d7910d057106be02a80a305b224b448994331006152c0d789150d6e2874527883f02fe0f2432784ef14ae428c910454b85b6152a0d7d04b102a3dbc34986b50d0a287452782d31eb206bc25c877085b3015415c82d905b6152c2c0caa51411152e616899922d244dc0e987ad002206840be942508ee160421b886085b30b644de8a1d1412293c358823b097a4bda16cc6f70b590ae602a86931a7a18b415c82db05b1146e89b8fe103a50b660518a2f13e644dc0e9833505621c0215ccd3d056b18b402a80a3047f412c41087a1102e1df45178a1d141241749b18f5d287a411406f901e80ab08fc02a828786a6311202ac23f05b618ac1438559056a0ae4a1982d900aa0b6c12189f713fa176442942d9a86615642ae83a50762090c4fb89f9186227c215cc62b142e4a7c4dc904b0946205c3f782b90bd2172442942b9874a0ec466f8a06856b2edc4624287847e0a1c15a862b048626f41d2823b021a017ca198d3d0f3a202215ac62b17110a1e4d7862b1a7a50e44de83b5158d08fe31582b5287208fc1438559118a13744ef86910946213c48042878c560ad4a1c89bd04760e941da810d13ba0a1c35882d8850f26f41d2823b021a017ca1c88090d5e2aa211fc2b50c562af437f81fb28722a6c12982b90ab2157c11f89d50da60a1c405851b254e152c86a480b94e229b42a5cf5d067208e44098633287d146e315943913aa1b4c348855323f6128c4ba854b0a36202ca10810d1eb22a0c436c5d90f4d152e315943913aa22b443384ef0d46205c40a87ef1ede17a44c281af9eba0ce40d74287874a206c95389e5128e3d6211fc915143e223c44986931eba0ce40b98701050e08fc976881301be40c4234818d0e390ae63159439137a08ec1d2810d0572017c5b982d9962e4bda15cc62b137a0ed469e8ac6856b2af454d825313a61b443158a03135e2e242a989b910e221b450b84a320960ce40b9881710424bb440987890f4215bc234818d20ba152c15c82b502d61c749c3917d20620b6411f4a9b8c56028c1998a9b28722a84576862b176e2a1c4de81ff076a2b62550c62b287226bc3488b0b142d2a6e5508a9a962f13bc8ba4aa1a8662742404c9bd25ee202411d4a9b81460ccc5508aed0c5624b44de83b515352bb63708aec954326bc3488aa1161718ac69e855318a64a7a4d7c62b125a34f44d789bc957b028c55e862b28722812576c691285a2c5a573c2392695109e21393d2957b028c4eb48f3941a23cc50549bd8d0a26f4330865f23e51d163a284f3104e2cf2555cbad0c5e2c2a552d43313e52a5657689fa951718b43158ad6900727d42af89f2847708ec32f866b1005126e4d0849a939f1784820497589462aaa498c9e51261234601288d083eb17740fa48f98bbe273a458c4a11161042e252810a89631a3c258472b8a1a1caa3d6c0e50f5904162b1810523092256055862d24a9208e44a82fe8187003c061448fa3b2483c07381848147332c051848f11f2296c4f4862b287116b63158a5a891f028c5d541e18abe0782121c24b13322e145958011002a017c0e3867d16b645a20e3cbf108ee10ea051c0a311f2123c456906923b208e45458243038e16b46428abd0c562a944ed45ad952a16b20e3d04b103e1f9c40b8789255a071c6428d3d14e609f45128a6b0a02208c865424384860d0c3e693391f5625d255ecd3d16aa13722d6c5ad154b50f450e4a8b891e2926180889883c318ac92d40a391f2123c83491d903c2028c5458abd14921a4c4ae8ae709f60444006900b04022a92573cb67287a2aea55eca8b091e23e45248a958c5650e44628d3c9517123c47c906923b2078405188ad038e29263488a48838f49547ac8a248147090c1a187cd2672028c0cd81c70e06004488d846b02fa258c2c086770a9107868ec8747038a319c0f049bf8c7e4eea4d7c3b516a523e647c8a16828f0c040a348f9891e23e44df929f135d26fe1988c17125a26be4df8a0891f322b4508448f915a23e424789af0dba50cca1c8a94950f266c5909006935f285c247c8f9115a26bc2478a8725ca2ed44f9862b17652a1e2b392e50d222a1c545943d1f664542543d2e513a218ac9728b6c891f23e4543848f20962f1440b448f91f226bc5438a092096205c3f786ad13a648c424783a51786281a543cad70c562db454349af91f222b455e89af25ca2db431589f2935f2edc82588170d5a47844f548f9915a29fc45688f913f6412c40b87cf0efa1ab43428bb9135e2ec44f18bd1142126be35b89af0c5e1764a0e8b4308464bbc9ae867105a22b9c42987cd25d6) (ReplayFast.packedGroup 6 0x4adc18c44078aa607bc7028acb04ca1b4c20383cd879a50cc46a4407a3ae4434364849a87af475c886855303de458c2d586770cae1b1a132c3d7079a154c0f78e051596099446a43d7a3ae44342a981ef1c0a2b2c92b85bb1002412c40a8f6f19da174c5f6824922e60f5c2574319a5ca0f32132ca9d063107be46a844b03de101c49c910d087a0c6415b81fd08ea0f342e5894104ca1fdc3c292ef05da0b5c239447583de44341ad825306661afc25891d688e70adc3d0875d138e417c11b8143031637f42ad837683df101c0f78331065a2354641831905a61b4c49c92ef0f0a20848978472880f101c0f78331065a235423a8647100111d664186d30dd62b2c9a281fd063111ce3758aca880f101c225c0390da5101e18c825306b60ccc23983cd0422112c2ad88d50d6e50e456581fd056e3dcc3ac879b046e08c41af806504320cd46488305024634dc203444b84a60d6c225833288e7094c1ad833305b61b0c8eb85d12611112e46a81fd05b6094c52f88d506b61b0c35f91d70d6e4c242e883cd042250e453291a3039a2adc0d88e98886f26cc52044079bb633141158de087cb05740e6434b8ace147a1a1c85923be1892192c5d30aca10d4254849b11e10b36088834b07c90b160749078812b4cc404a41478f9a467c126824f05b64594a368343065a0d6c3778ccb0db208444c5861d086e101c01e82cd058a02640bb81470896028c18a848d23ae0a5c091821108e60c946ea8191112a34f2239c43d18be3a6c7148ddd0d8e44842298d7e88971bbc21b919f049a1f3419683431316187401e82cd0132051c16d8ccb080e187ca3686d90422093c375835b12f2112c1928cf10246182c6ee444b8dde3154363854308960e7c7c884ec807b1bbc01e8384864b0c2c19f8324880f4594196938b16ee101a19fc29908d2420c365863a864b0a641858c5b0d8e150c7128195067e1e543cb832508ce3b842258f90864b0a6416d86390bfa0c9417f443793161f34066847308ea10dc84c498b865a467c12782db283a0c945ca46d9a8da3baca3683a10dde0cb495b87cd0a861b6405e849108751b66377832d256e1f342a1946d07420b6c8b286d9019a112c21d46d98ba61b641c94979952625e4a0792d315b92626377865c92f32b3ca078b108ee7069438f46498ba6092c2fd864917da2e12261c55b022213d410382938efa1f041748671098505ce66693d681bf0ce460e81731eba50cc40992ed0e02037c0c682930ee525be19a86fe844719fc111496d967641145b248a18d3e412c45049478b6e4a22450c695173d208e4508d3d1499200e106820b005111ae33e882283b7196c0ed439388d643bc38c90ef115a0144347808f07262e5a2ebd3390662175a3ffc8030ffd24f657c8aaa89a343fc26849158cde2b9c77b49138d124702481c68b2121240601c90eb0505231640b88150f9e3dbc1ab48b388961b1a455c01114e903ae85480eb00f9223e0f984d690c7365c65784051b29017602b805d1a590f46721813d080a39121dfc3d1077e218c39d488d8e060a0a192c1eb26d20c922cbc7610b2d1cfe9cb8029041a1cfa440c7610555218e3e48037044d218633d899d03e5175e48184c6844b4f0411293a30bad214e8e28b24909f45ec8b3484d8ba64b0a421c1e3116520fe25185630ba6214c4ba864b0ec120de2fa85f700a2165a1e1c3c307ae1d82175c2eb0be120c621187d890171a1c4404809a83e32d43664803840207fc56a46d38da627e20f8c4a123a607c236bc6d712da08044bc47c985be0bea3d6c19f25ea13b23cec1df09491dc61d98b3c8e8b1a1c2af816687bf431c1ef84d6879300e40a883c88dff0b6c89b413f8bbe04fa194c32f06511b8e16d8353226d1b6659287c9049a2d7c31046d7840625ba369c55b13e911760cf9320829b43642b5814c886724744214021801e00841f093ac84df15ac47c83c1086609bc22e46b58cfe165a134c08d04d119a621980288cb72724599419783e616220c9c193032e382a0c9c18f03263922329c64f0fd50c1e1838623049e00a2328c98b09f614045a5464f804e36a2322c211014517a63168b508b5b1bbc19883c88b270e942f6458d9e8217fc77945818d0e18b41018f78892b13dc27e8a5e82a310d42b2916f09521d0c8b181a30cae054444844278ade16aa18dd41f06362a221e5c56522de0c7a1e4c565086a050433b86750a923a1c95781a3058f19144484233a59e1a1c3f482c70466080c55c43af813e0f2c6794357a8562e9c91d431f886a2fc4328867b0cb50b861708f3f164e2652170d2af22c60b663198b9a85730ecc38b42b583ee04ba11fc423247501564568055035e29520dcc2e1139d06be0d78055115a0ad495681b91a7a29fc18f8a7314d61abc97b90070a0213f434a8965148e209c53d41b9847e06bc16c8055115a22ac54a8039048606e415c4105835615fc08242d9915a015450842b5835e22b40518691182e00e419982db092620da0d7c2b505b206bc02a88ad121234f45398a6114fe13cc1d792f716fa1abc28b8fc114d506be16c88ad00aa242469e88ab14c229fc1d786e3035e125452342d9915a08fc16c8669007222b40518055142229cc53084f30d46205c41087890f420f2451282d306ae29fc62283550c520cd449e842687930b6c28d43579eba)) (q (ReplayFast.packedGroup 6 0x141c28584cd04560dec1b3840706de0bda115c11f009a010402381cb89b604a60e681288237046c67885e10bbe00742e98a8900721284348840706de0a043f18589009e0104023942123de414426d86bd0c3e3f240e5421b92d628120e5c055039a0c240c18ef11d523a4c6778ead1ada08ac21f8abe806f00e42508691242e1f8c01b411b803a33c42e9803909421a4420382810b12011c8ec401d99e2174c2f08a89007202a408d813f003a090c1a4821a803b33c42e9801c8237046c544850b0d22128467884cd0292174c2f080390396090e17f8e1306dd072e1b282aa82f300e4250869103963c048b4824b068605e41e5805f0b12014412141cb834a454c831884682530c240f585bf058500de90b81df0fd6212408f401d804a007401184a1006e061c28485230e423f740a44037839600dc069c72325b500de0088023003a00940e5858b1036073448e82df0d22052418480d3006e0be472a812900aa08860c18eb28253069409441cb804a004400e802309421a4405494070b2e0f7c47e850b0bb205220c3c419114905b60128011003a008c34785f30b2d02a60b680a91149052616f80230b76460a054c16d015205220c1cb0312d105b605484ad004a004400e88b71472501c6b086910ad621b45cc4129803a2242069c4ad05be0fac3e440a9804a007401187e3114e3ef44558129015211fc06940a9895a0b7c01180a88253004400e802300d1034e01280110b7a2342054cbbf26d501a634783c3118101763d68a0e80071cec5c685d113421cec0b68b8f015203c407380f301da034c8ee868f03d6311414388b70c520e84320818305de04a4778825300ba276455a8f2b03960a3415e87770e161d5410e822100060fb41e8806880bb175402e8d1f1cf23a8c7898e351e2e061c2ff813d07dd017602e822d051233742208d2d1a6a020c1ca45d580ba218c79581cb01020a341168441072a34b20b6c9a123ba1d9c37085d102da0ffc2ea85f48e772684326473381120234045830f246623722e8c9a111a501b634783f70e6648dc2e892fd0a3e1774036873b05e20bcc05f930909d63fb481f45e98b9617a2422c18f24aa02ac0ff87589053506c1e393ae88e7067c239451983c614620f3c1e703ca2d6c7dd4801a422324a1f0c3e100960a0a3fcc0a1007209ea339c4a90ce64dc23e6c6330c451f2e4a98b2313dd0b361d982cc8a0b1ae459b87850a091eb68228a2284cb06342348bba81531d9c05482648f5747fc888463d8c7a25921aac355138d1e5e3458bcf12f61ae415881f70f1e4be413d47958c5615747d8475993ba04444e9475392de0d823a1c18f20891cfe08e811b12ea1d8457d458f9342163a28fc0110a3d1cde0ce87ac827f176409f45ada41e16b230ad45b164905a61268168896303c425845dd8bba18522b0d1d50ac1059e3438166806300c44e046758ba62cd210dc81b1161042610d810887e719d41f9473391124c02398c3011e711c8e35e92048daf0ce448a45a585b6169464546d3923a05f2364cc2f01d5194e1a786fe8c870e4ca0e454585a21a021d0c68f0dc2174c3208544819f401c94f824d259d03360738cf2817b174c93783a10876033c05e80cd10a5163e2d286488b07227439f41658a2e05922b0c56b132505be2c18cbb0b1e482c0b784830ac2469a31dcc99080a32522ddc309113d16de4cf8a048b573b0c75e840519f506be21e81ae8aff174c9e0455b99e6128c02f855b27ed12ee2b4914088cf4df42fb4177891a05da1cac4670bfe1c8a163c62f0fd905de16385d327ce0e5424c81771eae10ea0bbc5d313421a3c030921f02ee0c745924395858e174c5f88eea858f174c2fa85d30bee124c37685d3058e15fc25d84a90b550b1e37685d321020b1c2498aef0d1e190c7dc85c1182e16dc1ca84e4858f471c912424d8aca16ec37686e122de1afc21a82c7124e093444842ad855a2b4458981fd16c516ee2dd82c6831f1b5c0c742c78aca10d48f18ed50c4a05dc16345bb886a15942dd86c7063a1d0a31cc01b18b116ee33b85650a92249424084910e660db432e45ab8ac215242fa8449231506ce0d993848b4b174c5f8820b041a0b8c21c80288aef127c46243c18d22206c8f784a121b20f044368b088ab7011c7f145438d2a1fe4301441d8ad23dc21f6cd0b1a690efe19c8812851f466c3fb878505ce19ac782418f930226440fe897682ff15a402a416f8b0605fc157884480db0efc03687cb05f501b61df8ef108361004045808d00fe02240478d9d1a663c2479a8e8301aa0a3c03693550cb2392c79e818f01fe05ba036c75300d90efe20083bf0bfa0fdc20e808b011e3cd47978e8307da1eac39888291c95107634783bf0ba210740f18ba10e7648f21dfc41d23b603040f183bf0bea10747fa93a0883b17dc2bb85fa8837106c2fd841d1591147e00e80230b49106e20d80750a2e17d420a92d4896316e478c449b887e0dda057c0af0e0d041e083821f227205f2083d18f011e008c0088107151911f609d8fa924c511d6246805488e711f4068444b887a4312203d1ed0ca50f5e39b814a879b30843634355a402250218cc1fd1da109961aa80d083df154c0f78e05159609943698319100216ec1e6431984ca1b4c2a981ef1c0a2b2c8258693102a3dbc1eb856f1faa101c4c686ef11aa) (ReplayFast.packedGroup 6 0x24146b5891683cf47740e5d12f115d069608d904b030f21ec40b81470251060e04380810c56111a094c12910e105e647f8cb1122105be46d87cf0efa1da40418087010202140fb826305ce1adc3178671121614ec9378435121d04760418087023904a63c49036823f242c2b0890c823b23d489588f68237046c45a8081010a21ac08f889310e2047443281fd04be1dac7e382ed02224634425411d823a21ec08d886b056e219208fd2e11169046e45a816f101e21c40b7811f116a046c44d88a3112604a481d884a823f046c0bc8871023e226c2ab8892823f01fc45a816f02f2154c28e85310ade1b7c08d868d023e450443b411f916a020c0438cb1023e1e3408687d32312127429e889a82f322d40b7811b00fe020c04381790ace1474298856f03061f5429c889a830705bc0bc88b50dbe1a342b39141209d05e60b7817910e2224c4258111023e4cf443b4179a76222d20b7c8bb02de228c08d889b03061f4c0bc41838106021c895801d112505e645a93b110961ba408e887b0236226c3468083010e1e343c1879f030e0cbc16d91410dfe107428d88710ace0cd44458c8b03ee224c1b088a91e463a7a0b7c11b116a04740418087010a167443d88bb113600e467385730faa1e843c7818705b6092c89b8343066a05e47ec884a823721c408d81a5116a22ec43b86df065e50b408e887b034a22ec0b788a3116a1b7c44984c3109640ec45a411b834a22d445d86df10e2047c08d88930222072c425411b834a060c45d8871023e0434658878b1f8e1e240b788a3116a1b7c8c284ef0a4a212c103811b0ac222a494d8864834b047443d81e700fe0c7c445858f1152069445a8087179222bc3de93151105079e0d28877030e22d43c4879b06723f6442586e70397468c45a41a5916a0e1c4514187823a020c042887722fa21ea0c1c11d10f505e61828f0682a30a7488b40e580fe034404180851aca39cc38180e101ca0bcc5ba4149834a1e1a09fc5110d5104a608884f50fa1047e8b58cb0823b1bac45a411b8aba222a075ca0f28722a3a067c0cf0da22f1a067c0cf01d6028c12981098bc60842075c0cf2096205c3f780eb0c5a042425182e08213033c972904b102e03ac31682531e7e08ca067c0cf0d261ab431692e52096401c40a8f6f140a283c50185a10b3e4a92067c6930d5a18b497280ce81d707bc368862d28662e22069c345068d00b60168212815341dc141402d804e1784124802c81370b242eb407b9e02079c014405389421c82023c04f006f02a408f401d803a0b7416f8037008e014c04780290732483408f4053803a19f416e82df006e011c2508627011a00a402984cf2069014e03d801d0cfa189c046804705ba0b7c01493170d2200dc16d873f22be0e8c1fc862100a600e4320894680f7007416f8037008e047a029c04b0c4e023401488fd03bd012e0478668808f00dc348804d008e012c2b58900809700dc02780d3006e013402a8047023a47bc8ec8309039a088201bc01d05be0b7416d867d0d2200dc02585630b2a017c94387b71201012e025801d006e19f425081d11f22014c1e7941d15dd014e025801d0cfa128401b81d11f22188423d801510aa2f341ff404b803a00dc33e84a103a200548c0807b0096014442a805327ce10ea029c67d0c4211c498c8641283a4e4a025c01d0cfa00dc00a84a103a201ec8c080530136012c42a937326ae1882016c623005a189a029c037241a00e414180eb0212215496e80528213128426584e881d700dc25084d903a2007403d867d002a00e49b980ea80f7007416d8037001e0b7c16e867d0072158c2ca885f00be2a6494387b70e1e0a0a01bc01d05ba0b7c01c803700f619f43bc80eb8c421964483407b803a0b7416f8039006e0a0401480eb094a460425084d9111e2dac35e850b00aa265c525807b02124764164885c82130734184818302520fec55a4037803a0b7433e869128b6165c01b80eb877a215201bc01d0cfa0b7416f802904de00dc075888f09c20e8c1c982dd042503ae00e82dd05be0f14109408b85ce284201bc08b006e1d048af801d05ba0b7c014826f23020b6c33e84a109da0e441cc839b07f2184c49881f70a7e03b4877840f12aa255c13e897a8117007416e82df005209bc8c09318808b0b9c5074037803a0b7c16e82db0cfa1284348808b005200dc0d184e709da176c284839100be042201bc01d05be2f6a00ec03919e22a242f085d30bbe00748c08037027e142402280eb1e0245a4371824b0dfe42dc5b7811b005205e472a411b80224a1c0be40eb808a04fc2858509023600dc00e918119e2174c075856b0996073486f8043061237c47948d331d66050c4b8895b07622572075c045027e142400e918119e2177c2e985e1151200e4250869109b21b1c028867501d604245c092190051011609f850b023600dc544803909421a44140804502921622075cf8b02a1011609f850b0a12046c01b801d230233c454480390942074402281cd01d6015452581830bbe04a45b785aa808b142c8c0804b008a072a09fc01d094245d467885d300721a4409f8187079e48642c4411b803a33c42e985e1007212843488b6b0a1a04fc0c383cf04260a042c4403799e20b242e985e10072211c30d8988803b33c42ef85d30bc22a2401c84a10d22007401b811b0a1a)))) (q (q (q (ReplayFast.packedGroup 6 0x392c09d872d0f6a1c9c4678e83033605f4083852f1e6a10fc1c68461084902567948df11e7212f46ce8eb3031a168c1bb849b087a06bc79a8f910d56017c532406f80f201046f8807d007e36740ad8e4b1d66144c095872d0e26112c499402b800201e40208df125ce3ca484f8edf00560054007801300fa04d404a8f2f09c24d942c58e4b1e724c04037805901ee12f485d8a611de2290439281d707521bca04ac079008237c49738f2900560044007801300fa00fc6ce838b014a3acc06b80ad1d06068c0be821f0a5e3cd422f843f012a1092056c03f1b3a01f403c8013001e4b9c79480411be20294759909f026a03e40568f3927b6392c21e9120815b13bc25e84030d5637f40d78a4a814b056c2588f3909a6504a050c1350e5e4f7c7254087815214da042cd151a9617fc6ab40838362297a040c68921a101fe06586fa80c715d431a8d48800301fc08d8001102e1a7c34a88af23ba0204031811b0002205c34f8695115e1994351904b034a22b449481f703ce1db4482408180c6046c0008817030a1a7c330904b01021b444a4814f11ad018e08d8001102e1a7c34a88af0d46412c03188ed0ede239c279850109fa238c428882711bd018e031811b0002205c34f8695115e01fc8ee40638236000440b86a32096007449a84f309ee2514249891e800308840004005a746071a000c769000a018c00081e702d2060c10388ac80c707dc45681f7000a046c0d78168800300043be811b11b2009689a82e6800b00043c4811b00fe020c042806310d6033c45488ad03ee009434f86630cca001441f8317121d0096000811b03960004031811b10d6033c45492d7004a48f2031c18506b6305c1998063063622ba031d12f0235000643887890ed202040428cb10002018c46d8ca502f205bc456406380c6000408e8789010e07dc050817907a617ea050c11d0002018c043878919620282043c43d0f1232c408d84b30f9e1df43f78083010e0bb4173810d0cde19c4332811f02f217b47bd83a50d6e265429d890e80c700043c48cb1023a242c031801d11b5028610088c680c71e243b48081010a32940f3827902f1000608e87cf0efa1da4041808701020214110800100c602840fb82ed05ce0434338805f014a079c131812912410296041808711c2076c47240a18002082a031c0010442046c08e8055004b48ac961400184420474000802507a60842012c11d0efa061400081f705da0434173867104421da4040808500be0014472935f119900163e787690106021c04080850a761adc131886a80030474110800107aa17ec3b48081010a22a4652886a800301fc3be811d04561a440008027004a065a000c07f0efa0474115856b04421e2465887cf0fde020c0438081021619bc33880a1049e07cc0028ce500020e941e3860900c6356417285ed1af2358c49d861d064214f46bf833f1aed018e2b5807f0142093c0528000800b01fc11580a1049e00a400280ad0106021c086810105da0394821902121f2061c731806319c239ec09e80c8830f1a4430f934881cb01fc12780290202169c30f92c2814319bc03f81b901ca02846b28101030e00a2072c07f0106021c0428e750c4e040429440a180fe10bc0c38029020202847fd832b017603920dcc66f0ad601fc0dc81f508a2061c00041f5810e021476982e51bc506e604080851ae60b946ac4187823601fc01181b90bc207d41838219115e18cc2a1410b8236047440e87fb0f9e1e243be807f05d20434672810b0cf6129c0f98307049e06e4319821903ea22bc34a8a6327a6061a085c11d0efa0ba4086856b0442136411980a500fe1df41158691010e02040858b831b31042e03f824f0efa0ba4086822b021601fc3be822b0d220c74190886d135108ce08e856b0efa0ba408684d9044202940408087010a36243be82e9021a15ac26c807f19ca0f1c3048f84845719fc16882e9021a12940e887508443007408ec11d112504a635b853a823b047411087cf0106021c895888b113601fc18f8128844305a445681f7030621ac103c08701061f3c89581f70f121da40c28081010a097c15b88c311922334658824d02dd060e3b4818501020214471825f056e232a0b4c1690ed20614040808510d6329486d88c282d31f3c3c481850106021c042892f124644ac49d8169049a25248be8910823b1ee404380810306081c2af811d044222b4474862f088908863b481f703ce21aa08ec43d023a082e02a811a823b10f411087cf0f1201fc041808511fe047434785d3041a082c2d284af11de151418b4221887a1e2465888a900fe169443b4207887a1e243b4807f125e22b40fb81e711c623d465885a51219079e04080852635060e3dc81831125076e2ac853a834b13bc08d8f4b17f2247c27b8934830f06140418087010a25249a58911049a24ec89592c3125d06160c2887b030e046c0418085028e412c6658206830b061c43d811b209606140d281db1209061608d81872096061443d894903b7191c0e541a583ee0804101811b030e412c43d88d7091e22f20c2c187023601fc0f38185030e046c0bb912f115e08844a28f6b123e145c0364185845605dc0c3811b0d36061489788af248e06940ed86a2830b21ec24b807f030908ae0bb8187023601fc89788af23ba088448f8f6b12890886825811a840f) (ReplayFast.packedGroup 6 0x412c249941d1e6201b44a580bf01fa123433940fd83565074274848d1f2102fe255839909d101b634884a10ace46048f7886d03e2077a029c6f7004b1a8c277869f0cbe412c34286d1017e00740298bf9115a07dc03684fd141e2c3c5d792a7004a0b1a036c6d100a602fc34f86950d46412c0368bd50a0203f2036c6a309de1b4405f8053115a07dc5fc801d0d3e197c825868500da13545c58b3b259a00941638af281fb27345cf894f0449014e05f801d0d4613bc34f8695209603f427e810100a62c540678bd88203291c0678af281fb2f4c0678b0e817f1a8c277869f0d2a412c34d8b390cb6221403683f70e4217744a180170cee12a4271903f0fbe02fc2bd807102c61084245894c81f7123432240df8efe4eea012cfc710320092000c00101bd00c6000803080b7000402d40f98002404a076c00125550396000903281af00043c940c980021c72058c001104900f6503803d0402276201eca07286602c4348803d02fe1bb406b8f3107820152058c0b116621b142468b2e816304d4058904b102e10dc96540b1826a1b445c9894b02223b6201ec03d03ee1bb405880c90ace1a4407280d78da2228406b881681cb007456a40d78efa411450d914113e1032e56a896d268a2b82064d4330c5a1fc2058c03d026a10dc0fb86d11142205c9658a06807b04d42f1941f283a07943278211042609b4246824504ce013460b849926e61f0c03085850cee2a4421b81a1007a305201bd1ef006d02be00e852c815b3ca44da8f2e814b1f2c06789708143283c8648a22812b33441d88770812718b4782409189f20b32047d1eb123502363688a708103290c98a8a6e80fb084402a40798d3e205c3be9045144101be2e990ef20aa1c62020c111052500d601a825904b631c201acc4f04ae3142004cd870122096476b40078286035c01a818d0c2e00bc384870d0e261c9c3a68933285206dc2ae8079000e0104230882d012a0964004404180fa01bc0c68617006a40f41ad825321420a141598093011d002603c802f0e121c4ca14818d01ae1c343a681b71266157430b8035207a001c39387070f22015c058857508c215c441684630232343c04683410081001e000807900de063406b802f0e1a1d340db87090e2624cc2ae8cf728521d3c39387070c2e00d481e870b0102045408c8009000e03f407d868912262bc43fd8209014a010415986fd08ca15d480b821d014102960c6901700ae444c7bc8afd08ca15d47ff80a18142181c33086048143173c97b86990e0902060c680d7005e1c343a681b700fa01e403787090e2624cc2ae94290e4e1e9438387910c2e00d481e835b0e16015c34587fd0f76023402080930142020412c829115fa25ec2ba834081031a2c2c08f7903f20202050c55d04a649245c38285011f445c72040818102002408783b8810300040408116811b000434587fd0f760b1c7e380d7006a096c159809505ce2e1c08782d5088602061d586f280fb000403c818d01ae00bc386874d036e1c2438989330aba33dca1487270e0e185c01a903d00ae15bc0d4807d0562096c12b885b05661bf45c3857108c602540408913105a1e143dd84430756023408a89b105aa0b9a046c10f0142276404687e10c3a3d0a046c2af011a3c3473b808f01490236157808d0c3a3a2a046c08d014b068424240a193b2104c4a18954812b045c08c80fb0d1648d4163407d806a063481e802f0e121c9c38989332852035c386874d036e157403c80410cb201f2049c0af005d01f6049818d01ae00bc386874d19ee1c1c811870b00fa02542328461025638f471d8e3908262a5a04ad02300ae2bf49ef8e30812700040c680d7005e1c343a681b70e0e1cf401a903d214e4f7419b85710df901f601780d70e0e015c03e829507d22e1c30e8e3a80fb0634017870d0e9a33dc38390230c2e094c01a903d01261194095807d1c71024e0c680d7005e1c343a681b70b3a1c24389893319ee1c1c3d190230c2e094c01a903d27be01f471c8e091c7a0d74129843d196a187418e8c291c7610fc1c78e37085214bc32b86c7099615b203ece3d1c120d7430d8cb5064630a43d8407980de063401787070fae1e4401a903d06b6185c35686af00f2444c03e80930cb2187463d84610af9024e32c86b10d5a31cc148834080fb1ac43af82531902054463b8259052231841208be303ba31ba03cc6af08c601bc017818d01ae1c1c811861704a600d481e805700f2096c12b82b3170e04ac6128c2700fa079462191a5191d01f60f2861d1912469461e4079831a035c0178617006a40f41af879b0ed201bc384871328521c1c3eb901720460d6c03c86af0d5a3ffc13090b1016215f203cd3df00f230ac129911880f3319432c8c6e80df00040c680d7005e1c343a681b70e121c4c499855d28521c9c38387d7006a40f4385805708d20994850829900821ab4357857c80830d7c3d08bcf01020462015c7110e4a024c49994290d721e1401580fd01f6444497781188057045c3d58114802303b4000803f1b3a01f403c909f25ce04d40208edf1e5237c40158f3b00223cbc23280a10e2a1d2c0378f3902b6392c15d8eb301ee035c68090ad036a40cc78a825306b60a14167406f88fa392a008c02b1e7601e4020801125ce427c03e803f00de3ca46f88f39097a04d46ce8c87012a)) (q (ReplayFast.packedGroup 6 0x18cc00d83dc806701ac361827b0d221b4400d8c7d18b231d412a8983160a044456f40218066006c010856f0da2321c31980071a92013c0af8c9c809f1a440c84033990e00ac36086c30d760f32010c0070cee008420f90008057001c348815302450086010802a805f001c346869102be14b2015c6910002125464380070cee00ac0af84e680571a34348852d1939008664380070d821aec5de85c6800f00ac010800700d61b0435d865d08de124c24b802e805719e401582fe806301ac35d865c805701ac35d865d005618fc0f5402b800e18cc2b7806b0d86054413d8c5d0d1e1a344bc86d1005500be36a82af029100ae6a482ac80430084277867717ee013c274402197ee001c01084e11939008601080010d1e1a441ed863a8043000431d843d000e01ac347868d0d22008464b8c790b66115c2968c03026a00ac0e4825304b642fc62b402b80d631e4117813d18ad0086246868d0d221a3c3608021193a14b409a800700d61aec248844908ae035432e8c7f186e326c37c845f191a0a2c0ca8031027a3172003c67700561394015816f17ee001c24680010d1e1a441ed802e800f2fdc0b780010056001c017c1311939001e017802b194205bc5fb806b0d821a3c361869107b6115c1c8843d004228e48fe807f006611e40a18c05183e08f4003828512fa312a015c16f0d1e1a4433b802b07b61124276941d1f1d00ce1178c5c805705bc5fb8c9500561a443478001091a101403586bb005e197464c87a9045a08bc63682c118b900be0358c7e805705bc0008bf7190e328464a816909de1a34348867703de13b4296813502ae313401790c501ce036c01986c10d861aec34183cd17ba30dc0158c06805f321c0b7868d0d2214b40ab86c10d861aec1e68ca1031a05bc34686910a5a04d45fb8057005e1c1c8118d11186d015e61b843d02561cb439787131266301c035844d18fe32840c68bf701b6015c116822f18ba1a3c83a851918c631a423081d8805704ac0039023005505be0b784130b9905be33b84e682db124c000415180d61a3c36181e302a100d6035803517fe2fec12a8bfc82d31a3434885c31f41050e0008691092a5162027c6c10d861aec00081310286013c00d83cc81ab01ac06e80d517fd0546423821082871a3c348840d20d904f6028806b0d1e1b0c34882110c9e447c1f18457015104c62048c9480d704c4035867920e20bea09bc37906e20be2098c21900d60d6c158868d190e0dac1bc8301191a313461b818b026e25a44a88131004a1cbc40e874b0eb609ac11a41378d821b0c35d813d026e2fdc87883cc80d719e403582a1085901ae035911682831a3c348813b905e033c4bf412992f23042000c129249a000209cc525261904a609492e1000104a60008129060a256c1818fdd07ca048c21b88fb1b9d04a68ca800081971a1c3169284807b1df416892ee800304a45238a4b0d0a04e40128819027600f440880cb0fda18ac000848d147d0006523862b0da227c4525887f140e28fc51680011436093437f94011cbd000634980008197292c5238a07153a276201ec6d1149a292c34980cb02521b44523813b007a009440a8f6f003a050452581290da2291c09d803d12ce048c21b852d1bfd0506164920f060247d437a8389066a0d140e08fd501a615bc9f3867b1122431427640cb949604a43688a470276051c01288170efa032a01ec147004a205c3be803d12b60c040e2838901971ffc065413b804a205c5238f73140d04a6525812904a6000c0bb8a070276201c411413b8006292c01288170efa27649ae81770276093450d413b9496009440b877d13b24bbc33885d3149a290c4628a448253281c4f88a4b004a205c3be85d313421a3c9cb85f703ee0b9c1688836823f45b41e4411d83ee017208dcb0d138650cc41a40c38f0a2084012401182be0042004cd87001217946c740c18eb2254200fc003003d023e6b885a8803f023c00f40bf834e017203fd1fd07c1007e406802523ee205c3be90f5003e0304061837f00fe0cb450c8211017e0a5c57240c3a3ee0d2437282a300fe0e12060c599003f2acc1a48647003e003c83582150cb21ccc18080c2800b001406090ef08923baa060c00501130e4c77540058ba600e4373868f25c200140a0811c800b026c0bb9195060a073497085f7024617d47c6800502da04740c08583011202d40609217240635646df8dcf198a41646e240058dce1a3c8a0811b0ad6158c002411d8bea1b9c23393970d1e1a9485e8aa302e23cda08dc6e70d1e45042e985f5134203642278bf082330ce401c8796822f1a5c7a782390f99026619788050db602640e78351064d0456165946682173524507857316520efc58d4107804a205c3be8a1701bf4114515409ba41e4e5c04d833102ee1a3c456820d0ba6454487784550ada4e8c43087a681372264347809b05de2dea04dc6ef06621a3c0a08177013643a404d86ef06621a3c0a0933902ee483c98c80de81371bbc198868f0282026c99c920f092e0e4c9dd82a910de11cc2a840198dde0cc434780550032476206cc5d305c6092c86780d92315024e101809282031764a0e863f0d1a3f748ca86cd0c220bc420984de81fb445c32e40bf92aa1d0c4ab406d849a01f2029c025102e1a143f48d3d15590096029869f257a014c01286a309de) (ReplayFast.packedGroup 6 0x7bc4fa89f9031b13cc2d4418b83de12540478a73030f033c4fc41798da2143400e915f0942067c99091fb02f220ac0a68054830b109c00641838da213bc24a80010e420fdc2bc41819cb63b1c6d791211bfd05fe4c28a1682fb00045118a1f26522892050c0a1159a283a0bcc5630e5505be126800c817315a405c4169870e00320afc55724c1001e003846a82b3001c4594155800e22020a9c007106d0546003915080c3001c0304149800e1bc20a1c00710f9050600391a8827b001c4b14131800e306a094c0070f610496003902c821f001c8f4410b800e2e82074c0072611039e003934881c3001c8a040d5800e1d2205dc0070b8102e6003866c816b001c7d140a7800e1712046c0070d8d01d600386808087287c0888a02802f205c3be80be801f009440b877d011a005c039800f00ea029c0fb8043215e411405d80b9090602d44ab8501144502d68cf801d20e5029e03a807321b2028a03ac01700ea02d400b8073014e051c4ab40a7814e028a05ac01700e6023401288170efa41140fb80a3070618f4053c4fb0a02122452f40738d36005c184406b800e19ec35a4017860201c40a980a7082a005c4a180070ade0b6c2778025102e1f3c24981ef024a147c96a93091546516c24e800d049e02d200bc943014e01cc038856f0836001c277849303de1b4401288170f9e25cc092851f25aa005c9848aa328b612740068b7300d602d64188534815300e4845834f10e901ae36884ef004a20843d088170d3607ac1be833526b61c7c97691530b0e150412381ef00d6478413a40a789de45d4208920c811b02344aa830100e2054c039841b09de124c50784f3014e015450784f309de2fcc50540a78c9e084410991ed03ca1d8420b85e10c2a189c9e9863303aa029c5f9843502162d4a053c007042617848f682110c9e1d94016408d8a02124c507400f801e02d480a40818aca003203dcb3d1ee62bd2035cb13138e2b42027c841001900de53f8ecd14c100ce4d0831f0b1d008627f8000801b00340108a6e80330ecc000400d806e009440b8033001a1b4453886ad003229ac52e81e1091a2942019c019006600344e186d10032014c315848d167d003600c804f004a205c035805503ee003403d89b9167e18ac543407b8efa1fbc96582e7021a19bc2c9834a801b01ac02a81f7009e00344aa812f135901e641087a1102e1e249b1905d014e4d2a035c48d0031015e197807a801b0034027c04f003100ce0bb8b56801b283402b80330002003486c8055056a2942006c00700ae023497289f70032167449b8a5d260600342a989631389015e0198080806f05dc00c4033804200642ce8a0d14de24dc281869d102e1f0401b803314ba487433884c50766013e0bb8a6a806f006409a802ba30200dc40d40219fba144400cca0d0042013c010800514d6277c1008a690056015c4b081b100d629c43568019219a240c1768a210c5a1df403c89f6803329a4015805712c206c401089df000a29ac0358a710d5a00640e6810d0066148400080670f2a33ec5289107105101e63cd875280d732e40104057a31a0082027d2e103dd00ae00c8a32804300645198a6914de013c506802b14421b4416d805703de01ac52e89f726060cbc1258bc90dfe00848b4896121820d0c47c8f6d09da488c5b7406b819e29aa02bca6b019e00744fb402b809e28842e992c3000629c434986ad0ba628340f7805714a2297470a862f005627da02bc9a114ba015c4fb88b70b05015e00385d320aa00040018a711bd6207c3f384fd10421e840d98d130226043c44b88170f821df416d8d170d0212744ef84c125de417c4e383a705aa06b419d80f8809f283402781f700ad013e0278057a08a1e14410802514dd013e4568358809b001c25d40319342013200cc019141a051c3758a6f003e29c4349803100f1006650681470dd629bc00f8a710d2601e40fb801906b1013645b85d3094215ac3258154806b3c9c69884051e5900ce0888a5c806327dc0fe89de805f07fc9bd402b865e1bfc12581c706a2430a00ac6d10029008602a82db0dfe45a400dc3510da500560038055004a207c3f392c3003a12840f490b5266a003c00a9287009a135c2c5893109de029402986b30dba24f48c38b5d15fe2cfc0498af6800f00c400386c300361a3c1088043223e07943ab802b0cee488c00386c300361a3c1088043223e01ac05480e123da164433c86f905fd006e0158007083e008400d8c9c80431a44017812300d61b0c019828300421a3c3468128806700bc8548006805f321c00386c10d861aec0a983cc8057001c03586c3005e26ec015402f861a001a015c007007e001c643802b02a6057c010802f006618e4010868f0d1a25e2019c06b1822306412d8d58805f1a344ff402b8042321c003806b0d1e1b0c3468691185e497c141860b005604a2010c007005e008420f8c9c8043321c00382c5004100be0178c87000e00840ac8a1909de001c33b9000805f321c003802121360564074863300d61b0c2b7819f06da09ec01783dd0b720502017c06b0d86321c0038021213603a40cf836d04f60564348802f00663e6c01a40338da2260c27d8b04805f00cc0038021005e20cc60f402f990e001c01780208067321c0038021213603a40cf836d0ade05640278033005f16d420f802e809f))) (q (q (ReplayFast.packedGroup 6 0x1b440048025102e1f043be80150bc6011400680530572297c03f904502f901de368801504d2123403d811f03de122c00084950da201e4004801503a6009440b87c10efa003402982b914be01fc82280771dbe3ba455381eb0ca901fe01288170f82122c000800d05721b4400482010bce4d643ee802a80f7507431f843527124f641414079802a0cc48ec845902a1013e1d7831f086a013c257898680ef1b440068025102a3dbc40b87cf0efa0174083942b05ce18cc338823f0c49017e3688009002a017c4cf819100ee00ac19a83390dfe010e021895680ef34dc52f405f8012009440b80150d364b2c0fb805f04960b6c6169169179223e4184809f21160cbc18f90b71eda055202fc025102e1df48238a23279a287a022c56522de047a004c009002a011402f8f8b023d017e02f800d002a00743688a0f142e05ec420405f80120054028c569026204f411d404f849230ca004c0150172283c19886ef0b5a0c5400680090056210419a865106021bd2004ca0f003e009440b87c10bc62d4c15c8175000204340c8830100120592022c0150bc6422c11d92188057009440a8f6f10263f9470b86330309005600a85e3005603ec067402b8bc60a5c4f58015028e009440b877d208a27b200bc5490019005600b859d019e00544f680170b3a033c3688a01002e167406789eb004a205c3be80170b3a033c1699045287a01e44f74017802e00ac00a8333026100ae01288170efa1fbc40c805503ee266c015862b0bd617c433783b505ce011449691e115b10116315868500fd00ae02a81f71336009440b877d0fde00542f1802b0bd619bc1738ad723c226e4415892c805718b45718a8a802f178c00a8017004900562f1802b009e033c00a80450d6e03aa022c1ef0aba155400691fb011e27ca00ac5e3009e00ac067805100ee0054006862b004a205c1268055008a20ac03d4015814a009440f87e70da2017c8c3813b09fa000486c801480bf2bac02f898280ef00ac0c3405f8a024532028c02b004a205c2f180cf009e1a1433387e9150e0e940fb86af001a02940e6805519e60334812805f0156303a015c6d1009e00ac028804f0bc601dc08d862d13ea254c98189ea811f1e7486c84a30d42156a03fc3a5076216c40008c31001901de08d8052809f042402a848d009e01dc06789f480ef0b6c084805500db2a240a640518bc601b2027c4b30d0a009440b804f00aa07dc4cd80511516015e49687e880a301540fb9433025e27ca027c045004a205c3e0824d001a0ae40b64045819e061c09089f309e61b44500824d009d00d63158bc0805310cc02a40278da2003401288190d0a16c402989191692155c54e8aba802700242dc8012800f19ec003401380120714009823b014d004e00481ab037a144c5b093eb22be442c0e181c5004a20843d088170f8206a4009821108e9004e0068039243249941a7833507ea0d840008a31057228da004c02700122e945e58fde8013009c0098029006a00240dd801302f21cc40c1846f288500d61a280b28013145c0ad84ef005206ec0e08027002605e40f786d10352011419a80090ade023c9768a7880130da41b8800109de06a4004814105f618340948051006a01fc0c5405181d200341b48371000206a4028807f01590146012881f0fce205c3be80bf032e461c53f400986e20bd479b83fd01a61c0c39a91ed001208a445f40458a2e00040dd81c1002605e40d492ff05fa4bd484480450ade13b41fe80d1054a0c3c43c40458dea062a014c027002605e40f786d1004a20843d088170efa06a409a86db100a329c9a382f905fa4bd411d9089188e000424a8f3902b600a439b84ed0e0615bc394818b011e047414140298352138430781931c9634cc7928f3d1e763a0c07f846905321b2c0728a3d01ba0d8a013c01302f21b440ae8301100a009c9a38029283e0944111812480531b6c402823b194e07bc012881f0fce205c3be81a9005244e42b7819f0e521c0c0c182830b520472014c0290cfe11749f54029900a4d1c17f80f1039e067c27583f70c1e000424a8f4702fe041a013c01302f21b440d4802705b6009440a8f6f102e1f3c036800d12e617640008075031612740cb8a7f06ae29ca013c2db060203c404c4013832a00a436d80130152038c07783f08027004c0148805044e1b440148805268e004c36d819b032a00e40bc81ef004a207c3f388170efa06a417e82ff06fa057416884e909ce15bc0cf87290e06166c141852f03ee193c109805100ba0b9c558818d11e5004e0148805032a1b440098023004e0b7402281e903c603a417f8057268d011616e8029100a1b6c0cd81950072011417c82ff02ba07ac439870f0fca13ac04b8416808b067438d888c8053065418081c10052004c16e82fb026e07ac3ed87f900ed00a6180819502f207bc012881f0fce205c3be81a900524dac16881a103ee24fc02284ef0b5d0686180803900aa027c1b78ba3050500a6180802905be4daa014c1c10602066c0ca803900520fcc109805506de0bf4069837306e210ac1c086208337065401c9218832b1b4403e81950ade3e7c006819714fe15cc5394197819e061c2b98a00832b05e4012881f0fce06a40cb80cf0329065e0f7802510421e8440f87e7102e1df44fd8a73031a2d34561905f26ba28c40a38b70832b) (ReplayFast.packedGroup 6 0x396c7638a7f025603dc0c4872d00563d4420884511eb604cc7b0402b8f4a1a4c0018253001200ec1dd84bf0c62401a00ac003243200c4004810d009e411c17482d106522892008c003003a005401a80370056049c51c801111a20d3402240118002055c00890ff015900ae001801d006a00dc009843d0d361b44004848d14e629fc560802b066a1bfc01e801102c20c04837403d82c600fc0c040378d3600040018009024649544758df11bfe0c2405c80ae806b0054001801d007200c402a864f006a00fc7c98086806b01540fb83db001224240008025102e1f043be804509de0b9c3388a6116021302018c00900622842019c01320cd00c6001800b003f22b4877939710ae268445b801d00d601a407a87b3217a13b416c839680171b4450b40038012002c50888ad001627ac0058177141e174c00a88430006007c01882db142e41fc01540318016000c0bb8025102a3dbc5078a1724de10d4006942b0c6605ca00fc00b000605dc94f8a17172234f2005c00b003e00c401b81fd0066002492a80c305d900ce09a800b006e07f401886d1003e08440d78055001200d40008025102e20743be875b00660bb49ae810d00263a647138059224235f401f81631a0e144c06d81ef14e6345c01580d701da08c201ac00b006e07f401886d1003e084402a80130a2e123401a8025102e20743be875b05da04340b2830102c60194810807304ba08da01bc01f001227ea018c01f001227ec00f821100aa009440b877d0d36002400581fd26ba4bbc76f82d1144a3cfc0368308803f00c4005801f03fa174c0018177006e009440b877d05ce01743388325001a231406f403780aa268401880bd0016007c2e9802501d200f440b40318016007c0fe85d3002a1a1436c802505b6205c41088190efa1e84173866b0ce2000c0bb803100aa210c42681ef058e03a417f800d066a271c52d88c516f100c60bb8003003e0b6c36c85d3049a122c0068001258612540f7800b03fa009440b877d05ce0b5416b86650cde0bb441087a1103e1f9c40e87fb0eb61f0400a8031147a2a0c45c8a6714f20adc4e3905f02261c5c0d98231046e0a540d683a701f210149fc86008063002c0fe8025102e1df4173867110421e8440e875b118a28d415b89c71f6e08c200fc089006e051c56d8031006e007c01281770ba628044fc89f50aee0c94006403782ee02242e99055000600dc4568fef006100de34d81ef057e27d400a8025103e1f9c21e8009140227f44f7886913f234f403181b3005618c419d833d01910056028803700fa00dc00a8051283e507402f8076806f123400ac5d928b647740288025102e1df402b82db00de18fc04e800d00f2005416f82dd283a012c21182d10cfe20547b7800900c20b2401b82e916c62cb458f8573254900de004810d03a200da030c06f00ae0b7c16e941d009601e404f82d1004a205c3be805100c200e40ac40618d7e0184141407980ae0b6c404407780aa193c9b9406f80ae0b4401288170efa014402a8061801207dc045405f80c209b402a405780ae176402880e900ea127402f848d0029017e2ec800d0da200940288009118a29fa02bc5d901d201d42ec941d27ce0e7a028d23d283a11241c9404589a2000201ac1ef00122ea2019c00914fd00560048a728017005400189e9002a00d40228033002a011401a800b001a15cc2e9819908ee2fc431983dd09fa01bc0004045806a01140b780450016014402b84fd000243644ee40579082002a028c00b0ae600542798ecd07ba108c3199166808b002c2ce84dd13a2276c3178d3c806b00244f1803513a6275435188170efa0a6a01ac00b09fa00042bf800b09e62772013c56f00373ddc006400b8016005600489e2801705dc4f0400980ee002c0228025102e009c0fb877d0012006c59e9045002a2d9a00dc99b004a205c00486850c5604bc02b400b808a009440b87ef004e07dc3688009006a002c02f8b468017009440b800b004e07dc3f78045006a014440a8f6f0f12002402f801516321b5c2f684930129005600a85e3065e0b6c00d405f804a205c3f781f7006a00543be80090bc641141738a1d05a20cbc00dc6ff22d2018400d4051801228ba022c025102e1fbc01381f7001600240288035145e002401381f7004a205c3f78051006a1b4452d86930012009c0fb8025102e1fbc0288035002a20843d0881f0fce1df40228a0905ce0514965888714a60b5c16a83b7075a12f437f8bc903660cd452b870110260d84031828d035a03e2022ca09004a205c3be804480a3009440b802703ee266c0048a5f1016293a013c00900a9002e00480a30dde00541988025102e1df400485e303ee002c028862b00be050c013405f804a205c3be81f7001601444cd880b14bd01460048b3d028e41145b3400b83ee00540048025102e002c1da81471412009440b877d001201168228a1c80171fbc0a285ed0be2172c31589bf168900262f18051123a0054029800b002a04c40048f8b00890026098800d0bc6002402891ed0c9a005448e8025102e07dc029877d208a288c245800109fa002401288170efa41144208a2a80a70cbc16d824d0496424a028c07900a601dc00a805100bd014e00a801d00a501de00e801480a701e400a8077059601ec246805280f7422c240865280a707bc2458001092a)) (q (ReplayFast.packedGroup 6 0x441f24059a82e000a02bc01101f90156080800280a70044a0140518022086a027c011236d012e008897080934634001404782e2000a022c527000501067ee8002807f1b9c001403b802228c201cc01113ad00d60088a36806700444ac40318d4e000a016c011140900ae001851500cd000603b8019000100a69268002804301dc0108a5e804f00440e640258a22000a002c00305b60014374804d0dfe03848b4854b06a22474a12402382d2000a00fc03901190076029891d00b9006e0028002802f000c0028a10802b4c5400140118dd6000a007c11100820f5a006ca310106257a001c009002a00d40068011000607f40164003801e0034008801b03de000c4bd8024801f00d40bb8023001e0054001817700be003401f849300760064175401385ae016a006c029001a005401686d1003e006c023400d8da2004c02780150076000c0128119003d000e00680030c5e00b2001c003006500360098025002200a40018017115a003200bc0030da207dc019801f0c56017c00a85d30c863d9c08b8058801b018c02f40038da2007c015801505a61234185801700be1adc00e800d00b2507ca0e8239084601c400183110ae61e343c787d3107a402429a401d8056007400883390051003634b8015003a0044246802b0616005c02f862d004e00347ea8839107a1df43c487a100d2432c014835f26c607ec1008774801b05ac2b7800d0ae600c2013c69700560054169848d06261e3c41e803104e2009c7ea402b802e017c3168045003600aa022c0130049007600e801780ca006c00b806f0036122c0bb800f006201d40224047804a0c6401a40178ba6005a022c5d30d6e15cc24f93431fae108c1d2926f0bf1005e02580168027002400986fe8037051c00d401d8092017a00dc015007600b4368801f0d5a006c049805e8037005416d802d005200d4368801f00360cd417f89a10ba607b40a9401b8d5a1a2c01d89a7250a271c06586650c5e01443cc805f006600c47b78217003601c42b7884e80130114004801d09422e7405a820e808b00241ec90ee8013002435e9205001215ac00e804500be00540168033040601543578553120601cc08680568013018400492db0272011a01ec4310ef50026004801d094200f40164009802a007425080090b920184086802d00be18b4909406189424cb426c805f1fa60e9436880610c5a00ec01e80090b92005410185ef0fe632a400f403d80760054368804f00790186996801d0059015e1d2885500d501463168060807f124c096803f00f605dc0088057042212341ed805106023b7203dc52b0d5100fe096813f007d01ce34385048047017c1008014802f01c40408ad300e6005c011940a801b0204038800c8003102c000407987ce0002033c067000101de27c800080eb13c4000400d8a9a0032039c54f001901c621a800c80ab158c006404b8952003201ed32b00bd00ee01d848d00e2012c01e803b103612848f78507230201548fd850f221e10e42ec80e701aa219a038c03d0076206c28383d30a8e0152025c03d0076012c02a85070209012e01e90d9161200ea01ec04b091a00ee038803d007607bc1e98cec80e300ec01e824d00be00ec0f7803d0d6e009401a801504022c1c6a7406f8da2007a036cfc92346441a035c3b1000101a68228024809318b401640378b560002009c04900d2192402f835300c601ac00980110496507c02c80690c920cbc13d82b11a8601240f78335006e017c0f78167001d01a61a980490496004c03489a101b101a6035805f00c601a2035c6ad003d01a602f941f00b2172c0fb81ef155d00de7c180368093122c024805f00cb227445689a10ba6042c401404980020934006824b0026507c02c85cb0092003c02e81f70bda1fd43e3932900610176197811500f501261d9800e80270d44197813d054e0b6c3b14011866200440a4800d003a012404d920f05921bbc9dd848d21ca121c24c805107b60aa406881bf070a03143b9861d0a650046524801d0092000404d805f06621bbc02e852d13461b24046803f0246330c0338013002202441d981f71bea476422d83da809301948ec833102a211643a38049048a26fc16488731dde00d2032c065241e246a032c09b137e0cc40a8855303ee012424580590496017c02785cb155e018e31580328093125c1988151241e0b2404d827f04f6131c0248453123a1f62030c17700bd000e00180a080bf000c53e405d800625a202cc0031501015e001897880ab000c5ac405180061862027c0030969012e0018276808b000c063403f8006182a01ec00325a100ee00192b0806f000c5bf40358006279a019c00314b100c60018a76805b000c4ff402b80062ba2014c003147500960018a28803f000c542401580062852009c003153d00460018ac4801f000c532400985b601d2001c0030012268400780550b4a003c0048031000601540fb8025102e1df482286d1003e28aa007c00921de22b4001939710ae26840344009800600e490c80310012009400e88170efa00440078055005207dc48e864f05da49540198071021e12a4016400f8006007401c92190012003c92a8025102e1f0400e86d10072002408f8131001a20bc9038a60801f004401288170efa000c00e80390026145c08180150066003c21e84010da200246ff8c9f0302) (q (ReplayFast.packedGroup 5 0x1c92a8123004e29cc530804b09ea3734015800e8007002400d86d10002002c003925514fe000c0028a25067200f482340138036001c4b2400d800e006c4f1400b800e006c4fd800900920082003c0090016004c000800d0402001c3568a4f0c563ec400a815f00450036004800b13b9001e004800b13ba0024005803b0026000c34b800104023d3c003803f0012287c02480e1009a020452f800d002e26aa003c00b0092001a009c00b0025005600481ef051d004e36880248017000400986d100923bd400480030d2e1ab402480010026044400582010bc600cc00f8f4f0e8a010c00e895c8027000400580150b96006461d400b8012000402489510222005c00986b703de011400c8c930fea1f1c00586710989005e27780408027000402489510da227a400a811100061a5c2e5801900ee3bb43e287bf0fe61fec7b785ed0c02180c10280790992004c367400b8032131401c84c88003274c00b800b0012005402a802d00922554033800100622b645a7802f128100c6000801500922554033802d003227ac918802f925600ba000c055142600b4000833506721bfc50140018012005400191cf10761ebc024895500ce000450540258012299a00fc009004202aa003c009004227d2001c03f0bfa18cc32e8003004a07ac00386228007005402386330bfa00c401f865d01e6000c0288041009218d431b8eff0d96163405b804f003e17f40188085007e197400d8059091a02ec3d483db0182048c1398db9006e02c46e84051802a00fc31980030bfa00c40238051010a355401286cb1a75014602386330bfa00c401f865d01e6012403380510052007e00f8f49144d0146319803f0cba006c108818f00ae0a7c76785ff1dc500e635b84b9096e2004174403188da463c1ff839d0c41004602d8010804b0bcc008402180a200e401882530246006c022802113ba01dc1088297004a3762010c253003608440288045007200840188123056e019c14b8dd325ba32fa028c031024607bc013801b00be094c028829700b9017e1298211052e371a01cc031024625444aa81fd007207bc00d805d804e094c1088c131b8e012c3168902807301144af895112aa00c400d81fd05da1e043f98965003248c2010c033007600c4016805d03de00e40fe82ed0f061ce400a80670042052c69080190036012a02ec039006200b40fe804505da1e0c3e3803b00ee481c011403180ba01541ba801b0062030415b825324aa21144a087f70f421d744db403181821b4400d819124aa1ab41aa919d0bd2172c4af833d156e053c3a28376802300fc018400d8022003202ec0110b6d000e036800280b7) (ReplayFast.packedGroup 1 0xaa00a402080110092002400083750246014c6e740018002001c00d803480030124004800303de004c00d8001001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30268 : (runProg 6 (evenMask 217) (s30268,get4 s30268 0) p30268).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3043 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6179 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6187 := (m.poolC false [10, 20] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6291 := (m.poolC false [12, 54] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 54] [60] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 54] [60] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 23] [60] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 54] [60] 0 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6531 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6599 := (m.poolC false [30, 54] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6621 := (m.poolC false [33, 51] [57] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h14 h28 h30 h52 h64 h75 h78 h84 h90 h91 h104 h107 h116 h117 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s30268 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3818,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z879,(R (R Z4936 u14 14) u78 78),Z879,Z879⟩,⟨Z1818,(R Z6062 u28 28),Z1818,Z1818⟩,⟨(R Z2634 u52 52),(R (R Z7170 u52 52) u116 116),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4074 u14 14) u78 78),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1127 u118 118),(R (R Z5049 u14 14) u78 78),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u120 (R u104 Z2059 104) 120),Z6531,(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),(R Z7359 u28 28),(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4294 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1426 91),Z5271,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2261,Z6799,Z2261,Z2261⟩,⟨Z3333,(R Z7633 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R Z650 u78 78),Z4778,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1654,Z5616,Z1654,Z1654⟩,⟨Z2429,Z6964,Z2429,Z2429⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3864,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z942 u27 27),(R (R Z4971 u14 14) u78 78),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R Z1868 u116 116),(R (R Z6162 u52 52) u116 116),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z7202 u75 75),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4094 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u71 Z1163 71),(R (R Z5087 u84 84) u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z6702 u52 52) u116 116),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7430,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R Z488 u78 78),Z4523,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1487,(R Z5338 u90 90),Z1487,Z1487⟩,⟨Z2282,Z6830,Z2282,Z2282⟩,⟨Z3386,Z7727,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z745 71),Z4839,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1704 65),Z5707,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2458,Z7005,Z2458,Z2458⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3931,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1049 u53 53),(R (R Z4992 u14 14) u78 78),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1943,(R (R Z6286 u52 52) u116 116),Z1943,Z1943⟩,⟨(R u120 (R u117 Z2853 117) 120),(R Z7247 u75 75),(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4126 u84 84) u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1210,(R Z5150 u84 84),Z1210,Z1210⟩,⟨Z2157,(R Z6738 u28 28),Z2157,Z2157⟩,⟨(R u126 Z3205 126),Z7470,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z555,Z4654,Z555,Z555⟩,⟨(R Z1579 u27 27),(R Z5366 u90 90),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2325,Z6859,Z2325,Z2325⟩,⟨Z3445,(R (R Z7780 u52 52) u116 116),Z3445,Z3445⟩⟩,⟨⟨Z801,Z4882,Z801,Z801⟩,⟨Z1743,Z5777,Z1743,Z1743⟩,⟨(R u104 Z2497 104),(R Z7052 u75 75),(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3708⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4046,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1098 u30 30),(R (R Z5015 u14 14) u78 78),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1992 7),Z6399,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2939 57),Z7295,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4211,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1279 121),Z5223,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u107 Z2220 107),Z6773,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z7549,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R Z593 u75 75),(R (R Z4743 u14 14) u78 78),(R Z593 u75 75),(R Z593 u75 75)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5406 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2377 126),(R (R (R Z6915 u52 52) u75 75) u116 116),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3519,(R (R Z7838 u52 52) u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R Z4914 u14 14) u78 78) u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1762,Z5958,Z1762,Z1762⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7105 u52 52) u116 116),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3830,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z888,(R (R (R Z4941 u14 14) u78 78) u90 90),Z888,Z888⟩,⟨Z1833,(R Z6102 u75 75),Z1833,Z1833⟩,⟨Z2651,(R Z7177 u75 75),Z2651,Z2651⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4078 u14 14) u78 78),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5061 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 Z2067 104),Z6579,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7375 u52 52) u116 116),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z431 65),Z4378,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5291,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u107 Z2270 107),Z6807,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3352,(R (R (R Z7650 u28 28) u52 52) u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z710 7),(R Z4788 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1658,Z5661,Z1658,Z1658⟩,⟨(R u107 Z2433 107),Z6976,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3874,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z971,(R (R Z4977 u14 14) u78 78),Z971,Z971⟩,⟨(R Z1897 u53 53),(R Z6190 u75 75),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7214 u75 75),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4099 u14 14) u78 78),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1171 71),(R Z5107 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6718,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R Z3120 u123 123),(R Z7445 u28 28),(R Z3120 u123 123),(R Z3120 u123 123)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4551,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R Z1498 u125 125),(R Z5344 u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2286,Z6835,Z2286,Z2286⟩,⟨Z3415,(R (R (R Z7746 u28 28) u52 52) u116 116),Z3415,Z3415⟩⟩,⟨⟨Z758,Z4848,Z758,Z758⟩,⟨Z1715,Z5726,Z1715,Z1715⟩,⟨(R Z2477 u64 64),(R (R Z7020 u52 52) u116 116),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3974 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u117 Z1056 117),(R (R Z4997 u14 14) u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u104 Z1951 104),Z6333,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u120 Z2858 120),(R (R Z7254 u28 28) u75 75),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4147 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u120 Z1223 120),(R Z5171 u84 84),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2162,(R Z6749 u75 75),Z2162,Z2162⟩,⟨Z3211,(R (R Z7486 u52 52) u116 116),Z3211,Z3211⟩⟩,⟨⟨Z564,Z4691,Z564,Z564⟩,⟨(R u91 Z1586 91),(R Z5374 u90 90),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2342 u125 125),Z6865,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3470,Z7800,Z3470,Z3470⟩⟩,⟨⟨(R Z805 u78 78),Z4888,(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1750,Z5818,Z1750,Z1750⟩,⟨Z2507,(R Z7072 u28 28),Z2507,Z2507⟩,Z3715⟩⟩,⟨⟨⟨Z162,(R (R Z4053 u14 14) u78 78),Z162,Z162⟩,⟨Z1104,(R (R Z5029 u14 14) u78 78),Z1104,Z1104⟩,⟨(R u7 Z1997 7),Z6426,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2943 57),(R (R Z7305 u52 52) u116 116),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4231,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5233,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R u107 (R Z2239 u75 75) 107) u123 123),Z6780,(R (R u107 (R Z2239 u75 75) 107) u123 123),(R (R u107 (R Z2239 u75 75) 107) u123 123)⟩,⟨(R u126 Z3302 126),(R (R Z7562 u52 52) u116 116),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z597 u75 75),(R (R Z4749 u14 14) u78 78),(R Z597 u75 75),(R Z597 u75 75)⟩,⟨Z1635,Z5534,Z1635,Z1635⟩,⟨(R u126 Z2388 126),Z6928,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3528⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4920 u14 14) u78 78) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1771,Z5978,Z1771,Z1771⟩,⟨(R Z2581 u52 52),Z7124,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3850,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z4946 u14 14) u78 78) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1848,Z6114,Z1848,Z1848⟩,⟨(R (R Z2660 u116 116) u123 123),(R Z7184 u75 75),(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩⟩,⟨⟨Z247,(R (R Z4082 u14 14) u78 78),Z247,Z247⟩,⟨(R u7 Z1143 7),(R Z5067 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u120 (R u104 Z2072 104) 120),Z6614,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7394,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z456,Z4399,Z456,Z456⟩,⟨(R Z1469 u30 30),Z5301,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u107 Z2274 107),Z6811,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3372,(R Z7689 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z719 7),(R Z4793 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1689 65),Z5670,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u107 Z2438 107),Z6988,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3606⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3878,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z4981 u14 14) u78 78),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1902,(R Z6202 u75 75),Z1902,Z1902⟩,⟨(R (R Z2795 u53 53) u56 56),(R Z7227 u75 75),(R (R Z2795 u53 53) u56 56),(R (R Z2795 u53 53) u56 56)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4113 u14 14) u78 78),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1182,(R Z5126 u84 84),Z1182,Z1182⟩,⟨(R u121 Z2128 121),Z6723,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7450 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R (R Z518 u27 27) u43 43),Z4570,(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨(R u126 Z1541 126),(R Z5353 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2308,(R Z6845 u28 28),Z2308,Z2308⟩,⟨Z3427,(R Z7753 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z777,Z4853,Z777,Z777⟩,⟨Z1724,Z5741,Z1724,Z1724⟩,⟨(R u104 Z2482 104),Z7033,(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3983,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1070,(R (R Z5004 u14 14) u78 78),Z1070,Z1070⟩,⟨Z1957,Z6358,Z1957,Z1957⟩,⟨(R u117 Z2864 117),(R Z7269 u75 75),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4166 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1235,(R Z5182 u84 84),Z1235,Z1235⟩,⟨Z2180,(R Z6757 u75 75),Z2180,Z2180⟩,⟨(R Z3234 u64 64),(R Z7502 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z585,(R (R (R Z4733 u14 14) u78 78) u84 84),Z585,Z585⟩,⟨(R u91 Z1591 91),(R Z5380 u90 90),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2347 u125 125),Z6878,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3491,(R (R Z7813 u52 52) u116 116),Z3491,Z3491⟩⟩,⟨⟨Z809,(R (R (R Z4904 u14 14) u78 78) u84 84),Z809,Z809⟩,⟨Z1754,Z5841,Z1754,Z1754⟩,⟨(R u121 Z2535 121),Z7082,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3737⟩⟩,⟨⟨⟨Z182,(R (R (R Z4059 u14 14) u78 78) u90 90),Z182,Z182⟩,⟨Z1110,(R (R Z5035 u14 14) u78 78),Z1110,Z1110⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6450,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u57 Z2947 57),Z7332,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4264 u90 90),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u91 Z1369 91),Z5256,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2253,Z6784,Z2253,Z2253⟩,⟨(R u126 Z3306 126),(R (R (R Z7595 u28 28) u52 52) u116 116),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z620 u14 14),(R Z4756 u84 84),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1640,Z5545,Z1640,Z1640⟩,⟨Z2403,(R (R Z6944 u52 52) u116 116),Z2403,Z2403⟩,Z3543⟩,⟨⟨(R u65 Z854 65),(R (R Z4925 u14 14) u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1791 u43 43),Z6002,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2586 u52 52),(R (R (R Z7135 u28 28) u52 52) u116 116),(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3860,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z917,(R (R Z4966 u14 14) u78 78),Z917,Z917⟩,⟨(R u104 Z1855 104),Z6126,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u117 Z2757 117),(R Z7194 u75 75),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R Z272 u14 14),(R (R Z4090 u14 14) u78 78),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u7 Z1149 7),(R (R Z5076 u84 84) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u120 (R u104 Z2076 104) 120),(R (R Z6646 u52 52) u116 116),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R (R Z3043 u27 27) u43 43),(R (R Z7409 u52 52) u116 116),(R (R Z3043 u27 27) u43 43),(R (R Z3043 u27 27) u43 43)⟩⟩,⟨⟨(R Z466 u14 14),Z4422,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1476,(R Z5329 u90 90),Z1476,Z1476⟩,⟨(R u107 Z2278 107),Z6822,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3378,(R (R Z7703 u52 52) u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z725 7),Z4814,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1698 65),Z5691,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u107 Z2446 107),(R Z6995 u28 28),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3882,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1023,(R (R Z4986 u14 14) u78 78),Z1023,Z1023⟩,⟨(R u117 Z1914 117),(R Z6230 u75 75),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R Z2848 u53 53) u56 56),(R Z7241 u75 75),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4117 u14 14) u78 78),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1199,(R Z5137 u84 84),Z1199,Z1199⟩,⟨Z2143,Z6728,Z2143,Z2143⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7464,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z548,Z4626,Z548,Z548⟩,⟨Z1557,(R Z5361 u90 90),Z1557,Z1557⟩,⟨Z2319,Z6852,Z2319,Z2319⟩,⟨Z3437,(R (R (R Z7764 u28 28) u52 52) u116 116),Z3437,Z3437⟩⟩,⟨⟨Z783,Z4862,Z783,Z783⟩,⟨Z1736,Z5767,Z1736,Z1736⟩,⟨(R u104 Z2489 104),(R Z7045 u75 75),(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3672⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4022,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1082,(R (R Z5010 u14 14) u78 78),Z1082,Z1082⟩,⟨(R u104 Z1965 104),Z6386,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u120 (R u104 Z2914 104) 120),(R Z7287 u75 75),(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4191 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1253 57),(R Z5198 u90 90),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2187,Z6764,Z2187,Z2187⟩,⟨(R (R Z3259 u123 123) u125 125),Z7515,(R (R Z3259 u123 123) u125 125),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨Z589,(R (R Z4738 u14 14) u78 78),Z589,Z589⟩,⟨Z1603,(R Z5396 u90 90),Z1603,Z1603⟩,⟨(R u62 Z2356 62),(R (R Z6899 u52 52) u116 116),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3509,Z7827,Z3509,Z3509⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4909 u14 14) u78 78) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1758,Z5856,Z1758,Z1758⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7091,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3753⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4068 u14 14) u78 78),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1119,(R (R Z5041 u14 14) u78 78),Z1119,Z1119⟩,⟨(R u71 Z2021 71),Z6506,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2953 121),(R Z7343 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4284 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R u91 (R Z1390 u75 75) 91) u123 123),Z5261,(R (R u91 (R Z1390 u75 75) 91) u123 123),(R (R u91 (R Z1390 u75 75) 91) u123 123)⟩,⟨Z2257,Z6789,Z2257,Z2257⟩,⟨Z3322,Z7619,Z3322,Z3322⟩⟩,⟨⟨Z644,(R Z4768 u90 90),Z644,Z644⟩,⟨Z1649,Z5601,Z1649,Z1649⟩,⟨Z2415,Z6953,Z2415,Z2415⟩,Z3550⟩,⟨⟨Z869,(R (R Z4930 u14 14) u78 78),Z869,Z869⟩,⟨(R u107 Z1802 107),Z6026,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R Z2611 u118 118),(R (R Z7150 u52 52) u116 116),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3823,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z882,(R (R (R Z4938 u14 14) u78 78) u90 90),Z882,Z882⟩,⟨Z1820,Z6074,Z1820,Z1820⟩,⟨(R Z2635 u52 52),(R (R Z7172 u52 52) u116 116),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4075 u14 14) u78 78),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1128 u118 118),(R (R Z5050 u14 14) u78 78),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u104 Z2061 104),(R Z6538 u28 28),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z2965,(R (R (R Z7360 u28 28) u52 52) u116 116),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z421 65),(R Z4306 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1427 91),Z5275,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2262,Z6800,Z2262,Z2262⟩,⟨Z3337,Z7639,Z3337,Z3337⟩⟩,⟨⟨Z651,Z4783,Z651,Z651⟩,⟨Z1655,Z5637,Z1655,Z1655⟩,⟨Z2430,Z6967,Z2430,Z2430⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3866,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z958 91),(R (R Z4972 u14 14) u78 78),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1871,(R Z6178 u75 75),Z1871,Z1871⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z7211 u75 75),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4095 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u71 Z1165 71),(R Z5102 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2115 121),(R Z6714 u75 75),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7434 u28 28),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4531,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1490,(R Z5340 u90 90),Z1490,Z1490⟩,⟨Z2283,Z6831,Z2283,Z2283⟩,⟨Z3388,(R (R Z7728 u52 52) u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z746 71),Z4842,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1706,Z5710,Z1706,Z1706⟩,⟨Z2461,Z7013,Z2461,Z2461⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3935,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1051,(R (R Z4994 u14 14) u78 78),Z1051,Z1051⟩,⟨(R Z1945 u40 40),Z6291,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u120 (R u117 Z2854 117) 120),(R (R Z7249 u28 28) u75 75),(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4127 u84 84) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u120 Z1212 120),(R Z5151 u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2159,Z6744,Z2159,Z2159⟩,⟨(R u126 Z3206 126),(R (R Z7472 u52 52) u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z557,Z4666,Z557,Z557⟩,⟨(R u91 Z1580 91),(R Z5367 u90 90),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2330,Z6860,Z2330,Z2330⟩,⟨Z3446,Z7783,Z3446,Z3446⟩⟩,⟨⟨Z802,Z4883,Z802,Z802⟩,⟨Z1744,Z5778,Z1744,Z1744⟩,⟨(R u104 Z2498 104),Z7064,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3710⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4050 u14 14) u78 78) u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1101 u30 30),(R (R Z5016 u14 14) u78 78),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1993 7),Z6402,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2940 57),Z7301,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4215,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1280 121),Z5224,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u107 Z2226 107),Z6775,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3293 126),(R (R Z7550 u52 52) u116 116),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R Z594 u75 75),(R (R Z4744 u14 14) u78 78),(R Z594 u75 75),(R Z594 u75 75)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5407 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2380 126),Z6918,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3521,(R (R Z7849 u52 52) u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4915 u14 14) u78 78) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1763,(R Z5962 u75 75),Z1763,Z1763⟩,⟨Z2560,Z7112,Z2560,Z2560⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3833,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z897,(R (R (R Z4942 u14 14) u78 78) u90 90),Z897,Z897⟩,⟨(R (R Z1844 u40 40) u52 52),Z6106,(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨Z2652,(R (R Z7178 u28 28) u75 75),Z2652,Z2652⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4079 u14 14) u78 78),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5062 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u120 (R u104 Z2068 104) 120),Z6586,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7384,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R Z436 u75 75),Z4379,(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1447,Z5292,Z1447,Z1447⟩,⟨(R u107 Z2271 107),(R Z6808 u28 28),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3353,Z7656,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z713 7),(R Z4789 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1663 1),Z5662,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u107 Z2434 107),Z6978,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3593⟩⟩,⟨⟨⟨Z35,Z3875,Z35,Z35⟩,⟨Z973,(R (R Z4978 u14 14) u78 78),Z973,Z973⟩,⟨Z1898,(R Z6191 u75 75),Z1898,Z1898⟩,⟨(R u62 Z2789 62),(R Z7216 u75 75),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4100 u14 14) u78 78),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1172 71),(R Z5110 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6719,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R Z3121 u116 116) u123 123),(R Z7446 u28 28),(R (R Z3121 u116 116) u123 123),(R (R Z3121 u116 116) u123 123)⟩⟩,⟨⟨(R Z514 u27 27),Z4562,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R Z1499 u125 125),(R Z5345 u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2287,(R (R Z6837 u52 52) u116 116),Z2287,Z2287⟩,⟨Z3422,(R Z7747 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z764,Z4849,Z764,Z764⟩,⟨Z1717,Z5731,Z1717,Z1717⟩,⟨(R (R Z2478 u40 40) u64 64),Z7023,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3975 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u117 Z1058 117),(R (R Z5000 u14 14) u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u104 Z1952 104),Z6334,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u120 Z2859 120),(R (R (R (R Z7255 u28 28) u52 52) u75 75) u116 116),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4151 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u120 Z1224 120),(R Z5172 u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2173,(R Z6753 u75 75),Z2173,Z2173⟩,⟨Z3231,(R Z7491 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R Z572 u28 28),Z4702,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1588,(R Z5375 u90 90),Z1588,Z1588⟩,⟨(R Z2344 u125 125),(R (R Z6867 u52 52) u116 116),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3471,(R (R Z7801 u52 52) u116 116),Z3471,Z3471⟩⟩,⟨⟨(R Z806 u78 78),Z4892,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1751,Z5822,Z1751,Z1751⟩,⟨(R u57 Z2509 57),Z7074,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3725⟩⟩,⟨⟨⟨Z163,(R (R Z4055 u14 14) u78 78),Z163,Z163⟩,⟨Z1105,(R (R Z5030 u14 14) u78 78),Z1105,Z1105⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6434,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u57 Z2944 57),Z7316,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4234,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1312 u28 28),Z5246,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R u107 (R Z2240 u75 75) 107) u123 123),Z6781,(R (R u107 (R Z2240 u75 75) 107) u123 123),(R (R u107 (R Z2240 u75 75) 107) u123 123)⟩,⟨(R u126 Z3303 126),(R Z7578 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z599,(R (R Z4750 u14 14) u78 78),Z599,Z599⟩,⟨Z1637,Z5535,Z1637,Z1637⟩,⟨(R u126 Z2391 126),Z6935,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3530⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4921 u14 14) u78 78) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1787 u43 43),Z5982,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2582 u52 52),(R (R Z7126 u52 52) u116 116),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z4947 u14 14) u78 78) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u104 Z1849 104),Z6115,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R (R Z2661 u116 116) u123 123),(R Z7185 u75 75),(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z4083 u14 14) u78 78),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u7 Z1145 7),(R Z5071 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u120 (R u104 Z2073 104) 120),(R (R Z6621 u52 52) u116 116),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u57 Z3019 57),(R Z7401 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z460,Z4402,Z460,Z460⟩,⟨(R Z1470 u30 30),Z5302,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u107 Z2275 107),Z6812,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3373,(R Z7690 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z720 7),(R Z4794 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1692 65),Z5671,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u107 Z2439 107),(R (R Z6990 u52 52) u116 116),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3610⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3879,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z4983 u14 14) u78 78),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u117 Z1903 117),(R Z6218 u75 75),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2825,(R Z7234 u75 75),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4114 u14 14) u78 78),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1184,(R Z5127 u84 84),Z1184,Z1184⟩,⟨Z2136,Z6724,Z2136,Z2136⟩,⟨(R u62 Z3181 62),(R (R (R Z7451 u28 28) u52 52) u116 116),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R Z519 u27 27) u43 43),Z4582,(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z5356 u90 90),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨Z2310,(R (R (R Z6846 u28 28) u52 52) u116 116),Z2310,Z2310⟩,⟨Z3428,(R Z7755 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z778,Z4857,Z778,Z778⟩,⟨Z1726,Z5742,Z1726,Z1726⟩,⟨(R u104 Z2485 104),(R (R Z7034 u52 52) u116 116),(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3661⟩⟩,⟨⟨⟨Z87,(R Z3986 u90 90),Z87,Z87⟩,⟨Z1076,(R (R Z5005 u14 14) u78 78),Z1076,Z1076⟩,⟨Z1959,(R Z6362 u28 28),Z1959,Z1959⟩,⟨(R u117 Z2865 117),(R (R (R Z7270 u52 52) u75 75) u116 116),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨Z334,(R Z4170 u84 84),Z334,Z334⟩,⟨(R u57 Z1242 57),(R Z5192 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2183,(R Z6758 u75 75),Z2183,Z2183⟩,⟨(R Z3235 u64 64),Z7506,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z586,(R (R Z4734 u14 14) u78 78),Z586,Z586⟩,⟨(R u91 Z1592 91),(R Z5381 u90 90),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2348,(R (R Z6879 u52 52) u116 116),Z2348,Z2348⟩,⟨Z3498,(R (R Z7815 u52 52) u116 116),Z3498,Z3498⟩⟩,⟨⟨(R Z810 u78 78),(R (R (R (R Z4905 u14 14) u78 78) u84 84) u90 90),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1755,Z5842,Z1755,Z1755⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7084,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3739⟩⟩,⟨⟨⟨Z185,(R (R (R Z4060 u14 14) u78 78) u90 90),Z185,Z185⟩,⟨Z1113,(R (R Z5036 u14 14) u78 78),Z1113,Z1113⟩,⟨(R u71 Z2016 71),Z6451,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2948 57),(R Z7333 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4266 u90 90),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u91 Z1372 91),Z5257,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2254,Z6785,Z2254,Z2254⟩,⟨Z3317,(R (R Z7603 u52 52) u116 116),Z3317,Z3317⟩⟩,⟨⟨(R Z621 u14 14),(R Z4757 u84 84),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1642,Z5565,Z1642,Z1642⟩,⟨Z2404,Z6947,Z2404,Z2404⟩,Z3545⟩,⟨⟨(R u65 Z856 65),(R (R Z4926 u14 14) u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u107 Z1793 107),Z6006,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2596,(R (R Z7143 u52 52) u116 116),Z2596,Z2596⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3861,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z918,(R (R Z4967 u14 14) u78 78),Z918,Z918⟩,⟨(R u104 Z1857 104),(R Z6130 u28 28),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u117 Z2758 117),(R Z7198 u75 75),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z285,(R (R Z4091 u14 14) u78 78),Z285,Z285⟩,⟨Z1151,(R (R Z5078 u84 84) u90 90),Z1151,Z1151⟩,⟨(R u104 Z2078 104),(R (R Z6666 u52 52) u116 116),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨Z3071,Z7410,Z3071,Z3071⟩⟩,⟨⟨Z470,Z4428,Z470,Z470⟩,⟨Z1478,(R Z5332 u90 90),Z1478,Z1478⟩,⟨Z2279,Z6823,Z2279,Z2279⟩,⟨Z3382,(R (R Z7710 u52 52) u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z733 71),Z4815,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1700 65),Z5692,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2451,(R Z6997 u28 28),Z2451,Z2451⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3883,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1034,(R (R Z4989 u14 14) u78 78),Z1034,Z1034⟩,⟨Z1919,(R Z6254 u28 28),Z1919,Z1919⟩,⟨(R (R Z2849 u53 53) u56 56),(R Z7242 u75 75),(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4119 u14 14) u78 78),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1203,(R Z5138 u84 84),Z1203,Z1203⟩,⟨Z2149,(R (R Z6729 u52 52) u116 116),Z2149,Z2149⟩,⟨(R u126 Z3200 126),Z7465,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z550,Z4627,Z550,Z550⟩,⟨Z1562,(R Z5362 u90 90),Z1562,Z1562⟩,⟨Z2320,(R (R Z6854 u52 52) u116 116),Z2320,Z2320⟩,⟨Z3439,(R (R (R Z7766 u28 28) u52 52) u116 116),Z3439,Z3439⟩⟩,⟨⟨Z790,Z4863,Z790,Z790⟩,⟨Z1738,Z5768,Z1738,Z1738⟩,⟨Z2490,(R Z7049 u75 75),Z2490,Z2490⟩,Z3675⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4026,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1088,(R (R Z5011 u14 14) u78 78),Z1088,Z1088⟩,⟨Z1968,Z6390,Z1968,Z1968⟩,⟨(R u120 (R u104 Z2924 104) 120),(R (R (R Z7288 u52 52) u75 75) u116 116),(R u120 (R u104 Z2924 104) 120),(R u120 (R u104 Z2924 104) 120)⟩⟩,⟨⟨(R u7 Z339 7),Z4199,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5201 u90 90),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2188,Z6767,Z2188,Z2188⟩,⟨(R (R Z3260 u123 123) u125 125),(R (R Z7520 u52 52) u116 116),(R (R Z3260 u123 123) u125 125),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨Z590,(R (R Z4739 u14 14) u78 78),Z590,Z590⟩,⟨Z1606,(R Z5397 u90 90),Z1606,Z1606⟩,⟨(R u62 Z2360 62),(R (R Z6907 u28 28) u75 75),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3512,(R (R Z7828 u52 52) u116 116),Z3512,Z3512⟩⟩,⟨⟨(R u1 Z821 1),(R (R (R Z4910 u14 14) u78 78) u84 84),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1759,Z5862,Z1759,Z1759⟩,⟨(R u121 Z2547 121),(R (R Z7093 u52 52) u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3754⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R Z4071 u14 14) u78 78),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z1124 u118 118),(R (R Z5042 u14 14) u78 78),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u71 Z2022 71),Z6511,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2961 121),Z7347,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4286 u90 90),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R u91 (R Z1391 u75 75) 91) u123 123),Z5266,(R (R u91 (R Z1391 u75 75) 91) u123 123),(R (R u91 (R Z1391 u75 75) 91) u123 123)⟩,⟨Z2258,(R (R Z6791 u52 52) u116 116),Z2258,Z2258⟩,⟨Z3323,Z7627,Z3323,Z3323⟩⟩,⟨⟨(R Z646 u78 78),Z4772,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1650,Z5602,Z1650,Z1650⟩,⟨(R Z2423 u43 43),Z6955,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3563⟩,⟨⟨Z873,(R (R Z4931 u14 14) u78 78),Z873,Z873⟩,⟨(R u107 Z1805 107),Z6046,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R Z2612 u116 116) u118 118),(R (R Z7156 u52 52) u116 116),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3824,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z884,(R (R (R Z4939 u14 14) u78 78) u90 90),Z884,Z884⟩,⟨Z1822,Z6086,Z1822,Z1822⟩,⟨(R Z2636 u52 52),(R Z7173 u75 75),(R Z2636 u52 52),(R Z2636 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4076 u14 14) u78 78),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1129,(R (R Z5056 u14 14) u78 78),Z1129,Z1129⟩,⟨(R u120 (R u104 Z2062 104) 120),(R Z6554 u28 28),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7366,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4311 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1430 91),Z5276,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2264 u43 43),Z6802,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3341,(R (R Z7641 u52 52) u116 116),Z3341,Z3341⟩⟩,⟨⟨Z705,(R Z4785 u90 90),Z705,Z705⟩,⟨Z1656,Z5641,Z1656,Z1656⟩,⟨Z2431,(R (R Z6969 u52 52) u116 116),Z2431,Z2431⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3868,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z961 91),(R (R Z4973 u14 14) u78 78),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1893,(R Z6179 u75 75),Z1893,Z1893⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z7212 u75 75),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨Z296,(R (R Z4096 u14 14) u78 78),Z296,Z296⟩,⟨(R u71 Z1167 71),(R Z5104 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2117 121),Z6715,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3118 u116 116) u123 123),Z7440,(R (R Z3118 u116 116) u123 123),(R (R Z3118 u116 116) u123 123)⟩⟩,⟨⟨(R Z490 u90 90),Z4534,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R Z1495 u125 125),(R Z5341 u90 90),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2284,Z6832,Z2284,Z2284⟩,⟨Z3412,(R (R (R Z7739 u28 28) u52 52) u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z751 71),Z4844,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1712,Z5711,Z1712,Z1712⟩,⟨Z2467,(R (R Z7014 u52 52) u116 116),Z2467,Z2467⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3947,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u117 Z1053 117),(R (R Z4995 u14 14) u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1948 u40 40),Z6294,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u120 (R u117 Z2855 117) 120),(R (R Z7250 u28 28) u75 75),(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4134 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u120 Z1217 120),(R Z5155 u84 84),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2160,(R (R Z6746 u52 52) u116 116),Z2160,Z2160⟩,⟨(R u126 Z3209 126),Z7475,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z559,Z4671,Z559,Z559⟩,⟨(R u91 Z1584 91),(R Z5368 u90 90),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2332,(R (R Z6861 u52 52) u116 116),Z2332,Z2332⟩,⟨Z3447,Z7791,Z3447,Z3447⟩⟩,⟨⟨Z803,Z4884,Z803,Z803⟩,⟨Z1746,Z5782,Z1746,Z1746⟩,⟨(R u104 Z2500 104),(R (R Z7066 u52 52) u116 116),(R u104 Z2500 104),(R u104 Z2500 104)⟩,Z3712⟩⟩,⟨⟨⟨Z141,(R (R (R Z4051 u14 14) u78 78) u84 84),Z141,Z141⟩,⟨(R Z1102 u30 30),(R (R Z5019 u14 14) u78 78),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1995 7),Z6407,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2941 57),Z7303,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4223,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1296,Z5227,Z1296,Z1296⟩,⟨(R (R u107 Z2236 107) u123 123),(R (R Z6777 u52 52) u116 116),(R (R u107 Z2236 107) u123 123),(R (R u107 Z2236 107) u123 123)⟩,⟨(R u126 Z3294 126),Z7553,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R Z595 u75 75),(R (R Z4745 u14 14) u78 78),(R Z595 u75 75),(R Z595 u75 75)⟩,⟨Z1633,Z5531,Z1633,Z1633⟩,⟨(R u126 Z2382 126),Z6920,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3522,(R (R Z7851 u52 52) u116 116),Z3522,Z3522⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4916 u14 14) u78 78) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1764,Z5970,Z1764,Z1764⟩,⟨Z2567,Z7114,Z2567,Z2567⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3835,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z909,(R (R (R Z4944 u14 14) u78 78) u90 90),Z909,Z909⟩,⟨(R u104 Z1845 104),Z6110,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2655,(R Z7179 u75 75),Z2655,Z2655⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4080 u14 14) u78 78),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5063 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u120 (R u104 Z2070 104) 120),(R (R Z6594 u52 52) u116 116),(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7392,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z440,Z4383,Z440,Z440⟩,⟨Z1459,Z5296,Z1459,Z1459⟩,⟨(R u107 Z2272 107),Z6809,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3355,Z7674,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z714 7),(R Z4791 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1666 1),Z5665,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2435,(R (R Z6980 u52 52) u116 116),Z2435,Z2435⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3876,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z976,(R (R Z4979 u14 14) u78 78),Z976,Z976⟩,⟨Z1899,(R (R Z6194 u28 28) u75 75),Z1899,Z1899⟩,⟨(R u62 Z2790 62),(R Z7220 u75 75),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4102 u14 14) u78 78),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1174 71),(R Z5117 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6720,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7447 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R Z515 u43 43),Z4566,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u126 Z1530 126),(R Z5346 u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2294,(R Z6841 u28 28),Z2294,Z2294⟩,⟨Z3424,(R Z7751 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z768,Z4851,Z768,Z768⟩,⟨Z1720,Z5732,Z1720,Z1720⟩,⟨(R (R Z2479 u40 40) u64 64),Z7031,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3976 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u117 Z1064 117),(R (R Z5001 u14 14) u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u104 Z1954 104),(R (R Z6342 u52 52) u116 116),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u120 Z2860 120),(R Z7261 u75 75),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4159 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u120 Z1228 120),(R Z5176 u84 84),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2175,(R (R Z6754 u28 28) u75 75),Z2175,Z2175⟩,⟨(R Z3232 u64 64),Z7494,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z583,Z4706,Z583,Z583⟩,⟨Z1589,(R Z5376 u90 90),Z1589,Z1589⟩,⟨(R Z2345 u125 125),Z6870,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3472,(R (R Z7806 u52 52) u116 116),Z3472,Z3472⟩⟩,⟨⟨(R Z807 u78 78),Z4897,(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1752,Z5827,Z1752,Z1752⟩,⟨(R u57 Z2522 57),Z7078,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3733⟩⟩,⟨⟨⟨Z164,(R (R (R Z4057 u14 14) u78 78) u90 90),Z164,Z164⟩,⟨Z1107,(R (R Z5031 u14 14) u78 78),Z1107,Z1107⟩,⟨(R u104 (R u71 Z2010 71) 104),(R (R Z6442 u52 52) u116 116),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u57 Z2945 57),Z7320,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4251,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5248,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R u107 (R Z2241 u75 75) 107) u123 123),Z6782,(R (R u107 (R Z2241 u75 75) 107) u123 123),(R (R u107 (R Z2241 u75 75) 107) u123 123)⟩,⟨(R u126 (R u120 Z3304 120) 126),Z7581,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z615,(R Z4751 u84 84),Z615,Z615⟩,⟨Z1638,Z5536,Z1638,Z1638⟩,⟨(R Z2396 u78 78),(R Z6936 u28 28),(R Z2396 u78 78),(R Z2396 u78 78)⟩,Z3531⟩,⟨⟨(R u65 Z851 65),(R (R Z4923 u14 14) u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1788,(R Z5990 u28 28),Z1788,Z1788⟩,⟨(R Z2584 u52 52),(R Z7130 u28 28),(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3858,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z915 u90 90),(R (R (R Z4950 u14 14) u78 78) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u104 Z1851 104),Z6118,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R (R Z2663 u116 116) u123 123),(R (R Z7192 u28 28) u75 75),(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z4084 u14 14) u78 78),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u7 Z1146 7),(R Z5072 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u104 Z2074 104),(R (R Z6622 u52 52) u116 116),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u57 Z3020 57),Z7403,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z461 u14 14),Z4414,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1471 u30 30),Z5306,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u107 Z2276 107),(R (R Z6816 u52 52) u116 116),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3375,(R (R (R Z7695 u28 28) u52 52) u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z722 7),(R Z4797 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1694 65),Z5686,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u107 Z2440 107),(R Z6993 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3612⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3880,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z4984 u14 14) u78 78),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u117 Z1905 117),(R Z6222 u75 75),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2842,(R (R Z7238 u28 28) u75 75),Z2842,Z2842⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4115 u14 14) u78 78),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1187,(R Z5128 u84 84),Z1187,Z1187⟩,⟨Z2140,Z6725,Z2140,Z2140⟩,⟨(R u62 Z3182 62),Z7453,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z546,Z4587,Z546,Z546⟩,⟨Z1553,(R Z5357 u90 90),Z1553,Z1553⟩,⟨Z2316,(R Z6847 u28 28),Z2316,Z2316⟩,⟨Z3430,(R (R (R Z7757 u28 28) u52 52) u116 116),Z3430,Z3430⟩⟩,⟨⟨(R Z779 u14 14),Z4858,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1729,Z5746,Z1729,Z1729⟩,⟨Z2487,(R (R Z7043 u28 28) u75 75),Z2487,Z2487⟩,Z3663⟩⟩,⟨⟨⟨Z88,Z4010,Z88,Z88⟩,⟨Z1077,(R (R Z5006 u14 14) u78 78),Z1077,Z1077⟩,⟨(R u104 Z1961 104),Z6366,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u117 Z2866 117),(R (R (R Z7276 u52 52) u75 75) u116 116),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4182 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1244 57),(R Z5196 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2185,(R Z6760 u75 75),Z2185,Z2185⟩,⟨Z3257,(R (R Z7510 u52 52) u116 116),Z3257,Z3257⟩⟩,⟨⟨Z587,(R (R (R Z4735 u14 14) u78 78) u90 90),Z587,Z587⟩,⟨(R u91 Z1597 91),(R Z5390 u90 90),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u62 Z2351 62),(R (R Z6881 u52 52) u116 116),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3501,(R (R Z7817 u52 52) u116 116),Z3501,Z3501⟩⟩,⟨⟨Z811,(R (R (R Z4907 u14 14) u78 78) u84 84),Z811,Z811⟩,⟨Z1756,Z5846,Z1756,Z1756⟩,⟨(R u121 Z2541 121),Z7086,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3741⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4066 u14 14) u78 78),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1114,(R (R Z5037 u14 14) u78 78),Z1114,Z1114⟩,⟨(R u71 Z2018 71),Z6478,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2951 121),Z7337,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z387,(R Z4275 u90 90),Z387,Z387⟩,⟨(R u91 Z1378 91),Z5258,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2255,Z6786,Z2255,Z2255⟩,⟨Z3319,(R (R Z7610 u52 52) u116 116),Z3319,Z3319⟩⟩,⟨⟨Z638,(R Z4758 u84 84),Z638,Z638⟩,⟨Z1643,Z5575,Z1643,Z1643⟩,⟨Z2409,(R Z6949 u28 28),Z2409,Z2409⟩,Z3546⟩,⟨⟨Z859,(R (R Z4927 u14 14) u78 78),Z859,Z859⟩,⟨(R u107 Z1796 107),Z6014,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R (R Z2607 u116 116) u118 118),Z7148,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3862,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z938 u27 27),(R (R Z4968 u14 14) u78 78),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1859,Z6134,Z1859,Z1859⟩,⟨(R u117 Z2761 117),(R Z7199 u75 75),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z289,(R (R Z4092 u14 14) u78 78),Z289,Z289⟩,⟨(R u71 Z1158 71),(R (R Z5081 u84 84) u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2083,(R (R Z6694 u52 52) u116 116),Z2083,Z2083⟩,⟨(R (R Z3092 u52 52) u64 64),Z7419,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z481,Z4442,Z481,Z481⟩,⟨Z1481,(R Z5333 u90 90),Z1481,Z1481⟩,⟨Z2280,Z6825,Z2280,Z2280⟩,⟨Z3384,(R (R Z7716 u52 52) u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z739 71),Z4816,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1701 65),Z5696,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2454,(R (R (R Z6999 u28 28) u52 52) u116 116),Z2454,Z2454⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3886,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1044,(R (R Z4990 u14 14) u78 78),Z1044,Z1044⟩,⟨Z1924,Z6271,Z1924,Z1924⟩,⟨(R Z2850 u56 56),(R Z7244 u75 75),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4123 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1205 u56 56),(R Z5142 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2151,Z6733,Z2151,Z2151⟩,⟨(R u126 Z3202 126),(R (R Z7466 u52 52) u116 116),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z551,Z4646,Z551,Z551⟩,⟨Z1563,(R Z5363 u90 90),Z1563,Z1563⟩,⟨Z2321,Z6856,Z2321,Z2321⟩,⟨Z3441,(R (R (R Z7768 u28 28) u52 52) u116 116),Z3441,Z3441⟩⟩,⟨⟨Z791,Z4866,Z791,Z791⟩,⟨Z1740,Z5772,Z1740,Z1740⟩,⟨(R u104 Z2491 104),(R Z7050 u75 75),(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3677⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4030,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1092,(R (R Z5013 u14 14) u78 78),Z1092,Z1092⟩,⟨(R Z1975 u118 118),(R (R Z6394 u52 52) u116 116),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),(R (R (R Z7290 u52 52) u75 75) u116 116),(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u7 Z340 7),Z4200,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5206 u90 90),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u107 Z2216 107),(R Z6769 u28 28),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R (R Z3263 u123 123) u125 125),(R Z7523 u28 28),(R (R Z3263 u123 123) u125 125),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨Z591,(R (R Z4740 u14 14) u78 78),Z591,Z591⟩,⟨Z1614,(R Z5401 u90 90),Z1614,Z1614⟩,⟨(R u62 Z2362 62),(R Z6910 u75 75),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3515,(R (R Z7830 u52 52) u116 116),Z3515,Z3515⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4911 u14 14) u78 78) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1760,(R (R Z5947 u52 52) u116 116),Z1760,Z1760⟩,⟨(R u121 Z2548 121),Z7094,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3756⟩⟩,⟨⟨⟨(R Z192 u84 84),(R (R Z4072 u14 14) u78 78),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R Z1125 u118 118),(R (R Z5045 u14 14) u78 78),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2023 71),Z6518,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2962 121),Z7349,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4288 u90 90),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R u91 (R Z1392 u75 75) 91) u123 123),Z5267,(R (R u91 (R Z1392 u75 75) 91) u123 123),(R (R u91 (R Z1392 u75 75) 91) u123 123)⟩,⟨Z2259,Z6795,Z2259,Z2259⟩,⟨Z3325,(R (R Z7628 u52 52) u116 116),Z3325,Z3325⟩⟩,⟨⟨(R Z647 u78 78),Z4774,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1651,Z5603,Z1651,Z1651⟩,⟨(R Z2427 u43 43),(R (R Z6957 u52 52) u116 116),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3564⟩,⟨⟨Z875,(R (R Z4932 u14 14) u78 78),Z875,Z875⟩,⟨(R u107 Z1808 107),Z6054,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2613,(R (R Z7161 u52 52) u116 116),Z2613,Z2613⟩,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3825,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z887,(R (R (R Z4940 u14 14) u78 78) u90 90),Z887,Z887⟩,⟨Z1827,(R (R Z6094 u52 52) u116 116),Z1827,Z1827⟩,⟨(R Z2638 u52 52),(R Z7176 u75 75),(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4077 u14 14) u78 78),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5057 u84 84) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u120 (R u104 Z2064 104) 120),(R (R (R Z6562 u28 28) u52 52) u116 116),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7367,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4312 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1439,Z5286,Z1439,Z1439⟩,⟨(R u107 Z2269 107),(R (R Z6804 u52 52) u116 116),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3351,(R Z7649 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z707 7),(R Z4787 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1657,Z5652,Z1657,Z1657⟩,⟨(R u107 Z2432 107),(R Z6972 u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3873,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z966 u84 84),(R (R Z4974 u14 14) u78 78),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1894 u53 53),(R Z6187 u75 75),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R Z7213 u52 52) u75 75) u116 116),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4097 u14 14) u78 78),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1169 71),(R Z5105 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2119 121),Z6716,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3119 u116 116) u123 123),(R (R Z7442 u52 52) u116 116),(R (R Z3119 u116 116) u123 123),(R (R Z3119 u116 116) u123 123)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4546,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R Z1496 u125 125),(R Z5342 u90 90),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2285,Z6833,Z2285,Z2285⟩,⟨Z3413,(R Z7745 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R Z754 u75 75),Z4847,(R Z754 u75 75),(R Z754 u75 75)⟩,⟨Z1714,Z5715,Z1714,Z1714⟩,⟨(R (R Z2475 u40 40) u64 64),Z7015,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3973 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1054,(R (R Z4996 u14 14) u78 78),Z1054,Z1054⟩,⟨Z1949,(R Z6310 u28 28),Z1949,Z1949⟩,⟨(R u120 Z2856 120),(R (R Z7253 u28 28) u75 75),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4135 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1222,(R Z5156 u84 84),Z1222,Z1222⟩,⟨Z2161,(R Z6748 u75 75),Z2161,Z2161⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R (R Z7484 u52 52) u116 116),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨Z561,Z4674,Z561,Z561⟩,⟨(R u91 Z1585 91),(R Z5372 u90 90),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2336,Z6863,Z2336,Z2336⟩,⟨Z3469,(R (R Z7792 u52 52) u116 116),Z3469,Z3469⟩⟩,⟨⟨Z804,Z4887,Z804,Z804⟩,⟨Z1749,Z5788,Z1749,Z1749⟩,⟨Z2503,Z7068,Z2503,Z2503⟩,Z3713⟩⟩,⟨⟨⟨Z161,(R (R (R Z4052 u14 14) u78 78) u84 84),Z161,Z161⟩,⟨Z1103,(R (R Z5020 u14 14) u78 78),Z1103,Z1103⟩,⟨(R u7 Z1996 7),(R Z6410 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2942 57),Z7304,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4227,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5229,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R u107 (R Z2238 u75 75) 107) u123 123),Z6779,(R (R u107 (R Z2238 u75 75) 107) u123 123),(R (R u107 (R Z2238 u75 75) 107) u123 123)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z7561,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R Z596 u75 75),(R (R Z4746 u14 14) u78 78),(R Z596 u75 75),(R Z596 u75 75)⟩,⟨Z1634,Z5532,Z1634,Z1634⟩,⟨(R u126 Z2386 126),Z6926,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3524,(R (R Z7852 u52 52) u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4919 u14 14) u78 78) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1768,Z5974,Z1768,Z1768⟩,⟨Z2579,(R (R Z7116 u52 52) u116 116),Z2579,Z2579⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3840,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z4945 u14 14) u78 78) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1846,Z6111,Z1846,Z1846⟩,⟨Z2658,(R Z7182 u75 75),Z2658,Z2658⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4081 u14 14) u78 78),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5066 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u104 Z2071 104),Z6599,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7393 u52 52) u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z450,Z4391,Z450,Z450⟩,⟨Z1461,Z5297,Z1461,Z1461⟩,⟨(R u107 Z2273 107),Z6810,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3357,Z7682,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z716 7),(R Z4792 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1672 1),Z5666,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2437,(R Z6982 u28 28),Z2437,Z2437⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3877,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z982,(R (R Z4980 u14 14) u78 78),Z982,Z982⟩,⟨(R u117 Z1900 117),(R Z6198 u75 75),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u62 Z2792 62),(R (R (R Z7225 u52 52) u75 75) u116 116),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4103 u14 14) u78 78),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1175 71),(R Z5122 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2126 121),(R Z6721 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7449 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R (R Z517 u27 27) u43 43),Z4567,(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨(R u126 Z1535 126),(R Z5352 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2295,(R Z6844 u28 28),Z2295,Z2295⟩,⟨Z3425,(R (R (R Z7752 u28 28) u52 52) u116 116),Z3425,Z3425⟩⟩,⟨⟨Z775,Z4852,Z775,Z775⟩,⟨Z1723,Z5737,Z1723,Z1723⟩,⟨(R (R Z2480 u40 40) u64 64),(R (R Z7032 u52 52) u116 116),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3982,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u117 Z1067 117),(R (R Z5002 u14 14) u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1955,Z6354,Z1955,Z1955⟩,⟨(R u117 Z2862 117),(R Z7262 u75 75),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4162 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1229 u84 84),(R Z5181 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2177,(R Z6756 u75 75),Z2177,Z2177⟩,⟨(R Z3233 u64 64),(R (R Z7499 u52 52) u116 116),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z584,Z4708,Z584,Z584⟩,⟨(R u91 Z1590 91),(R Z5377 u90 90),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2346 u125 125),(R (R Z6872 u52 52) u116 116),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3489,Z7812,Z3489,Z3489⟩⟩,⟨⟨(R Z808 u78 78),Z4903,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1753,Z5831,Z1753,Z1753⟩,⟨(R Z2530 u53 53),(R (R Z7080 u52 52) u116 116),(R Z2530 u53 53),(R Z2530 u53 53)⟩,Z3735⟩⟩,⟨⟨⟨Z178,(R (R (R Z4058 u14 14) u78 78) u90 90),Z178,Z178⟩,⟨Z1108,(R (R Z5034 u14 14) u78 78),Z1108,Z1108⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6447,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u57 Z2946 57),Z7328,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4259 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u91 Z1368 91),Z5251,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2242,(R Z6783 u28 28),Z2242,Z2242⟩,⟨(R u126 (R u120 Z3305 120) 126),(R (R Z7586 u52 52) u116 116),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z618,(R (R Z4752 u84 84) u90 90),Z618,Z618⟩,⟨Z1639,Z5541,Z1639,Z1639⟩,⟨Z2401,Z6942,Z2401,Z2401⟩,Z3534⟩,⟨⟨(R u65 Z853 65),(R (R Z4924 u14 14) u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1790 u43 43),Z5998,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2585,(R Z7133 u28 28),Z2585,Z2585⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3859,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z4951 u14 14) u78 78) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1853,Z6122,Z1853,Z1853⟩,⟨(R (R Z2664 u116 116) u123 123),(R Z7193 u75 75),(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩⟩,⟨⟨Z270,(R (R Z4089 u14 14) u78 78),Z270,Z270⟩,⟨(R u7 Z1148 7),(R (R Z5075 u84 84) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u120 (R u104 Z2075 104) 120),Z6638,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R u57 Z3029 57),Z7407,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z462 u14 14),Z4419,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1472 u30 30),Z5312,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u107 Z2277 107),Z6818,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3376,(R Z7696 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z723 7),(R Z4798 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1695 65),Z5687,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u107 Z2444 107),(R Z6994 u28 28),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3881,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z4985 u14 14) u78 78),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u117 Z1911 117),(R (R (R Z6226 u52 52) u75 75) u116 116),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2843,(R Z7240 u75 75),Z2843,Z2843⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4116 u14 14) u78 78),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1193,(R Z5132 u84 84),Z1193,Z1193⟩,⟨Z2141,Z6727,Z2141,Z2141⟩,⟨(R u62 Z3191 62),Z7457,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z547,Z4624,Z547,Z547⟩,⟨Z1555,(R Z5358 u90 90),Z1555,Z1555⟩,⟨Z2318,Z6849,Z2318,Z2318⟩,⟨Z3433,(R Z7763 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R Z780 u14 14),Z4861,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1732,Z5762,Z1732,Z1732⟩,⟨(R u104 Z2488 104),(R Z7044 u75 75),(R u104 Z2488 104),(R u104 Z2488 104)⟩,Z3668⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4018,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1079,(R (R Z5007 u14 14) u78 78),Z1079,Z1079⟩,⟨(R u104 Z1963 104),Z6374,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u120 (R u104 Z2912 104) 120),(R Z7279 u75 75),(R u120 (R u104 Z2912 104) 120),(R u120 (R u104 Z2912 104) 120)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4187 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1245 57),(R Z5197 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2186,(R (R (R Z6762 u52 52) u75 75) u116 116),Z2186,Z2186⟩,⟨(R (R Z3258 u123 123) u125 125),(R Z7512 u28 28),(R (R Z3258 u123 123) u125 125),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨Z588,(R (R Z4737 u14 14) u78 78),Z588,Z588⟩,⟨(R u91 Z1598 91),(R Z5391 u90 90),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u62 Z2354 62),(R (R Z6883 u52 52) u116 116),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3505,(R (R Z7821 u52 52) u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4908 u14 14) u78 78) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1757,Z5852,Z1757,Z1757⟩,⟨(R u121 Z2542 121),Z7088,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3750⟩⟩,⟨⟨⟨Z189,(R (R Z4067 u14 14) u78 78),Z189,Z189⟩,⟨Z1116,(R (R Z5040 u14 14) u78 78),Z1116,Z1116⟩,⟨(R u71 Z2019 71),Z6491,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2952 121),Z7339,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4283 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R u91 Z1389 91) u123 123),Z5260,(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2256,Z6787,Z2256,Z2256⟩,⟨Z3321,(R (R Z7616 u52 52) u116 116),Z3321,Z3321⟩⟩,⟨⟨Z641,(R Z4762 u84 84),Z641,Z641⟩,⟨Z1644,Z5586,Z1644,Z1644⟩,⟨Z2411,Z6950,Z2411,Z2411⟩,Z3547⟩,⟨⟨Z864,(R (R Z4929 u14 14) u78 78),Z864,Z864⟩,⟨(R u107 Z1799 107),(R (R Z6022 u52 52) u116 116),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R (R Z2608 u116 116) u118 118),Z7149,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3863,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z940,(R (R Z4969 u14 14) u78 78),Z940,Z940⟩,⟨(R u104 Z1862 104),Z6154,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u117 Z2764 117),(R (R (R Z7200 u52 52) u75 75) u116 116),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z292,(R (R Z4093 u14 14) u78 78),Z292,Z292⟩,⟨(R u71 Z1161 71),(R (R Z5086 u84 84) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2089 57),(R (R Z6695 u52 52) u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z7421 u52 52) u116 116),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4511,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1485,(R Z5334 u90 90),Z1485,Z1485⟩,⟨Z2281,(R Z6829 u28 28),Z2281,Z2281⟩,⟨Z3385,Z7719,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z740 71),Z4828,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1703 65),Z5701,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2455,Z7001,Z2455,Z2455⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3895,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1046 u53 53),(R (R Z4991 u14 14) u78 78),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1931,Z6278,Z1931,Z1931⟩,⟨(R u120 (R u117 Z2852 117) 120),(R (R (R Z7246 u52 52) u75 75) u116 116),(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4124 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1206 u56 56),(R Z5146 u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2154,Z6734,Z2154,Z2154⟩,⟨(R u126 Z3203 126),Z7467,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z553,Z4648,Z553,Z553⟩,⟨(R Z1574 u27 27),(R Z5365 u90 90),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2323,Z6857,Z2323,Z2323⟩,⟨Z3443,(R (R Z7774 u52 52) u116 116),Z3443,Z3443⟩⟩,⟨⟨Z794,Z4867,Z794,Z794⟩,⟨Z1741,Z5773,Z1741,Z1741⟩,⟨(R u104 Z2495 104),(R (R (R Z7051 u52 52) u75 75) u116 116),(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3707⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4042,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1097 u30 30),(R (R Z5014 u14 14) u78 78),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1990 7),Z6398,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2938 57),(R (R (R Z7292 u52 52) u75 75) u116 116),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4207,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5207 u90 90),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u107 Z2217 107),Z6772,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u126 Z3291 126),(R (R (R Z7529 u28 28) u52 52) u116 116),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z592,(R (R Z4741 u14 14) u78 78),Z592,Z592⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5402 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u62 Z2365 62),(R Z6913 u75 75),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3517,(R (R Z7832 u52 52) u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z4913 u14 14) u78 78) u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1761,Z5954,Z1761,Z1761⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7097 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3757⟩⟩,⟨⟨⟨Z194,(R (R Z4073 u14 14) u78 78),Z194,Z194⟩,⟨(R Z1126 u118 118),(R (R Z5046 u14 14) u78 78),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u104 Z2058 104),(R (R Z6526 u52 52) u116 116),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u121 Z2963 121),(R Z7358 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4291 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R u91 (R Z1393 u75 75) 91) u123 123),Z5270,(R (R u91 (R Z1393 u75 75) 91) u123 123),(R (R u91 (R Z1393 u75 75) 91) u123 123)⟩,⟨Z2260,(R Z6796 u28 28),Z2260,Z2260⟩,⟨Z3326,(R (R Z7630 u52 52) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R Z649 u78 78),Z4777,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1653,Z5606,Z1653,Z1653⟩,⟨(R u107 Z2428 107),Z6958,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3566⟩,⟨⟨Z877,(R (R Z4935 u14 14) u78 78),Z877,Z877⟩,⟨Z1814,Z6058,Z1814,Z1814⟩,⟨Z2632,(R (R Z7168 u52 52) u116 116),Z2632,Z2632⟩,Z3813⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30268 ok30268)
