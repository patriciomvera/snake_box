import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s32614 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457381) (lf 90117) (lf 90117)) (node (lf 15235080355) (lf 981890277923356712) (lf 15235080355) (lf 15235080355)) (node (lf 48933703852103) (lf 76971182751752) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040911047) (lf 909809593470238742) (lf 16040911047) (lf 16040911047))) (node (node (lf 1155211) (lf 94567328546860) (lf 1155211) (lf 1155211)) (node (lf 130303739076749) (lf 8486511174787770613804) (lf 130303739076749) (lf 130303739076749)) (node (lf 62128917192781) (lf 891806189405683720) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114718383) (lf 8191246171619522560036) (lf 17114718383) (lf 17114718383))) (node (node (lf 12013707411) (lf 1026940570868416602) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503578662) (lf 1080990361923141684) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9076798001593970114710) (lf 828747003226963980) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310257855) (lf 972885277557784644) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 88521223348365) (lf 918820090991411228) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362592305) (lf 9150593972437638709312) (lf 4362592305) (lf 4362592305)) (node (lf 140202699612367) (lf 882806691967041556) (lf 140202699612367) (lf 140202699612367)) (lf 3457321))) (node (node (node (lf 1597573) (lf 3506545) (lf 1597573) (lf 1597573)) (node (lf 125355399856260) (lf 94561892728876) (lf 125355399856260) (lf 125355399856260)) (node (lf 13893214411) (lf 1071938082556772360) (lf 13893214411) (lf 13893214411)) (node (lf 136355549855972) (lf 101165405175834) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 7527046280383705464964) (lf 119855827861556) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449600047) (lf 4832313396) (lf 7449600047) (lf 7449600047)) (node (lf 14698569923) (lf 891817184522125320) (lf 14698569923) (lf 14698569923)) (node (lf 811059) (lf 1071957877524906022) (lf 811059) (lf 811059))) (node (node (lf 5838725143) (lf 1080949679992406044) (lf 5838725143) (lf 5838725143)) (node (lf 135801968320663) (lf 1035927976699035702) (lf 135801968320663) (lf 135801968320663)) (node (lf 1794139) (lf 7969786150348663422988) (lf 1794139) (lf 1794139)) (lf 3482023)) (node (node (lf 6375596059) (lf 8486484144393913319452) (lf 6375596059) (lf 6375596059)) (node (lf 5570617411) (lf 1144034160575987784) (lf 5570617411) (lf 5570617411)) (node (lf 1585320401457315872) (lf 7305604289999667413014) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3424567))) (node (node (node (lf 1409392645) (lf 3441023) (lf 1409392645) (lf 1409392645)) (node (lf 1035927981531652230) (lf 8043600165833586163756) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 130305886871749) (lf 891797393312530440) (lf 130305886871749) (lf 130305886871749)) (node (lf 130857051963562) (lf 882793493264105504) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1302663) (lf 9060286522) (lf 1302663) (lf 1302663)) (node (lf 62126769446957) (lf 1080969471201902644) (lf 62126769446957) (lf 62126769446957)) (node (lf 120960776175764) (lf 972888576092618760) (lf 120960776175764) (lf 120960776175764)) (node (lf 8523800631) (lf 101166881570864) (lf 8523800631) (lf 8523800631))) (node (node (lf 5972877321) (lf 864776894657495068) (lf 5972877321) (lf 5972877321)) (node (lf 532539) (lf 1026926274868150330) (lf 532539) (lf 532539)) (node (lf 1810651) (lf 675621313334919188) (lf 1810651) (lf 1810651)) (lf 3260687)) (node (node (lf 53328528793629) (lf 1008900880973791272) (lf 53328528793629) (lf 53328528793629)) (node (lf 97926681079912863791333380) (lf 9150666036628746534988) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504023779) (lf 6494001593950499291158) (lf 15504023779) (lf 15504023779)) (lf 3408201))) (node (node (node (lf 319495) (lf 1080949681536499740) (lf 319495) (lf 319495)) (node (lf 1417261) (lf 8265006130714777223212) (lf 1417261) (lf 1417261)) (node (lf 5302214727) (lf 855774093314916360) (lf 5302214727) (lf 5302214727)) (node (lf 69826438291503) (lf 7969759141945038684196) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5436088337) (lf 112159246352456) (lf 5436088337) (lf 5436088337)) (node (lf 1080969475564880044) (lf 1008923970718318644) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 135804653084887) (lf 7305577262904345001996) (lf 135804653084887) (lf 135804653084887)) (node (lf 25233924214) (lf 999906881764573252) (lf 25233924214) (lf 25233924214))) (node (node (lf 120407060603027) (lf 8486322014807327686684) (lf 120407060603027) (lf 120407060603027)) (node (lf 96111964126363120197550110) (lf 1117004865827602490) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 52232909938767) (lf 6272631656766815633428) (lf 52232909938767) (lf 52232909938767)) (lf 3277083)) (node (node (lf 1008911880453079196) (lf 100059450884136) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 98530627489893313900199942) (lf 8855473106447699329120) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15369789605) (lf 882806692101259286) (lf 15369789605) (lf 15369789605)) (lf 3539287)))) (node (node (node (node (lf 548871) (lf 3408231) (lf 548871) (lf 548871)) (node (lf 1351717) (lf 139646433034280) (lf 1351717) (lf 1351717)) (node (lf 44535120437257) (lf 720657306387382280) (lf 44535120437257) (lf 44535120437257)) (node (lf 15503777959) (lf 8191327228716233981974) (lf 15503777959) (lf 15503777959))) (node (node (lf 1155085) (lf 94567060275244) (lf 1155085) (lf 1155085)) (node (lf 1062944631225090188) (lf 100059450884148) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 101553901283135817486237712) (lf 891809487940616200) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1974385) (lf 828755801064947750) (lf 1974385) (lf 1974385))) (node (node (lf 14161207443) (lf 1117015861950873696) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957911) (lf 100060390441014) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510288983) (lf 6125039685380314759180) (lf 6510288983) (lf 6510288983)) (node (lf 140204243140798) (lf 972886377069412422) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 720662262378037388) (lf 1116978477548503068) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115691389089) (lf 9371981922920320254016) (lf 106115691389089) (lf 106115691389089)) (node (lf 9371954918371161194702) (lf 999900282278887444) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3244331))) (node (node (node (lf 1204363) (lf 3375481) (lf 1204363) (lf 1204363)) (node (lf 56627600613411) (lf 963864884029063212) (lf 56627600613411) (lf 56627600613411)) (node (lf 14698537163) (lf 792716001010696200) (lf 14698537163) (lf 14698537163)) (node (lf 16644964582) (lf 828752502127362080) (lf 16644964582) (lf 16644964582))) (node (node (lf 647179) (lf 126450682724363) (lf 647179) (lf 647179)) (node (lf 16040468655) (lf 123151745237044) (lf 16040468655) (lf 16040468655)) (node (lf 14564352149) (lf 891820483057057800) (lf 14564352149) (lf 14564352149)) (node (lf 2023603) (lf 7969876236634862157862) (lf 2023603) (lf 2023603))) (node (node (lf 118209782145171) (lf 774704901707366428) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076626847213796245654) (lf 9371864823832450269238) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610379350219) (lf 7305793435686459179020) (lf 122610379350219) (lf 122610379350219)) (lf 3227913)) (node (node (lf 10805829787) (lf 8855446047466539712540) (lf 10805829787) (lf 10805829787)) (node (lf 14161584323) (lf 1144040757645852744) (lf 14161584323) (lf 14161584323)) (node (lf 123710025212065) (lf 828750302432985110) (lf 123710025212065) (lf 123710025212065)) (lf 3350935))) (node (node (node (lf 4630683653) (lf 9060024331) (lf 4630683653) (lf 4630683653)) (node (lf 26940786663433) (lf 864785690750566444) (lf 26940786663433) (lf 26940786663433)) (node (lf 121509793800333) (lf 747685501624123400) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941677) (lf 7969885240535582031904) (lf 1941677) (lf 1941677))) (node (node (lf 1695903) (lf 117656804573242) (lf 1695903) (lf 1695903)) (node (lf 91882494582086001678942224) (lf 117653516124212) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 48934106488855) (lf 999917870841004040) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114800375) (lf 882802289357127728) (lf 17114800375) (lf 17114800375))) (node (node (lf 5972959241) (lf 981870486713958428) (lf 5972959241) (lf 5972959241)) (node (lf 532533) (lf 112155286896698) (lf 532533) (lf 532533)) (node (lf 15101305037) (lf 6125012668180596998164) (lf 15101305037) (lf 15101305037)) (lf 3211543)) (node (node (lf 53330676293661) (lf 3892740136) (lf 53330676293661) (lf 53330676293661)) (node (lf 125907840311491) (lf 8486511197877514797142) (lf 125907840311491) (lf 125907840311491)) (node (lf 1892579) (lf 7969741119849947774998) (lf 1892579) (lf 1892579)) (lf 3195211))) (node (node (node (lf 1630343) (lf 9328558120) (lf 1630343) (lf 1630343)) (node (lf 3020251149) (lf 918828887084433452) (lf 3020251149) (lf 3020251149)) (node (lf 7449731143) (lf 90165322481672) (lf 7449731143) (lf 7449731143)) (node (lf 13503584176538181550126) (lf 7969786163542802956324) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 11879587985) (lf 123151745351687) (lf 11879587985) (lf 11879587985)) (node (lf 1080969475564863632) (lf 1144031961552699444) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 135804250415255) (lf 8191020978444014092300) (lf 135804250415255) (lf 135804250415255)) (node (lf 16712130745) (lf 972886383511928902) (lf 16712130745) (lf 16712130745))) (node (node (lf 981870491076804746) (lf 85766739279900) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 140200686117047) (lf 1144031961552699450) (lf 140200686117047) (lf 140200686117047)) (node (lf 105785658228184424664121374) (lf 738671708118220820) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3277089)) (node (node (lf 1335331) (lf 1026920777309929512) (lf 1335331) (lf 1335331)) (node (lf 118211393151171) (lf 9372026979807314968678) (lf 118211393151171) (lf 118211393151171)) (node (lf 130307497435301) (lf 999900282413105174) (lf 130307497435301) (lf 130307497435301)) (lf 3211615)))) (node (node (node (node (lf 286739) (lf 3244399) (lf 286739) (lf 286739)) (node (lf 55528894341157) (lf 1008923970718318632) (lf 55528894341157) (lf 55528894341157)) (node (lf 12101460473106039078920) (lf 101165002031112) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 135805726941351) (lf 720660608143589402) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 81000834017446539126980612) (lf 1080958477897957420) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288719399) (lf 963870381587218484) (lf 3288719399) (lf 3288719399)) (node (lf 6107619411) (lf 107764488110088) (lf 6107619411) (lf 6107619411)) (node (lf 1657386792661942320) (lf 7969786164642314584102) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1220629) (lf 1144046255808168048) (lf 1220629) (lf 1220629)) (node (lf 101717107859607) (lf 1080963973643714614) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510288969) (lf 828752500785184780) (lf 6510288969) (lf 6510288969)) (lf 3187075)) (node (node (lf 990879889489035404) (lf 8855355975473992138780) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 106115624272048) (lf 1117004865827602504) (lf 106115624272048) (lf 106115624272048)) (node (lf 9371954918370892693662) (lf 882786896194338836) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3211569))) (node (node (node (lf 1597587) (lf 3473785) (lf 1597587) (lf 1597587)) (node (lf 88859811120682653817520134) (lf 1035922479140732972) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535388921925) (lf 891795194289242120) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040878283) (lf 7969741125347505913888) (lf 16040878283) (lf 16040878283))) (node (node (lf 1187979) (lf 100064886734902) (lf 1187979) (lf 1187979)) (node (lf 12819226791) (lf 136347495383092) (lf 12819226791) (lf 12819226791)) (node (lf 14832836805) (lf 999906875724562440) (lf 14832836805) (lf 14832836805)) (node (lf 135255098540210) (lf 8191327237512327004198) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 963870385950048390) (lf 8043555121041219354652) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12886417590) (lf 8855446061760190873654) (lf 12886417590) (lf 12886417590)) (node (lf 122610245001371) (lf 972854491232206860) (lf 122610245001371) (lf 122610245001371)) (lf 3195149)) (node (node (lf 10671579287) (lf 9371972895929856196636) (lf 10671579287) (lf 10671579287)) (node (lf 15235342531) (lf 8855419052257054507084) (lf 15235342531) (lf 15235342531)) (node (lf 1013431976714764448) (lf 6125057705276382412822) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3227973))) (node (node (node (lf 13221601413) (lf 774704907143184412) (lf 13221601413) (lf 13221601413)) (node (lf 1333091880732491784) (lf 1008900880973905964) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 1062962225558880396) (lf 891800691847462920) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 15906676941) (lf 6272640672762163413028) (lf 15906676941) (lf 15906676941))) (node (node (lf 1140957193) (lf 131950724382778) (lf 1140957193) (lf 1140957193)) (node (lf 106114751783085) (lf 131948912115764) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232641372183) (lf 5903624713299868942348) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114783975) (lf 972874282441506864) (lf 17114783975) (lf 17114783975))) (node (node (lf 1261056276323008520) (lf 1080949679992504348) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 434205) (lf 131948912115770) (lf 434205) (lf 434205)) (node (lf 14832738461) (lf 6051252713483388846100) (lf 14832738461) (lf 14832738461)) (lf 3326231)) (node (node (lf 123705863954589) (lf 117653515960360) (lf 123705863954589) (lf 123705863954589)) (node (lf 15369543813) (lf 9371972927815693402198) (lf 15369543813) (lf 15369543813)) (node (lf 1859747) (lf 7305676347593705472022) (lf 1859747) (lf 1859747)) (lf 3178833))) (node (node (node (lf 2751602697) (lf 9060286504) (lf 2751602697) (lf 2751602697)) (node (lf 97318390292621) (lf 8855355984270085161004) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714443) (lf 101166210138120) (lf 16040714443) (lf 16040714443)) (node (lf 16175194287) (lf 972878685588357156) (lf 16175194287) (lf 16175194287))) (node (node (lf 1812111379) (lf 131950455947336) (lf 1812111379) (lf 1812111379)) (node (lf 12282388643) (lf 1080983764853276724) (lf 12282388643) (lf 12282388643)) (node (lf 122609976533143) (lf 6493929530858903093260) (lf 122609976533143) (lf 122609976533143)) (node (lf 1933532) (lf 122058139484240) (lf 1933532) (lf 1933532))) (node (node (lf 18143888236557) (lf 1008892084880883740) (lf 18143888236557) (lf 18143888236557)) (node (lf 140200551833759) (lf 1117012562409111610) (lf 140200551833759) (lf 140200551833759)) (node (lf 123710025195727) (lf 828753600833699860) (lf 123710025195727) (lf 123710025195727)) (lf 3162407)) (node (node (lf 3422871587) (lf 112155286781992) (lf 3422871587) (lf 3422871587)) (node (lf 963883583311200390) (lf 720652908340805640) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 56631493189671) (lf 7305793441184017317910) (lf 56631493189671) (lf 56631493189671)) (lf 3342687)))) (node (node (node (node (lf 1106053) (lf 3342703) (lf 1106053) (lf 1106053)) (node (lf 125905692565637) (lf 1035953265466703912) (lf 125905692565637) (lf 125905692565637)) (node (lf 99739700883462732043010058) (lf 909808493555515400) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175128805) (lf 7969732114849716273178) (lf 16175128805) (lf 16175128805))) (node (node (lf 112711552835717) (lf 9328607284) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228243499) (lf 1035927976698888244) (lf 4228243499) (lf 4228243499)) (node (lf 1728659) (lf 118759604551688) (lf 1728659) (lf 1728659)) (node (lf 16175194289) (lf 909828290939273254) (lf 16175194289) (lf 16175194289))) (node (node (lf 85771907383428) (lf 864776894657396764) (lf 85771907383428) (lf 85771907383428)) (node (lf 100617327796375) (lf 8486367065097252634678) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711885015) (lf 747674509326467084) (lf 16711885015) (lf 16711885015)) (lf 3293443)) (node (node (lf 4228128799) (lf 8412679153700431380508) (lf 4228128799) (lf 4228128799)) (node (lf 1597507) (lf 1117010363385823304) (lf 1597507) (lf 1597507)) (node (lf 53332690018337) (lf 909808493958610964) (lf 53332690018337) (lf 53332690018337)) (lf 3391797))) (node (node (node (lf 872488965) (lf 3416479) (lf 872488965) (lf 872488965)) (node (lf 127005875298467) (lf 819749694074175532) (lf 127005875298467) (lf 127005875298467)) (node (lf 1495239061920104516) (lf 999881586956746760) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 130857723248842) (lf 101165807829024) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 1695889) (lf 1026920779659116598) (lf 1695889) (lf 1695889)) (node (lf 26941189365801) (lf 963875879145439284) (lf 26941189365801) (lf 26941189365801)) (node (lf 120960776290500) (lf 972886377069330440) (lf 120960776290500) (lf 120960776290500)) (node (lf 8121147479) (lf 7305793452179133595690) (lf 8121147479) (lf 8121147479))) (node (node (lf 1543675913) (lf 8855211860285916020764) (lf 1543675913) (lf 1543675913)) (node (lf 136352328261814) (lf 918839882200645690) (lf 136352328261814) (lf 136352328261814)) (node (lf 999920078253801626) (lf 828744804740546580) (lf 999920078253801626) (lf 999920078253801626)) (lf 3326221)) (node (node (lf 14966579351) (lf 94561892663336) (lf 14966579351) (lf 14966579351)) (node (lf 1613893) (lf 9150593979034708475980) (lf 1613893) (lf 1613893)) (node (lf 1859683) (lf 7305649325995941199894) (lf 1859683) (lf 1859683)) (lf 3227975))) (node (node (node (lf 882795696851353733) (lf 85771235573788) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 10994520702001000833034) (lf 1116987273641410604) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 5436465227) (lf 999887084514967560) (lf 5436465227) (lf 5436465227)) (node (lf 69826572574823) (lf 747687703466000420) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 2214731785) (lf 1008911878707740736) (lf 2214731785) (lf 2214731785)) (node (lf 132504104607917) (lf 1008918473160097844) (lf 132504104607917) (lf 132504104607917)) (node (lf 122610110882003) (lf 6493920523659648335884) (lf 122610110882003) (lf 122610110882003)) (node (lf 16577781943) (lf 891820490707484740) (lf 16577781943) (lf 16577781943))) (node (node (lf 85232590831888008332066826) (lf 819740898920677404) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823350956091) (lf 981896874993221690) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825498701911) (lf 7305631310497920057364) (lf 69825498701911) (lf 69825498701911)) (lf 3522841)) (node (node (lf 123708011454621) (lf 126450682724392) (lf 123708011454621) (lf 123708011454621)) (node (lf 56629748359235) (lf 9371972930014716657754) (lf 56629748359235) (lf 56629748359235)) (node (lf 195719848542244) (lf 792716003158392854) (lf 195719848542244) (lf 195719848542244)) (lf 3293521))) (node (node (node (lf 106507) (lf 126453166161960) (lf 106507) (lf 106507)) (node (lf 130303739125901) (lf 8486466138791496826924) (lf 130303739125901) (lf 130303739125901)) (node (lf 53331750412361) (lf 972868784883023880) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114718439) (lf 882795692287361060) (lf 17114718439) (lf 17114718439))) (node (node (lf 5570224147) (lf 1035945571099918422) (lf 5570224147) (lf 5570224147)) (node (lf 1499191) (lf 1080987063388209204) (lf 1499191) (lf 1499191)) (node (lf 8191327264458147414166) (lf 675616915288408076) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1720444884563640382) (lf 972881979022901310) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 88521223397525) (lf 1116978477548388380) (lf 88521223397525) (lf 88521223397525)) (node (lf 1144019871287591070) (lf 1144046255204073530) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 140202833862815) (lf 828755799856988180) (lf 140202833862815) (lf 140202833862815)) (lf 3309863)) (node (node (lf 12013838499) (lf 131948912001064) (lf 12013838499) (lf 12013838499)) (node (lf 8486466157489704943750) (lf 101164465094664) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911075) (lf 7453376400973216923670) (lf 16040911075) (lf 16040911075)) (lf 3490145))))) (node (node (node (node (node (lf 155653) (lf 3506533) (lf 155653) (lf 155653)) (node (lf 12013887651) (lf 1008911876090232872) (lf 12013887651) (lf 12013887651)) (node (lf 44535120453641) (lf 972854491231649800) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911015) (lf 7969903249436533407766) (lf 16040911015) (lf 16040911015))) (node (node (lf 1269899) (lf 819749699241558060) (lf 1269899) (lf 1269899)) (node (lf 792728653582860428) (lf 8855446056262632734764) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 62128917192777) (lf 972870983906312200) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203773452495) (lf 972867685371740196) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14161191059) (lf 1026943869403299936) (lf 14161191059) (lf 14161191059)) (node (lf 11437512784544503578646) (lf 1144040757645852724) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1777753) (lf 693631313797922828) (lf 1777753) (lf 1777753)) (node (lf 140203773386943) (lf 999906875724660804) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 121506840682645) (lf 981870486714122268) (lf 121506840682645) (lf 121506840682645)) (node (lf 4362592289) (lf 9371954901322555981888) (lf 4362592289) (lf 4362592289)) (node (lf 140202699612319) (lf 891813891221798932) (lf 140202699612319) (lf 140202699612319)) (lf 3522857))) (node (node (node (lf 1204359) (lf 3359091) (lf 1204359) (lf 1204359)) (node (lf 1026915284114751620) (lf 864785690750517292) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13758980291) (lf 720658405899026440) (lf 13758980291) (lf 13758980291)) (node (lf 136355549855972) (lf 7305793443383040573466) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 7527046286980976582794) (lf 119856096297012) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11879702699) (lf 112155286782004) (lf 11879702699) (lf 11879702699)) (node (lf 14698569875) (lf 104458973855752) (lf 14698569875) (lf 14698569875)) (node (lf 1666396739890462770) (lf 7231979452087373643814) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 5838921751) (lf 1144000075715117084) (lf 5838921751) (lf 5838921751)) (node (lf 7010591510958326464662) (lf 7896125297933001785398) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232909840411) (lf 882806691430170636) (lf 52232909840411) (lf 52232909840411)) (lf 3514795)) (node (node (lf 4228112407) (lf 9371927859933582409756) (lf 4228112407) (lf 4228112407)) (node (lf 6644359235) (lf 1035951066443415624) (lf 6644359235) (lf 6644359235)) (node (lf 12986944728738332016672) (lf 7969687076654419230742) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3211583))) (node (node (node (lf 2483134469) (lf 3473791) (lf 2483134469) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 8264961094718503436332) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 112713566560397) (lf 84667764260872) (lf 112713566560397) (lf 112713566560397)) (node (lf 1974509) (lf 7969876233336327274528) (lf 1974509) (lf 1974509))) (node (node (lf 1433735) (lf 9328721978) (lf 1433735) (lf 1433735)) (node (lf 62126769446953) (lf 1116998268757737524) (lf 62126769446953) (lf 62126769446953)) (node (lf 1761367) (lf 118753162035208) (lf 1761367) (lf 1761367)) (node (lf 7986798679) (lf 7305766433879904206896) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214764553) (lf 85766739230748) (lf 2214764553) (lf 2214764553)) (node (lf 483381) (lf 1035933474257109050) (lf 483381) (lf 483381)) (node (lf 14832853197) (lf 7969669061156398088212) (lf 14832853197) (lf 14832853197)) (lf 3293455)) (node (node (lf 4362346525) (lf 1026915279751708712) (lf 4362346525) (lf 4362346525)) (node (lf 11953940559313576148996) (lf 8412697199984778100822) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1876195) (lf 828753600967917590) (lf 1876195) (lf 1876195)) (lf 3457353))) (node (node (node (lf 581639) (lf 3489988615) (lf 581639) (lf 581639)) (node (lf 26941055131685) (lf 8412580083304722071596) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989323) (lf 882795691481792520) (lf 6375989323) (lf 6375989323)) (node (lf 13503521126143398363182) (lf 828759099465662500) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 5436219409) (lf 112159514787912) (lf 5436219409) (lf 5436219409)) (node (lf 1080961229026328720) (lf 1026938369496236084) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 122610110881943) (lf 7453151215494289850380) (lf 122610110881943) (lf 122610110881943)) (node (lf 206716307161176) (lf 1071964475802632260) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 711654513434574986) (lf 8855256896282189807644) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 96114251527134608588390430) (lf 1144026463994478650) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 69825364451415) (lf 6493992585651732906004) (lf 69825364451415) (lf 69825364451415)) (lf 3293467)) (node (node (lf 8265006124671624773776) (lf 963870381587218472) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 98531217785703672605851654) (lf 9371981940512506298464) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676933) (lf 891813891356016662) (lf 15906676933) (lf 15906676933)) (lf 3391835)))) (node (node (node (node (lf 155659) (lf 3424615) (lf 155659) (lf 155659)) (node (lf 29140078370853) (lf 1008918473160097832) (lf 29140078370853) (lf 29140078370853)) (node (lf 48933166948361) (lf 738671705165299720) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407143526599) (lf 6051252716781923729434) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 42334217805837) (lf 918828891043889196) (lf 42334217805837) (lf 42334217805837)) (node (lf 1062946280693858444) (lf 864791188308672564) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 101553901350691461298487312) (lf 96762392346632) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 62129856716849) (lf 828759099599880230) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12013756563) (lf 1144037459715145824) (lf 12013756563) (lf 12013756563)) (node (lf 105015777091751) (lf 918834384642457654) (lf 105015777091751) (lf 105015777091751)) (node (lf 5973401673) (lf 828750301761896460) (lf 5973401673) (lf 5973401673)) (node (lf 140203706269886) (lf 999907975236288582) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 990879889489084564) (lf 1144000075715379228) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 106115691323553) (lf 981896874993221704) (lf 106115691323553) (lf 106115691323553)) (node (lf 8265145767599913156766) (lf 7969849205141493235732) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3309867))) (node (node (node (lf 1335435) (lf 3408249) (lf 1335435) (lf 1335435)) (node (lf 56628540153895) (lf 981879282806980652) (lf 56628540153895) (lf 56628540153895)) (node (lf 14698504387) (lf 101165136265224) (lf 14698504387) (lf 14698504387)) (node (lf 16644964580) (lf 7969732118148251156512) (lf 16644964580) (lf 16644964580))) (node (node (lf 385055) (lf 131950455947316) (lf 385055) (lf 385055)) (node (lf 11745452199) (lf 125351036928052) (lf 11745452199) (lf 11745452199)) (node (lf 14832787653) (lf 909834881834975240) (lf 14832787653) (lf 14832787653)) (node (lf 1859795) (lf 891803991053746214) (lf 1859795) (lf 1859795))) (node (node (lf 118209782210711) (lf 774704902646890524) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653869361651826838) (lf 8265105215404137693238) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610379350171) (lf 882782498147827724) (lf 122610379350171) (lf 122610379350171)) (lf 3293449)) (node (node (lf 10805829783) (lf 9150593952646429409308) (lf 10805829783) (lf 10805829783)) (node (lf 15235326147) (lf 1117024657037197384) (lf 15235326147) (lf 15235326147)) (node (lf 123710025179297) (lf 7305631311597431685142) (lf 123710025179297) (lf 123710025179297)) (lf 3547567))) (node (node (node (lf 4630814725) (lf 112159246352395) (lf 4630814725) (lf 4630814725)) (node (lf 26940786647049) (lf 94562832302124) (lf 26940786647049) (lf 26940786647049)) (node (lf 130305886822541) (lf 792721498568917000) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175177957) (lf 7969903254934091546656) (lf 16175177957) (lf 16175177957))) (node (node (lf 1695919) (lf 119852807700487) (lf 1695919) (lf 1695919)) (node (lf 91882494649641645491191824) (lf 123151745351732) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 52232641470535) (lf 1071975465952673800) (lf 52232641470535) (lf 52232641470535)) (node (lf 16712130791) (lf 891809488611885104) (lf 16712130791) (lf 16712130791))) (node (node (lf 1261056276323024916) (lf 1008892084880834588) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 532525) (lf 117653516124218) (lf 532525) (lf 532525)) (node (lf 15101304989) (lf 828747003763834900) (lf 15101304989) (lf 15101304989)) (lf 3227927)) (node (node (lf 6510092321) (lf 105557411659816) (lf 6510092321) (lf 6510092321)) (node (lf 15369543875) (lf 9150593984532266614870) (lf 15369543875) (lf 15369543875)) (node (lf 15504007363) (lf 8191102048734865047574) (lf 15504007363) (lf 15504007363)) (lf 3244363))) (node (node (node (lf 22541129293829) (lf 100064618266664) (lf 22541129293829) (lf 22541129293829)) (node (lf 3288703013) (lf 963864884029227052) (lf 3288703013) (lf 3288703013)) (node (lf 7449862223) (lf 972867685371379720) (lf 7449862223) (lf 7449862223)) (node (lf 16175194343) (lf 855785095276511268) (lf 16175194343) (lf 16175194343))) (node (node (lf 96767761850508) (lf 123154362794056) (lf 96767761850508) (lf 96767761850508)) (node (lf 1466419) (lf 1008926169741606964) (lf 1466419) (lf 1466419)) (node (lf 122609976631495) (lf 8781316788803793485836) (lf 122609976631495) (lf 122609976631495)) (node (lf 16711884985) (lf 999907981276201030) (lf 16711884985) (lf 16711884985))) (node (node (lf 981871590588432522) (lf 918820090991296540) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 140200686117039) (lf 1026940568519524410) (lf 140200686117039) (lf 140200686117039)) (node (lf 105785658228184424395685918) (lf 7969732111551181389844) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3195173)) (node (node (lf 2617548835) (lf 1144014369366392872) (lf 2617548835) (lf 2617548835)) (node (lf 127007486173379) (lf 666609712007053320) (lf 127007486173379) (lf 127007486173379)) (node (lf 1062975421309026468) (lf 1071957876451164182) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3244383)))) (node (node (node (node (lf 548883) (lf 3260783) (lf 548883) (lf 548883)) (node (lf 88253503491431971867082756) (lf 1026938369496236072) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1663051) (lf 855765297221763080) (lf 1663051) (lf 1663051)) (node (lf 131407143297191) (lf 7969714100451206758426) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 95118293082253) (lf 100064618266676) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228259887) (lf 981884780365135924) (lf 4228259887) (lf 4228259887)) (node (lf 1761491) (lf 108863999754248) (lf 1761491) (lf 1761491)) (node (lf 202317723467824) (lf 855785095410728998) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 3557007381) (lf 774704900767809564) (lf 3557007381) (lf 3557007381)) (node (lf 135802102669479) (lf 7527136373262611120182) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120967257) (lf 7969732107153134878732) (lf 8120967257) (lf 8120967257)) (lf 3195139)) (node (node (lf 1302559) (lf 9150503880653881835548) (lf 1302559) (lf 1302559)) (node (lf 106115624272032) (lf 1144026463994478664) (lf 106115624272032) (lf 106115624272032)) (node (lf 9371950412022486253726) (lf 891794095449096212) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3244337))) (node (node (node (lf 1597603) (lf 3506553) (lf 1597603) (lf 1597603)) (node (lf 88859811120685952419553286) (lf 1080958476085526572) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 44535388921869) (lf 909809593067159560) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040878251) (lf 7969786161343779700768) (lf 16040878251) (lf 16040878251))) (node (node (lf 1187975) (lf 100064618414134) (lf 1187975) (lf 1187975)) (node (lf 16040452263) (lf 139646432919604) (lf 16040452263) (lf 16040452263)) (node (lf 14832836757) (lf 1071964470836232200) (lf 14832836757) (lf 14832836757)) (node (lf 2023543) (lf 828759099868315690) (lf 2023543) (lf 2023543))) (node (node (lf 963870386419851398) (lf 8264916049926136627228) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 136352328261814) (lf 9371954895824997842998) (lf 136352328261814) (lf 136352328261814)) (node (lf 120410684874907) (lf 5903633724897170210836) (lf 120410684874907) (lf 120410684874907)) (lf 3244301)) (node (node (lf 12819095707) (lf 8855473069064303984668) (lf 12819095707) (lf 12819095707)) (node (lf 14161633475) (lf 8412724216084984234060) (lf 14161633475) (lf 14161633475)) (node (lf 123709958095008) (lf 6272631657866327261206) (lf 123709958095008) (lf 123709958095008)) (lf 3342661))) (node (node (node (lf 11074183301) (lf 85765396856843) (lf 11074183301) (lf 11074183301)) (node (lf 1400875) (lf 1026915279751823404) (lf 1400875) (lf 1400875)) (node (lf 8707854107422429315212) (lf 909815090625380360) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906676909) (lf 828753601907441700) (lf 15906676909) (lf 15906676909))) (node (node (lf 2214731789) (lf 136348502523962) (lf 2214731789) (lf 2214731789)) (node (lf 132503030849709) (lf 136347495497780) (lf 132503030849709) (lf 132503030849709)) (node (lf 65426780905495) (lf 6051198665889813790732) (lf 65426780905495) (lf 65426780905495)) (node (lf 17114783959) (lf 8191327243009885143088) (lf 17114783959) (lf 17114783959))) (node (node (lf 1269787) (lf 1116978477548339228) (lf 1269787) (lf 1269787)) (node (lf 368669) (lf 136347495497786) (lf 368669) (lf 368669)) (node (lf 1826911) (lf 6125039689778361270292) (lf 1826911) (lf 1826911)) (lf 3408153)) (node (node (lf 123708011454623) (lf 119852807651368) (lf 123708011454623) (lf 123708011454623)) (node (lf 1026932878448541828) (lf 9371981935014948159574) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1876069) (lf 7969759134248457289750) (lf 1876069) (lf 1876069)) (lf 3211601))) (node (node (node (lf 4899086345) (lf 112159246352424) (lf 4899086345) (lf 4899086345)) (node (lf 130304007577771) (lf 8043744281021662281772) (lf 130304007577771) (lf 130304007577771)) (node (lf 14966972615) (lf 882796790993436680) (lf 14966972615) (lf 14966972615)) (node (lf 140203907735783) (lf 999900283352629284) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 5570207763) (lf 1008918475777507404) (lf 5570207763) (lf 5570207763)) (node (lf 12282388627) (lf 1117012562409111604) (lf 12282388627) (lf 12282388627)) (node (lf 135804653068439) (lf 7231799293808627335180) (lf 135804653068439) (lf 135804653068439)) (node (lf 2089087) (lf 999917876880851032) (lf 2089087) (lf 2089087))) (node (node (lf 15944730714125) (lf 1026906483658801180) (lf 15944730714125) (lf 15944730714125)) (node (lf 864796144030826654) (lf 1144034160575987770) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 140202833862875) (lf 747678907372978196) (lf 140202833862875) (lf 140202833862875)) (lf 3211559)) (node (node (lf 6644097059) (lf 117653516009512) (lf 6644097059) (lf 6644097059)) (node (lf 1035941177349128326) (lf 738667307118723080) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61029808136231) (lf 7453367393773962166294) (lf 61029808136231) (lf 61029808136231)) (lf 3375457)))) (node (node (node (node (lf 1138821) (lf 3375473) (lf 1138821) (lf 1138821)) (node (lf 94569074278532) (lf 1080989262411497512) (lf 94569074278532) (lf 94569074278532)) (node (lf 12175202411205714526218) (lf 81369229328392) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16711999717) (lf 828753601236353050) (lf 16711999717) (lf 16711999717))) (node (node (lf 112711552966797) (lf 9060286516) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449468971) (lf 1080963973643681844) (lf 7449468971) (lf 7449468971)) (node (lf 14698602707) (lf 122058139484168) (lf 14698602707) (lf 14698602707)) (node (lf 16175177905) (lf 101166210482214) (lf 16175177905) (lf 16175177905))) (node (node (lf 1237015) (lf 85766739132444) (lf 1237015) (lf 1237015)) (node (lf 105015642742935) (lf 8855301946572114755638) (lf 105015642742935) (lf 105015642742935)) (node (lf 136904298930391) (lf 828755799320117260) (lf 136904298930391) (lf 136904298930391)) (lf 3318163)) (node (node (lf 6375612447) (lf 8486466129995403804700) (lf 6375612447) (lf 6375612447)) (node (lf 4765294659) (lf 1144031961552699464) (lf 4765294659) (lf 4765294659)) (node (lf 53332689952801) (lf 972858889278717972) (lf 53332689952801) (lf 53332689952801)) (lf 3473717))) (node (node (node (lf 1409359877) (lf 3359103) (lf 1409359877) (lf 1409359877)) (node (lf 819750800901554310) (lf 7084369473998944649260) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1495239061920104460) (lf 720660604922314760) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 130857723248810) (lf 999900283084193824) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 1302667) (lf 1035927978913873974) (lf 1302667) (lf 1302667)) (node (lf 62125695688745) (lf 981890277923356724) (lf 62125695688745) (lf 62125695688745)) (node (lf 120960776290452) (lf 999907975236206600) (lf 120960776290452) (lf 120960776290452)) (node (lf 8121147447) (lf 855785096081817648) (lf 8121147447) (lf 8121147447))) (node (node (lf 5972877333) (lf 9371720694350722990108) (lf 5972877333) (lf 5972877333)) (node (lf 16644571321) (lf 963875879145439290) (lf 16644571321) (lf 16644571321)) (node (lf 990912328639266970) (lf 7010438369321756573716) (lf 990912328639266970) (lf 990912328639266970)) (lf 3162383)) (node (node (lf 14966841503) (lf 864785690750451752) (lf 14966841503) (lf 14966841503)) (node (lf 55530505183301) (lf 9371954907919625748556) (lf 55530505183301) (lf 55530505183301)) (node (lf 6913040483) (lf 738672807629848598) (lf 6913040483) (lf 6913040483)) (lf 3260743))) (node (node (node (lf 1105927) (lf 918820094950866972) (lf 1105927) (lf 1105927)) (node (lf 10994520702000933650442) (lf 1144008871808286764) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5436465223) (lf 765702099425329160) (lf 5436465223) (lf 5436465223)) (node (lf 62129856897071) (lf 7969741127546529169444) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 3288473609) (lf 1035933476472012864) (lf 3288473609) (lf 3288473609)) (node (lf 132503030833297) (lf 1035940071326974004) (lf 132503030833297) (lf 132503030833297)) (node (lf 119311441748167) (lf 828743704692031500) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577650871) (lf 909834889216999492) (lf 16577650871) (lf 16577650871))) (node (node (lf 85232590957989897477251082) (lf 7896026204447548293148) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 69823350956087) (lf 1008918473160097850) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332690001951) (lf 720657309608706068) (lf 53332690001951) (lf 53332690001951)) (lf 3162395)) (node (node (lf 123708011454609) (lf 131948911951912) (lf 123708011454609) (lf 123708011454609)) (node (lf 56630151028807) (lf 9371981937213971415130) (lf 56630151028807) (lf 56630151028807)) (node (lf 1603336999258325028) (lf 7969786155846221561878) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3342673))) (node (node (node (lf 221195) (lf 131950455947304) (lf 221195) (lf 221195)) (node (lf 97318390243469) (lf 9371909854331165917228) (lf 97318390243469) (lf 97318390243469)) (node (lf 62127843434569) (lf 999890383049900040) (lf 62127843434569) (lf 62127843434569)) (node (lf 16040911055) (lf 8191237164420267802660) (lf 16040911055) (lf 16040911055))) (node (node (lf 3422773267) (lf 1080981567373705302) (lf 3422773267) (lf 3422773267)) (node (lf 30239992635415) (lf 1144037459110920244) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798002144061571222) (lf 7969669056758351577100) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1720444884563509310) (lf 891820483728162884) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 88521223397517) (lf 1144000075715264540) (lf 88521223397517) (lf 88521223397517)) (node (lf 9371810785588483047582) (lf 9371864829330008408128) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 122610245099727) (lf 7969759133148945661972) (lf 122610245099727) (lf 122610245099727)) (lf 3326247)) (node (node (lf 15235063971) (lf 136347495383080) (lf 15235063971) (lf 15235063971)) (node (lf 44535120453701) (lf 882782497342062600) (lf 44535120453701) (lf 44535120453701)) (node (lf 15504007367) (lf 891795194960723990) (lf 15504007367) (lf 15504007367)) (lf 3514795))))) (node (node (node (node (node (lf 286725) (lf 3539301) (lf 286725) (lf 286725)) (node (lf 15235113123) (lf 1026926274868150312) (lf 15235113123) (lf 15235113123)) (node (lf 48933166964745) (lf 675621309442588680) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577781959) (lf 972859988790345750) (lf 16577781959) (lf 16577781959))) (node (node (lf 1400971) (lf 94561892663307) (lf 1400971) (lf 1400971)) (node (lf 1062946280693907620) (lf 8855464070661142249516) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 53331750363153) (lf 101166881308680) (lf 53331750363153) (lf 53331750363153)) (node (lf 140203773452463) (lf 999889283538616356) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10403111059) (lf 1035951068658057312) (lf 10403111059) (lf 10403111059)) (node (lf 105015777091763) (lf 1117024657037197364) (lf 105015777091763) (lf 105015777091763)) (node (lf 53332287348809) (lf 7969687071156861091852) (lf 53332287348809) (lf 53332287348809)) (node (lf 140204243271902) (lf 8191327254005001420868) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 121506840682637) (lf 1008892084880998428) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738356162593) (lf 8486529200181396406336) (lf 35738356162593) (lf 35738356162593)) (node (lf 140202699579599) (lf 101165002522644) (lf 140202699579599) (lf 140202699579599)) (lf 3162411))) (node (node (node (lf 1335431) (lf 3391859) (lf 1335431) (lf 1335431)) (node (lf 125355869642884) (lf 94562832252972) (lf 125355869642884) (lf 125355869642884)) (node (lf 14698520779) (lf 738672804676943880) (lf 14698520779) (lf 14698520779)) (node (lf 16108011748) (lf 6125057710773940551712) (lf 16108011748) (lf 16108011748))) (node (node (lf 7527046286980775231620) (lf 123154362794036) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879702695) (lf 117653516009524) (lf 11879702695) (lf 11879702695)) (node (lf 14832836819) (lf 972881979022753800) (lf 14832836819) (lf 14832836819)) (node (lf 2023651) (lf 7305793449980110340134) (lf 2023651) (lf 2023651))) (node (node (lf 84023517546408279781031942) (lf 774704901304713244) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653869361651925158) (lf 8265060179407863906358) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1558297154224275530) (lf 909828289194442764) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3178761)) (node (node (lf 6375596055) (lf 8412724189696705167388) (lf 6375596055) (lf 6375596055)) (node (lf 13356277955) (lf 1117015860944044104) (lf 13356277955) (lf 13356277955)) (node (lf 1585320401054597152) (lf 6051252714582900473878) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3277119))) (node (node (node (lf 4630618117) (lf 3506559) (lf 4630618117) (lf 4630618117)) (node (lf 26940786663461) (lf 8412535047308448284716) (lf 26940786663461) (lf 26940786663461)) (node (lf 121509793849485) (lf 972862187813158920) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941733) (lf 8191237162221244547104) (lf 1941733) (lf 1941733))) (node (node (lf 1695879) (lf 112159246352442) (lf 1695879) (lf 1695879)) (node (lf 62125695639569) (lf 1144019866924613684) (lf 62125695639569) (lf 62125695639569)) (node (lf 52232775721031) (lf 122052099571720) (lf 52232775721031) (lf 52232775721031)) (node (lf 7986798647) (lf 7305793455477668479024) (lf 7986798647) (lf 7986798647))) (node (node (lf 5972959253) (lf 918820090991247388) (lf 5972959253) (lf 5972959253)) (node (lf 483373) (lf 1116998268757737530) (lf 483373) (lf 483373)) (node (lf 14832853149) (lf 8191029990041315360788) (lf 14832853149) (lf 14832853149)) (lf 3326223)) (node (node (lf 6509830173) (lf 1144008871808172072) (lf 6509830173) (lf 6509830173)) (node (lf 11953940561512599404548) (lf 8486484176279750525014) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15369789635) (lf 7305658333195195957270) (lf 15369789635) (lf 15369789635)) (lf 3490121))) (node (node (node (lf 1237127) (lf 9060122664) (lf 1237127) (lf 1237127)) (node (lf 26941055131661) (lf 8486367059599694495788) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731147) (lf 891802890870751240) (lf 7449731147) (lf 7449731147)) (node (lf 13503584177088541343790) (lf 7010555471708161441828) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 10805715085) (lf 117653516124167) (lf 10805715085) (lf 10805715085)) (node (lf 8855301943827497320592) (lf 1035945568885194804) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 135804250415303) (lf 666609716033650700) (lf 135804250415303) (lf 135804250415303)) (node (lf 25233924184) (lf 909835988728627270) (lf 25233924184) (lf 25233924184))) (node (node (lf 8043492070650799079562) (lf 9371765730346996776988) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 96114251522628260181950494) (lf 981902372551442490) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 69825364418639) (lf 828752501322055700) (lf 69825364418639) (lf 69825364418639)) (lf 3326235)) (node (node (lf 1008911880453079184) (lf 981884780365135912) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 98531217821735768226848774) (lf 9150666047623862812768) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15906676901) (lf 101165136740374) (lf 15906676901) (lf 15906676901)) (lf 3440987)))) (node (node (node (node (lf 286731) (lf 3162479) (lf 286731) (lf 286731)) (node (lf 55528357437477) (lf 1080976068271767592) (lf 55528357437477) (lf 55528357437477)) (node (lf 48933703852041) (lf 747678904554258440) (lf 48933703852041) (lf 48933703852041)) (node (lf 127008828350631) (lf 6125039693076896153626) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 80999653353768227677749252) (lf 963864887317676076) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1433647) (lf 100060390408244) (lf 1433647) (lf 1433647)) (node (lf 101553901350691461298454544) (lf 972874282441244680) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 202317723713616) (lf 7231916401692590342182) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 14161240211) (lf 1117018060974129252) (lf 14161240211) (lf 14161240211)) (node (lf 105015777091735) (lf 1008906378532044854) (lf 105015777091735) (lf 105015777091735)) (node (lf 8120901719) (lf 720652911562194956) (lf 8120901719) (lf 8120901719)) (node (lf 1148553160883421374) (lf 8191327255104513048646) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 990879889489084556) (lf 8265060165114212745244) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 106115288670369) (lf 1008918473160097864) (lf 106115288670369) (lf 106115288670369)) (node (lf 9371954918371161194654) (lf 7305793440084505690132) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3326251))) (node (node (node (lf 1597579) (lf 3424633) (lf 1597579) (lf 1597579)) (node (lf 88858040197222780681601030) (lf 1008900880973856812) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8043708269824413548682) (lf 855766396733407240) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040960203) (lf 6494001599448057430048) (lf 16040960203) (lf 16040960203))) (node (node (lf 647199) (lf 136348502523956) (lf 647199) (lf 647199)) (node (lf 12819226795) (lf 126450682773556) (lf 12819226795) (lf 12819226795)) (node (lf 14832787605) (lf 107757508788232) (lf 14832787605) (lf 14832787605)) (node (lf 1859763) (lf 7969885243834116915238) (lf 1859763) (lf 1859763))) (node (node (lf 819742003734659206) (lf 7527046286976412385308) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076653868811560468630) (lf 8486466144289054965814) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245066955) (lf 891789697402585100) (lf 122610245066955) (lf 122610245066955)) (lf 3326217)) (node (node (lf 12819112095) (lf 9371954881531346681884) (lf 12819112095) (lf 12819112095)) (node (lf 13624729795) (lf 8855401037858544992332) (lf 13624729795) (lf 13624729795)) (node (lf 123709890961569) (lf 720658409120333846) (lf 123709890961569) (lf 123709890961569)) (lf 3178821))) (node (node (node (lf 10000375941) (lf 117656804573195) (lf 10000375941) (lf 10000375941)) (node (lf 1333088032240467976) (lf 963864884029112364) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1062970472097464516) (lf 101165807435784) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16175177933) (lf 972865486348484640) (lf 16175177933) (lf 16175177933))) (node (node (lf 7600842271574581133446) (lf 119855827861562) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 91882494649641645491159056) (lf 125351037042740) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 52232641470487) (lf 5534689831825006821388) (lf 52232641470487) (lf 52232641470487)) (node (lf 16712130775) (lf 7969885249331675054128) (lf 16712130775) (lf 16712130775))) (node (node (lf 1261056275651919880) (lf 1026906483658752028) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 532509) (lf 125351037042746) (lf 532509) (lf 532509)) (node (lf 1810637) (lf 693635711844433940) (lf 1810637) (lf 1810637)) (lf 3277079)) (node (node (lf 87046201075363972919820304) (lf 4832264232) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15369609413) (lf 9371954913417183887446) (lf 15369609413) (lf 15369609413)) (node (lf 15504007331) (lf 6494019608349008805910) (lf 15504007331) (lf 15504007331)) (lf 3342667))) (node (node (node (lf 2751537157) (lf 100059182333963) (lf 2751537157) (lf 2751537157)) (node (lf 26941055082509) (lf 1008900880974020652) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893198023) (lf 999889283538255880) (lf 13893198023) (lf 13893198023)) (node (lf 17114734831) (lf 891813892295540772) (lf 17114734831) (lf 17114734831))) (node (node (lf 1204243) (lf 125353386082376) (lf 1204243) (lf 1204243)) (node (lf 3691421747) (lf 1026940568519524404) (lf 3691421747) (lf 3691421747)) (node (lf 122609976631447) (lf 6051207673089068548108) (lf 122609976631447) (lf 122609976631447)) (node (lf 136905708208312) (lf 111063023091786) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1286173) (lf 963856087936090140) (lf 1286173) (lf 1286173)) (node (lf 140200686117023) (lf 1035947767908483130) (lf 140200686117023) (lf 140200686117023)) (node (lf 105785658223678075989245982) (lf 8191093040436098662420) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3227941)) (node (node (lf 2885984291) (lf 105557411708968) (lf 2885984291) (lf 2885984291)) (node (lf 127008023044291) (lf 675616911396012040) (lf 127008023044291) (lf 127008023044291)) (node (lf 1892455) (lf 7305766419586253045782) (lf 1892455) (lf 1892455)) (lf 3277151)))) (node (node (node (node (lf 548899) (lf 3285391) (lf 548899) (lf 548899)) (node (lf 88255274378863047984037892) (lf 1026943867054456872) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 50033081294923) (lf 882786895388639240) (lf 50033081294923) (lf 50033081294923)) (node (lf 135805189808295) (lf 6272631660065350516762) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 112710479126669) (lf 100064886702132) (lf 112710479126669) (lf 112710479126669)) (node (lf 7449485359) (lf 1008906378532012084) (lf 7449485359) (lf 7449485359)) (node (lf 1794259) (lf 111063023042568) (lf 1794259) (lf 1794259)) (node (lf 16175194349) (lf 882806693175001126) (lf 16175194349) (lf 16175194349))) (node (node (lf 10537312403) (lf 85765396955164) (lf 10537312403) (lf 10537312403)) (node (lf 105015642841255) (lf 7896071254737473241142) (lf 105015642841255) (lf 105015642841255)) (node (lf 8120901705) (lf 8191093036038052151308) (lf 8120901705) (lf 8120901705)) (lf 3227907)) (node (node (lf 2214846491) (lf 8043744272225569259548) (lf 2214846491) (lf 2214846491)) (node (lf 106115624206496) (lf 981902372551442504) (lf 106115624206496) (lf 106115624206496)) (node (lf 1843297) (lf 7969885233938512265236) (lf 1843297) (lf 1843297)) (lf 3260721))) (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811120685952352403462) (lf 1116987273641361452) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 42336231399437) (lf 82468740972552) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040681643) (lf 882806692772347936) (lf 16040681643) (lf 16040681643))) (node (node (lf 1302673) (lf 963870384875814966) (lf 1302673) (lf 1302673)) (node (lf 16040583343) (lf 105557948629044) (lf 16040583343) (lf 16040583343)) (node (lf 14564237461) (lf 909835981346619400) (lf 14564237461) (lf 14564237461)) (node (lf 8523817079) (lf 7969786166841337839658) (lf 8523817079) (lf 8523817079))) (node (node (lf 7896026205551422750854) (lf 8412490002516081475612) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 136352328261814) (lf 9371981917422762115126) (lf 136352328261814) (lf 136352328261814)) (node (lf 999920078253867210) (lf 6051207677487115059220) (lf 999920078253867210) (lf 999920078253867210)) (lf 3260685)) (node (node (lf 14966579355) (lf 94561490010152) (lf 14966579355) (lf 14966579355)) (node (lf 15235375299) (lf 8486511192379956658252) (lf 15235375299) (lf 15235375299)) (node (lf 123709958062240) (lf 6493992586751244533782) (lf 123709958062240) (lf 123709958062240)) (lf 3162439))) (node (node (node (lf 13221666949) (lf 85771235524636) (lf 13221666949) (lf 13221666949)) (node (lf 90067113590792198824411146) (lf 1035922479140782124) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1062970472097415308) (lf 87966299193352) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 15906480301) (lf 7010510435711887654948) (lf 15906480301) (lf 15906480301))) (node (node (lf 3288473613) (lf 105562176553024) (lf 3288473613) (lf 3288473613)) (node (lf 132504104607919) (lf 139646433034292) (lf 132504104607919) (lf 132504104607919)) (node (lf 103367511432038939215151174) (lf 6124985642184786214924) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17114783927) (lf 104465953325118) (lf 17114783927) (lf 17114783927))) (node (node (lf 50031738740763) (lf 1144000075715215388) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564735) (lf 139646433034298) (lf 1564735) (lf 1564735)) (node (lf 53332690034775) (lf 828750302298767380) (lf 53332690034775) (lf 53332690034775)) (lf 3424537)) (node (node (lf 106113677893777) (lf 123151745187880) (lf 106113677893777) (lf 106113677893777)) (node (lf 1630279) (lf 8412724223781565628506) (lf 1630279) (lf 1630279)) (node (lf 55531981545509) (lf 828759098526138390) (lf 55531981545509) (lf 55531981545509)) (lf 3244369))) (node (node (node (lf 4899282953) (lf 117656804573224) (lf 4899282953) (lf 4899282953)) (node (lf 95119232770189) (lf 8265105209906579554348) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714439) (lf 891803990382395400) (lf 16040714439) (lf 16040714439)) (node (lf 140203907735759) (lf 7969849213937586257956) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1812127763) (lf 1080976069815566412) (lf 1812127763) (lf 1812127763)) (node (lf 100067571941522) (lf 1144034160575987764) (lf 100067571941522) (lf 100067571941522)) (node (lf 135804116066455) (lf 7305586270103599759372) (lf 135804116066455) (lf 135804116066455)) (node (lf 69826438225983) (lf 7305793463174249873470) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 18143888187405) (lf 1035913683047759900) (lf 18143888187405) (lf 18143888187405)) (node (lf 1144019871287656622) (lf 1144037459110920250) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 140202833862871) (lf 8191102047635353419796) (lf 140202833862871) (lf 140202833862871)) (lf 3227943)) (node (node (lf 11208532131) (lf 119852807700520) (lf 11208532131) (lf 11208532131)) (node (lf 1035945575395639430) (lf 765688905285599240) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 65427854647335) (lf 882787995705966614) (lf 65427854647335) (lf 65427854647335)) (lf 3408225)))) (node (node (node (node (lf 1204357) (lf 3457393) (lf 1204357) (lf 1204357)) (node (lf 125355869642914) (lf 1144039658134208552) (lf 125355869642914) (lf 125355869642914)) (node (lf 12175256455500821782538) (lf 972858889278226440) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 16712081639) (lf 882806692369694746) (lf 16712081639) (lf 16712081639))) (node (node (lf 6346382602072256233604) (lf 112159246352436) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228243495) (lf 1144014369366392884) (lf 4228243495) (lf 4228243495)) (node (lf 14430134467) (lf 130854232637448) (lf 14430134467) (lf 14430134467)) (node (lf 132507124990128) (lf 972878685722574886) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 3691175955) (lf 1008892084880736284) (lf 3691175955) (lf 3691175955)) (node (lf 135802505322663) (lf 918834384642572342) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711950553) (lf 7969759128750899150860) (lf 16711950553) (lf 16711950553)) (lf 3350935)) (node (node (lf 2080595991) (lf 8265123215508996046876) (lf 2080595991) (lf 2080595991)) (node (lf 5033730115) (lf 1008926169741606984) (lf 5033730115) (lf 5033730115)) (node (lf 53332287299617) (lf 999880487445594132) (lf 53332287299617) (lf 53332287299617)) (lf 3522869))) (node (node (node (lf 2483101701) (lf 3383707) (lf 2483101701) (lf 2483101701)) (node (lf 1035923583015338118) (lf 819749695013699628) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1495239061920055308) (lf 101165404733448) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 130857723052202) (lf 1071957877122252832) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 1433739) (lf 1080963975187660854) (lf 1433739) (lf 1433739)) (node (lf 35737416605737) (lf 1026926274868150324) (lf 35737416605737) (lf 35737416605737)) (node (lf 118761350267028) (lf 1071965570347876360) (lf 118761350267028) (lf 118761350267028)) (node (lf 8523800679) (lf 882806693846089776) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214780937) (lf 819740897712701468) (lf 2214780937) (lf 2214780937)) (node (lf 3959775259) (lf 981890277923356730) (lf 3959775259) (lf 3959775259)) (node (lf 999919527894007962) (lf 7231799298206673846292) (lf 999919527894007962) (lf 999919527894007962)) (lf 3211535)) (node (node (lf 8191210140627843104918) (lf 94562832187432) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 42336097181701) (lf 8855464088253328293964) (lf 42336097181701) (lf 42336097181701)) (node (lf 6913024067) (lf 7969732112650693017622) (lf 6913024067) (lf 6913024067)) (lf 3293511))) (node (node (node (lf 73735) (lf 963856091224653852) (lf 73735) (lf 73735)) (node (lf 11611234467) (lf 7527136367765052981292) (lf 11611234467) (lf 11611234467)) (node (lf 6376005711) (lf 792723697592205320) (lf 6376005711) (lf 6376005711)) (node (lf 69826572574799) (lf 828755800930730020) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 5435957257) (lf 1080969472745799744) (lf 5435957257) (lf 5435957257)) (node (lf 132504104607889) (lf 1080976068271767604) (lf 132504104607889) (lf 132504104607889)) (node (lf 119311441748119) (lf 7010429357724455305228) (lf 119311441748119) (lf 119311441748119)) (node (lf 2039929) (lf 107764488208452) (lf 2039929) (lf 2039929))) (node (node (lf 85232590957989897410068490) (lf 8264961085922410414108) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823216705591) (lf 1035940071326974010) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825498701903) (lf 7969714097152671875092) (lf 69825498701903) (lf 69825498701903)) (lf 3195163)) (node (node (lf 864779649745649808) (lf 136347495333928) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 56630687899719) (lf 8486529217773582450784) (lf 56630687899719) (lf 56630687899719)) (node (lf 195719848296484) (lf 8191147084731138834454) (lf 195719848296484) (lf 195719848296484)) (lf 3359063))) (node (node (node (lf 352267) (lf 136348502523944) (lf 352267) (lf 352267)) (node (lf 130304007577765) (lf 8855419034664868462636) (lf 130304007577765) (lf 130304007577765)) (node (lf 53331750395977) (lf 792726996127137800) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040911023) (lf 891802891542118436) (lf 16040911023) (lf 16040911023))) (node (node (lf 10134659219) (lf 1117010364392734806) (lf 10134659219) (lf 10134659219)) (node (lf 34638307581975) (lf 1080989262411497524) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076770979996205891734) (lf 6051225687487578062860) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204310388959) (lf 7969885260326791331908) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 121506840682651) (lf 8412580074508629049372) (lf 121506840682651) (lf 121506840682651)) (node (lf 1144019320927797406) (lf 9371927879724791709760) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 140202699612375) (lf 828759098391920660) (lf 140202699612375) (lf 140202699612375)) (lf 3375401)) (node (node (lf 11476983971) (lf 139646432919592) (lf 11476983971) (lf 11476983971)) (node (lf 48933166964805) (lf 891789696731021320) (lf 48933166964805) (lf 48933166964805)) (node (lf 15504007335) (lf 7969885235038023893014) (lf 15504007335) (lf 15504007335)) (lf 3375461))))) (node (node (node (node (node (lf 548869) (lf 3359079) (lf 548869) (lf 548869)) (node (lf 8338730055520019054755) (lf 1144019866924613672) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933703852101) (lf 693635708220506120) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577781927) (lf 999881586957221910) (lf 16577781927) (lf 16577781927))) (node (node (lf 1663115) (lf 94567328596012) (lf 1663115) (lf 1663115)) (node (lf 1062946280693907596) (lf 9371972904725949218860) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 101553310987325458780586000) (lf 882802288551657480) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 9372026984762097385646) (lf 8191327236412815376420) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 12013723795) (lf 1080987064931844192) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957927) (lf 1144046255204073524) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769431) (lf 6051252709085342334988) (lf 66526963769431) (lf 66526963769431)) (node (lf 140204243271870) (lf 7969903275824812474438) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 121506572181645) (lf 1080949679992668188) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115691389105) (lf 8855464081656258527296) (lf 106115691389105) (lf 106115691389105)) (node (lf 140202699579551) (lf 972878684514615316) (lf 140202699579551) (lf 140202699579551)) (lf 3195179))) (node (node (node (lf 1597575) (lf 3252619) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 918828887084269612) (lf 1368103) (lf 1368103)) (node (lf 120410416439491) (lf 747680004065902600) (lf 120410416439491) (lf 120410416439491)) (node (lf 16644882660) (lf 6493992592248802672672) (lf 16644882660) (lf 16644882660))) (node (node (lf 253969) (lf 125353654517812) (lf 253969) (lf 253969)) (node (lf 12819243183) (lf 119852807700532) (lf 12819243183) (lf 12819243183)) (node (lf 14564352197) (lf 999903577189629960) (lf 14564352197) (lf 14564352197)) (node (lf 2023635) (lf 882796791798988838) (lf 2023635) (lf 2023635))) (node (node (lf 100615985488019) (lf 6715389547731715719196) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653869361651925142) (lf 8855355989767643299894) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1558297154224275482) (lf 101164465651724) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3211529)) (node (node (lf 6375858207) (lf 8486511165991677591580) (lf 6375858207) (lf 6375858207)) (node (lf 13624713411) (lf 1144037459110920264) (lf 13624713411) (lf 13624713411)) (node (lf 123710025212121) (lf 6493974572352735019030) (lf 123710025212121) (lf 123710025212121)) (lf 3309887))) (node (node (node (lf 2483200005) (lf 85770966892555) (lf 2483200005) (lf 2483200005)) (node (lf 22542605918217) (lf 9371765739143089799212) (lf 22542605918217) (lf 22542605918217)) (node (lf 130305886871693) (lf 738678302235164680) (lf 130305886871693) (lf 130305886871693)) (node (lf 1941709) (lf 891800692518862880) (lf 1941709) (lf 1941709))) (node (node (lf 1433759) (lf 112159514787898) (lf 1433759) (lf 1433759)) (node (lf 91880723694654925561987088) (lf 112155286896692) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 52232775720983) (lf 130849266335752) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986667575) (lf 7453367408067613327408) (lf 7986667575) (lf 7986667575))) (node (node (lf 5972860937) (lf 963856087936040988) (lf 5972860937) (lf 5972860937)) (node (lf 483357) (lf 1144019866924613690) (lf 483357) (lf 483357)) (node (lf 1843421) (lf 6051225691885624573972) (lf 1843421) (lf 1843421)) (lf 3162391)) (node (node (lf 53328528777233) (lf 100059182432296) (lf 53328528777233) (lf 53328528777233)) (node (lf 13758931139) (lf 8412724221582542372950) (lf 13758931139) (lf 13758931139)) (node (lf 15369789603) (lf 747680006884605974) (lf 15369789603) (lf 15369789603)) (lf 3162443))) (node (node (node (lf 1368199) (lf 3489988619) (lf 1368199) (lf 1368199)) (node (lf 24741897609229) (lf 9371810775139363586092) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989319) (lf 909817289648668680) (lf 6375989319) (lf 6375989319)) (node (lf 110621361578709332299202606) (lf 7305703376888051138596) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 11879456909) (lf 117656804573256) (lf 11879456909) (lf 11879456909)) (node (lf 1080969475564880016) (lf 1080981565829988404) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 119311441649815) (lf 7969660049559096819724) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712130777) (lf 108863999836230) (lf 16712130777) (lf 16712130777))) (node (node (lf 981871590655615114) (lf 864776894657544220) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 106115691372703) (lf 1035945568885194810) (lf 106115691372703) (lf 106115691372703)) (node (lf 105784551419033653416149022) (lf 7305649324896429572116) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3178785)) (node (node (lf 1008911880453062800) (lf 1008906378532012072) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 98531217821735768159698950) (lf 9371981942711529554020) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15369543845) (lf 972878684648833046) (lf 15369543845) (lf 15369543845)) (lf 3162463)))) (node (node (node (node (lf 548875) (lf 3211631) (lf 548875) (lf 548875)) (node (lf 55528894308389) (lf 981902372551442472) (lf 55528894308389) (lf 55528894308389)) (node (lf 12101460473106039095364) (lf 792714901499052040) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 135805726941383) (lf 828750302701420570) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 81000833945388945089052676) (lf 1080958477629521964) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288719403) (lf 918834384642424884) (lf 3288719403) (lf 3288719403)) (node (lf 1728595) (lf 104465953177608) (lf 1728595) (lf 1728595)) (node (lf 202317723713584) (lf 7305703377987562766374) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 7748434236364146507923) (lf 1080990363466727526) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802505339063) (lf 1035927976698921014) (lf 135802505339063) (lf 135802505339063)) (node (lf 66526963769417) (lf 7969714092754625363980) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162371) (lf 999917870841004112) (lf 3162371) (lf 3162371))) (node (node (lf 990878240020267148) (lf 8486421093999130017820) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 869299194036617376) (lf 1035940071326974024) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 9371954918371161129118) (lf 7453367392674450538516) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3178801))) (node (node (node (lf 1335443) (lf 3449251) (lf 1335443) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 1026915279751774252) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1679437) (lf 882787994900283400) (lf 1679437) (lf 1679437)) (node (lf 15906463915) (lf 828753601639006240) (lf 15906463915) (lf 15906463915))) (node (node (lf 81605370723245044590002182) (lf 139647037456436) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452267) (lf 131948912001076) (lf 16040452267) (lf 16040452267)) (node (lf 14161584277) (lf 972885277557686280) (lf 14161584277) (lf 14161584277)) (node (lf 1728691) (lf 972868784883367974) (lf 1728691) (lf 1728691))) (node (node (lf 963857191810515078) (lf 7895981168451274506268) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 136902151184567) (lf 9371909859828724056118) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610245066907) (lf 7969885229540465754124) (lf 122610245066907) (lf 122610245066907)) (lf 3178765)) (node (node (lf 14966595743) (lf 8855464061865049227292) (lf 14966595743) (lf 14966595743)) (node (lf 14161600707) (lf 8265123241897275113548) (lf 14161600707) (lf 14161600707)) (node (lf 123709958095064) (lf 7969714098252183502870) (lf 123709958095064) (lf 123709958095064)) (lf 3195205))) (node (node (node (lf 11074117765) (lf 123154362793995) (lf 11074117765) (lf 11074117765)) (node (lf 1333091880732508168) (lf 981879282807029804) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 990904631520952460) (lf 882793492458504200) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16175177901) (lf 8191327234213792120864) (lf 16175177901) (lf 16175177901))) (node (node (lf 1187857) (lf 126450682773515) (lf 1187857) (lf 1187857)) (node (lf 91882494649641645356941328) (lf 126450682888244) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 47834326425623) (lf 5682263784414951669772) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130743) (lf 8191246178216592326704) (lf 16712130743) (lf 16712130743))) (node (node (lf 1261056276323024904) (lf 1035913683047710748) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 434221) (lf 126450682888250) (lf 434221) (lf 434221)) (node (lf 1810589) (lf 7969687075554907602964) (lf 1810589) (lf 1810589)) (lf 3293463)) (node (node (lf 106113677910173) (lf 112155286732840) (lf 106113677910173) (lf 106113677910173)) (node (lf 13758931077) (lf 8486529212276024311894) (lf 13758931077) (lf 13758931077)) (node (lf 1859779) (lf 828755799991205910) (lf 1859779) (lf 1859779)) (lf 3391821))) (node (node (node (lf 4899020805) (lf 105562176487464) (lf 4899020805) (lf 4899020805)) (node (lf 97318390292645) (lf 8265060173910305767468) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972619) (lf 1071946878649925640) (lf 14966972619) (lf 14966972619)) (node (lf 16175194319) (lf 101166076264484) (lf 16175194319) (lf 16175194319))) (node (node (lf 1543675923) (lf 126452897726536) (lf 1543675923) (lf 1543675923)) (node (lf 3959873587) (lf 1035947767908483124) (lf 3959873587) (lf 3959873587)) (node (lf 118211661586583) (lf 6272568601973985820684) (lf 118211661586583) (lf 118211661586583)) (node (lf 1941725) (lf 118759604551760) (lf 1941725) (lf 1941725))) (node (node (lf 18143888236565) (lf 981870486714007580) (lf 18143888236565) (lf 18143888236565)) (node (lf 140200551833775) (lf 1080983764853276730) (lf 140200551833775) (lf 140200551833775)) (node (lf 123710025195735) (lf 6494001592850987663380) (lf 123710025195735) (lf 123710025195735)) (lf 3309861)) (node (node (lf 2886000675) (lf 4832313384) (lf 2886000675) (lf 2886000675)) (node (lf 127008023109831) (lf 693631310173929480) (lf 127008023109831) (lf 127008023109831)) (node (lf 61029808365607) (lf 7969849206241004863510) (lf 61029808365607) (lf 61029808365607)) (lf 3318163)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309935) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125905692565667) (lf 1080987063388209192) (lf 125905692565667) (lf 125905692565667)) (node (lf 50032947060803) (lf 891794094777597960) (lf 50032947060803) (lf 50032947060803)) (node (lf 9076870067985174806694) (lf 6493992588950267789338) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 95118293049477) (lf 3892740107) (lf 95118293049477) (lf 95118293049477)) (node (lf 3154468903) (lf 1026920777309929524) (lf 3154468903) (lf 3154468903)) (node (lf 1728707) (lf 12348686344) (lf 1728707) (lf 1728707)) (node (lf 132507192107185) (lf 891813892429758502) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10537312389) (lf 85765799608348) (lf 10537312389) (lf 10537312389)) (node (lf 105015642841239) (lf 8265006136212335362102) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101272279) (lf 828753600296828940) (lf 15101272279) (lf 15101272279)) (lf 3252619)) (node (node (lf 2214846487) (lf 8265105201110486532124) (lf 2214846487) (lf 2214846487)) (node (lf 106115221553312) (lf 1008923970718318664) (lf 106115221553312) (lf 106115221553312)) (node (lf 53332690018385) (lf 8191246162823429537812) (lf 53332690018385) (lf 53332690018385)) (lf 3309873))) (node (node (node (lf 1089541) (lf 3219847) (lf 1089541) (lf 1089541)) (node (lf 100617059360931) (lf 1144008871808237612) (lf 100617059360931) (lf 100617059360931)) (node (lf 44535388872717) (lf 972859988789870600) (lf 44535388872717) (lf 44535388872717)) (node (lf 15235375275) (lf 891813892027105312) (lf 15235375275) (lf 15235375275))) (node (node (lf 1433745) (lf 1008906381149601846) (lf 1433745) (lf 1433745)) (node (lf 1450033) (lf 918839882200645684) (lf 1450033) (lf 1450033)) (node (lf 14832672917) (lf 108857020432392) (lf 14832672917) (lf 14832672917)) (node (lf 8121147495) (lf 101166478917674) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214780949) (lf 8486276978811053899804) (lf 2214780949) (lf 2214780949)) (node (lf 16644513974) (lf 105557948629050) (lf 16644513974) (lf 16644513974)) (node (lf 999920078253867162) (lf 6124994653782087483412) (lf 999920078253867162) (lf 999920078253867162)) (lf 3293453)) (node (node (lf 12819095703) (lf 819749693805658152) (lf 12819095703) (lf 12819095703)) (node (lf 8338874188302428700867) (lf 8855446073854818779212) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709823844512) (lf 828752501456273430) (lf 123709823844512) (lf 123709823844512)) (lf 3211591))) (node (node (node (lf 13221798021) (lf 85765799510027) (lf 13221798021) (lf 13221798021)) (node (lf 10994466657705893576714) (lf 1080958476085575724) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1695823) (lf 972865486348091400) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 7305658340891777351716) (lf 1957999) (lf 1957999))) (node (node (lf 5435957261) (lf 963875882433953856) (lf 5435957261) (lf 5435957261)) (node (lf 106114751766673) (lf 981896874993221684) (lf 106114751766673) (lf 106114751766673)) (node (lf 103367511432038939215151126) (lf 6272559594774731063308) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577781975) (lf 1071961177267748926) (lf 16577781975) (lf 16577781975))) (node (node (lf 85231410240267290920763402) (lf 819740897981153308) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356244535) (lf 963882476215304250) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825498701915) (lf 7231844334202947633172) (lf 69825498701915) (lf 69825498701915)) (lf 3490073)) (node (node (lf 123705863938193) (lf 125351036878888) (lf 123705863938193) (lf 123705863938193)) (node (lf 47833655337027) (lf 8486511200076538052698) (lf 47833655337027) (lf 47833655337027)) (node (lf 195719848542276) (lf 7305703369191469744150) (lf 195719848542276) (lf 195719848542276)) (lf 3260753))) (node (node (node (lf 79791760605864921497911300) (lf 123154362794024) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 130303739125925) (lf 8412679162496524402732) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040845519) (lf 91264834125832) (lf 16040845519) (lf 16040845519)) (node (lf 140203907735727) (lf 7305793448880598712356) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 3422740499) (lf 1008923973335646294) (lf 3422740499) (lf 3422740499)) (node (lf 1387137825643986964) (lf 1026943867054456884) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9076798002144061571270) (lf 7453160222693544607756) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1720444884563640414) (lf 7969885257028256448574) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 2214830093) (lf 1080949679992553500) (lf 2214830093) (lf 2214830093)) (node (lf 1144019871287656606) (lf 1144040757645852730) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 140202833862863) (lf 6494019607249497178132) (lf 140202833862863) (lf 140202833862863)) (lf 3260711)) (node (node (lf 11476967587) (lf 126450682773544) (lf 11476967587) (lf 11476967587)) (node (lf 1035945575865442438) (lf 792710503452475400) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 13208400242012121219110) (lf 7969876227838769135638) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3440993)))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 1335429) (lf 1335429)) (node (lf 1026915284114751620) (lf 819749693805723692) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12175256455500754599946) (lf 999880487445102600) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16712081637) (lf 891813891624452122) (lf 16712081637) (lf 16712081637))) (node (node (lf 7526974222789667537028) (lf 117656804573236) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449468967) (lf 105557411708980) (lf 7449468967) (lf 7449468967)) (node (lf 14430134419) (lf 882809985133166600) (lf 14430134419) (lf 14430134419)) (node (lf 974947) (lf 999900283486847014) (lf 974947) (lf 974947))) (node (node (lf 3691241495) (lf 1026906483658653724) (lf 3691241495) (lf 3691241495)) (node (lf 135802505322647) (lf 1008906378532159542) (lf 135802505322647) (lf 135802505322647)) (node (lf 136354476007638) (lf 828759097855049740) (lf 136354476007638) (lf 136354476007638)) (lf 3449251)) (node (node (lf 4228112411) (lf 8412697168098940895260) (lf 4228112411) (lf 4228112411)) (node (lf 5033746499) (lf 1080983764853276744) (lf 5033746499) (lf 5033746499)) (node (lf 1585320401457315920) (lf 8191327227616722354196) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3359031))) (node (node (node (lf 4630585349) (lf 3408255) (lf 4630585349) (lf 4630585349)) (node (lf 1035927981061849222) (lf 7527091331768779194412) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121509793849541) (lf 882790193923571720) (lf 121509793849541) (lf 121509793849541)) (node (lf 129757540335786) (lf 7305793446681575456800) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 1695883) (lf 1116992772206690358) (lf 1695883) (lf 1695883)) (node (lf 62125695672361) (lf 1035933474257109044) (lf 62125695672361) (lf 62125695672361)) (node (lf 120960373522580) (lf 111056043720712) (lf 120960373522580) (lf 120960373522580)) (node (lf 8523800663) (lf 891813893100847152) (lf 8523800663) (lf 8523800663))) (node (node (lf 5972959255) (lf 85765799706652) (lf 5972959255) (lf 5972959255)) (node (lf 34638576050203) (lf 1008911876090232890) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101305051) (lf 7305586274501646270484) (lf 15101305051) (lf 15101305051)) (lf 3244303)) (node (node (lf 1318945) (lf 981879282806915112) (lf 1318945) (lf 1318945)) (node (lf 11953832472922519257092) (lf 8855473095452583051340) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 6913024035) (lf 8191093041535610290198) (lf 6913024035) (lf 6913024035)) (lf 3342663))) (node (node (node (lf 188423) (lf 1008892087498440732) (lf 188423) (lf 188423)) (node (lf 783720904639398026) (lf 7896071249239915102252) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449747535) (lf 101166075904008) (lf 7449747535) (lf 7449747535)) (node (lf 69826572574767) (lf 7010528450110397169700) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 3288604689) (lf 1144019866924613643) (lf 3288604689) (lf 3288604689)) (node (lf 864788446912544912) (lf 981902372551442484) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 122610110881991) (lf 7231790286609372577804) (lf 122610110881991) (lf 122610110881991)) (node (lf 206716307161176) (lf 972885284000301124) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 120407194837147) (lf 8412535038512355262492) (lf 120407194837147) (lf 120407194837147)) (node (lf 69823216705567) (lf 1080976068271767610) (lf 69823216705567) (lf 69823216705567)) (node (lf 69825498701855) (lf 6125057704176870785044) (lf 69825498701855) (lf 69825498701855)) (lf 3244315)) (node (node (lf 1008894837821505680) (lf 139646432870440) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 56630687883331) (lf 9371972933313251541088) (lf 56630687883331) (lf 56630687883331)) (node (lf 15369789637) (lf 855785094336987158) (lf 15369789637) (lf 15369789637)) (lf 3424599))) (node (node (node (lf 614411) (lf 94561490010123) (lf 614411) (lf 614411)) (node (lf 130304007577741) (lf 8412724198492798189612) (lf 130304007577741) (lf 130304007577741)) (node (lf 62127843418185) (lf 101166478606344) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114718415) (lf 7969885242734605287460) (lf 17114718415) (lf 17114718415))) (node (node (lf 10403094675) (lf 1144031962157006934) (lf 10403094675) (lf 10403094675)) (node (lf 65424633159703) (lf 1144039658134208564) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061472918) (lf 6125012663782550487052) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204310388927) (lf 8191246189211708604484) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 86322065875085) (lf 9150449837458353291292) (lf 86322065875085) (lf 86322065875085)) (node (lf 1581121) (lf 8412724209487914467392) (lf 1581121) (lf 1581121)) (node (lf 122610245099679) (lf 855785094202769428) (lf 122610245099679) (lf 122610245099679)) (lf 3408169)) (node (node (lf 12013854883) (lf 963875879145439272) (lf 12013854883) (lf 12013854883)) (node (lf 40136939708425) (lf 909804095508938760) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577847527) (lf 8191246163922941165590) (lf 16577847527) (lf 16577847527)) (lf 3391845))))))
set_option maxRecDepth 524288 in
private def p32614 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x204050423b80ce08ea121c067048508fe033823e847b019c11e424180ce090212fc08504bd3c960428f2487e701a41f9412d80ca04b2099c065026504d60328134813f020404f409d81020272051c081014504c60328130825f01940974f1981063c620b2c08302c9058e041816282d3020c0b443f580d20fd21fbc06907ed0fc603483f09e8b0eb47a24f1380ce3c4a3c2c78504ad414e0d5877780ca1dda828c5cf0069413e10f904d8ca21bc2825c065035604b27d7c29301be0e1416347879f5e1e1a824c6550899411e2f383d29ff3008c01883f28ac3158c2b08ff906c941160d785ab03bd410e2d581e087f301a41fc50418b1e164424d853aa07f1924143503d8cda1c2a3d3c7ef0f4d1f363d487cc8eb71cbc41a875aa07701e406a826d0086023281cc1f5206f0acc816c067205940d60d580cc9f973f2c12d474188e6185a057c741015d1c5600b87150e6540ce3b880909fd70aa47f55031880640be3458488a05b180c11e502b80fa3eb2814c7b50e49409e02e807f0e3a4022404c825101140961cf841ea0470e340f24fab9f5602ba7c7c2971f1d40863db87c9906e1f2280fc0850546033239dc05d015e1cec41a872500ee0014801501d85b6033280dc0e903bd406603382a50199405e2048486a027067c03d9012a02b084c1a482c6a02703d417e8faca02302e4173500f85f20df2806c0390121402622c805d073e4022805c05d2013100c1f1473f8e7e02ba803c7d109111cfe39f872900ed1d163a280ae8e2b209c38a4f2f8b363cba38bc05d0e2d401639d80ae96fb1bd41c2852316f9400e112822e9ff33fe40574fd58dd60cd2412c839104a1a8a3bccfd50ef1400602981189fff1ca43c94ffd870a0b327fdc59b09193eae7d582329ff31d043d2c8150f493fde13082de9f3b005c0578f9d0e251e2e3f7878a9feb0e1c19d4ff380ca06e4271812e8f63209c3d84ff18d323cca7f7c0fd1f211efe3d487be9fdb0e1c7f5c69905cd3fa60c08f569fcf0d0c4b447718ee202ba7f2c1f704351cf639e80ae9f3f0cfc0578f9f02ad3cbe057848d1e5e1cea7f1c0fd00ca06dc0964fe18e521cca12ac33f04a92d5656a834316a92da6574834316d1149e24885550a4d3f7e2aa8bde9fbb01f412a4fdb8dd60cea7ecc7db0f521ce27ebc78b1fab1fbc39b471b8e361f6a38cc78b002e1fbc38c4fd3854a08ea3c0c81f0f013f467af85a09ea71ad437047e390721f8a416c82f10591d0e3a180ae8f0b1e147a982c69f9f07641ca4fcd8d7e156437d4f8981ca3e22494c34312513e4603281b71f213f2e0578f9d0f0d3f2641a87849f8f0d0c51b4fc583de17cc11a4775904e1dd2394c8270e513eb602f80af1f5a04927e1c0c906f93f063c38faf05911cc641b87309f7f3e2c1644fbd9e361ff27cac6a31f2a1ff27ddc8370f0d3eae7d587749f7307641cb4fb380c23eca7d3c0af011e1dc639d88350e5d1c763df871b815e1c743a247118ee21de4388871b0e4a1ef47d347b98e7e02ba38bc0af0e761cfc38887170e4a1ee47d3cfa700ed3ede41387b89f6b1de43f787bc9f6707bc1174fa99f5202ba7d8c08d058e1cc47d7c8370f211d2e413874a9f5b1d2c7d5c8270e7d3ea63a182cb0f2f1c6c3cb4fa7800e0f8a7c4c08103023e223a3c8350e8d1d8640a87609f4b083c5e34f979f2e1dc27d1c8350ee11d7641b875c8f6b20d43da4fa1815e3e7e3ae8f9d906e1cf27cdc38b06f1059e04181669f3302d416f477781fa04b23a6c74d102a1dda7cbc8350e493e5641e88229f271c6c3bc4f91861a04b2112c779015e1c6c3a1421d843a007c112416b810605aa7c7c1ef045905ae082816a9f1b0b1c7c5c0af0f1e20d439d4f89809a02727c3c0b706f9207603382b103ea08ea390c72110393e16010803304353c76041816a86ef1ad478e437586ee031c1ba4f8381920de27c0c6730e0d3dfe28784831ec53df628c86ec9ef707fc10086b09ef307142d0479990721e627bbc1bb06f23dd606585909ee71b3c19786ec9ee307ec01a4a8585862a127b7c6c10df51e7e41e879e8eaf1b2438347238e461d5a7b6c0750a1630da7b5c1d90b6d1c7e38f87a106051f7641e87dc9ed30b7416a80cc9ecf1a5437846c78d8e142409184d69ecb0ab412f483b8dee1a3441d883d10353d8e36f8f618b3e3d7e416882f0fed3d662398f5889d713c4275810e9ebb151c0f081df035a0e427adc101023113fe1d684fe9eb3137c3f34f5781fa04627aac119005e08827a9c8350f1d3d4623981b909e2162a7a7c0b90192077a7a6c06907e61b5c1f84f4b902a1d327a4c3f31e8f17ec30286b083f707e40fd86b09e8b01a423683f09e871b2436685889e8311dc0664f3f8d4a1aac27d4d9f9b3e35142648d968fcf06bc2c541e7906a1f9a0f0c1e7016a078279ec6550de13cee36486ec9e7318ac79bc6251e6b1b2c3764f3381d20e341734f31890e1ed4797c8350fa13cb6154868689ff021c236842c89f313fc35384f89e5706bc0ef85a90de1163603483a507e516262c680c90b113ca632a8f278aa21bc2792c1fd04bd3c8e37085d910561ffe41c87fe9e43195478fc5490de13c7637086f910523c6e41e883a9e3304340b24f178a1e1b9278ac497093200d2789c1fd0556090a788c50508fa3c425dcc47f09062ee2788c3dd081d) (ReplayFast.packedGroup 6 0x46361c583729d870e341c48ec2a2ff01948bf518b886610c466f5183a3060ce28c4c7211061460e36681ad2305461e67381411999461632086470859460e0f2851b23030cc4376517f80d213e28bec4750e0945ee0728ce4a0b70e2482d5179807245de219808ea2eb148c20c4fd784ca3f5a8b9c40d081237da3c6c7a90f19441e397808c9faf02347eb8fdc8013119414d80d70866023c3978fc90f56106c20e8009002a441c0aa825aa2e3021415680cca2df0ac411d516d81de03d4667516b802e1c9a8b4c05722cf179c110516580ae00d28b1c5cb22c31b643584787851e0b1c3c38fdca2bf0a3c0f6826304ad457634582cca2b7139c8acc1b1020a04d28abc4df22ab11cc1fb513788da44da6a2cd431a8a137c69f515383660ab41b942e984fe039c05042e185d202dc17051518726060c378514f850a0a1c8a6c18520cd452e78d86f6a2932acc1a78a5aa28f2aa41a78a50a28b120441d51438b7617623f8c7f10ff916862d088458ff221128a0c5470de144fe2a384b8a27b03fc0b1513b892a12e289cc6430de144de1d683f2a26b150424a84baa267125425f5131879a12fa897c6db0a0144b636d8326a257124c25e5129892612ea893c3cd0bd544962e18638a24707641c951218a86109429a511f855a0de288ec76b0fa5446e0e585a4a233045c25f51178b8e171401a5115892a14d280ec2d32039075e33b80cc83a3075c0e880cca227191437851118c5a1bc2467c2d9072922a64548343119d443e16c869ca21b120421d510b8da61c32884c0610f7a3edc7c987b9001a08ba883c07f08ca1fea882c08101ca0332881c01d043544062a1853aa1ff0e941f84809901217da87ec051013d43ee19f8364a1f3014c11050f78e621eda814c3e3205201da87ac5c90c7143ce14983850e861e9c1b050f18a960642877c105209543b604185770ae6033401181648af715ec24d8534a1d706c40828162a1d3195422950e78a5e3c62872c6d30e0d438e0d8812ca1c303fc0d4817902c5437e1d284f1211d437606b8045086e0242849c6452125436e0b18167021a14d27e0c26303da3f0286cc1ab07160792828c5ad0de1183e2e890508c17182c30786b0a1af1a5c17250d581d23e240c0804d04fe419404f50d38102063a868c54f0de10ec61d883af0d61433e3df83e09f3f01f414c8f9e9f9701f414c833f1f953e5e7cb822ea19b19d438250cb85521c1a864cf970459431e23983f8a18b11743fd50c380ca06dc06650c18da615d438450bf8e5a1f6c24650bd837204b285dc6470c7d42e61c38372a16f06dc1538387061a0dca85ac643216719b431e5069852e07bc03e80610f721dd483450b185521a64171503580ca40d2857c1bb06e542b632686f0a1570cfc0cf8156a153193c1444f4183763d02853c687214b172431f50a387360f82850c66f0199427e261812ea13b1924144509b8f521dea84cc5ed07e5425e097803107e141d623b9074a12b0c7c18b86b09e830ad47a050938b8618fa848c6430c7d423e23983f0a0eb1c0c83a508d8d121892845c437011d42262a684baa10f0f4c0198220a10b1794378508385f20cca840c22320ff00cc1e9507d8ff61d1439287bf00ee41ee00383e0a0f3405c378507789a20492803c7fb200d41d615a8686a0e705b408c50718fda199282ed05d06e541be2718132a0db0e941fc506b804a086a834c22d05f20dca833c2810de141962a686f0a0c707ec11150618e5201da82fc4750b19417615a8704a0b70be4198505987360f8a82bc389066140ce36987049f830a3c7e08256a063191c3784f5b90323d6c08c85e102061ac418786e9066d409e0c286f0a04b15240f143a987560ea43585017809e0a0422580a0a02706843fd500d8da615d4382500b8522091480150058a9e0632801c0d5008609b47d84ffd89ce0fda7fdc6eb0c510cae36d832486470c8c354832a9f6b3ed41f14785851e1e127d8c0791f613f1603c90329f5701848014f5d80c23eaa7a4c0691e913d560719030907b1184813471180c61c4212ac07d04a920e606e9016906f11747fd483585263ff2417c07f2049209e14e90129047018c7e2481f8a9e3d7240cc0531ea9205e22d900a902b01e4806480d80a6086a03bc05d00ed055e03d8156845b0184116409180f2024212bc07d04ad056603d815882bb01ec0ae43e380c60f8a046c0790119106e03f841a87c3018c1f043e780c60f9a1f2c06307c9056e03d815a84630184118423580c208d2117c061045d08ce0308232824b017c092441980fe106220ec07f0839023e03c808e9017120421c425b80fa096a20fc07f083d096603e8258900f20bc40547df905e1f7a3d0c82f0f411d5641787548f9f20e43e7476d904e1db23fdc83520091c3e41a870e8f8f20d440647ab906a1f1a3cec7ab0f391e0e3d587828eb31eac3ac47f98ff61fe23e2c7fb0f891f0e40f87c29003207c40046a3907a1a8a3f8c83d100d1ea63d488188fdf1ea43f847db8f521f6a3d9c7a90f651fb63f788168edf1fbc3b747af902a1fb23b4c8150ed1005e41b80168ed720dc3d74713906e1daa351c8230d45005e38980168e1f1c3c00b5055867e067c14c83609f1f01847c74fd380ce3f4a7bec6cd1ef93d960428f649eb316ac7ac4f5b80a63d6a216c0870859029604080a48143)) (q (ReplayFast.packedGroup 6 0x31d472bce5704963a3a935c6cd187149a603480670802103463a52318c3648c292dc245048e323292bc069199617cc65c522d9ffe0b2245ac0c5018201a4032859124ae163a27cc0c1116a02cc0f284f9245a496c6618e4d00ca499e09e8e04a4cb0d54196526380ca49866de8c6b027a38aa92fc249028e358a92ecc290276303a92dcc591b954936033806518f238c66e4813d1c6122d627c8c59245a019c45a8dcb1d5d22d691684f918b222d46e5cc39194f329c47b851111cd329e284850b11d530e60348065187131ee45b822b1209316606280c10d9a493245ad22d1986496c916806900ca22d43668c39892613f245ac0651c0a0cbc91b82491da20e3409e8e4c89f348b478780651c0e48b427c814100d201946648c39099232ea27cc065245a01a427c925b11ee31ec6e58cc9116a235c06080b30396079462c48b580ca30e419788b5027e329c1c48c589b9748b4032806909f221d403a88e698f701940338eb118f605046e5525ba45a491292cc06500d213e47878e071e16101426488e691f323e445a822b10e9495e24d84fca4ab03140609254a48b03140608065248a495c0a092551bd1495e06280c11de6495637691c5249b1b242c85245818a030437691c50d92164464d522da45a49349224da99aaa36a4608806524a704dc6154da980ca31346aacd55027a050c69c4d559aaa04e46d45251846a1d34092524f986a04dc60d524d818a030428c8590a49704e46f2524989661bc2653c06518720bf4653486f90ee072c4375247993637a409c8d88a48b1bac778524380d23baa920c019004a194491fc65504451fce3f986c691ab23ac0e588d4a47b04f40a18d40a47723dc0e588d6a45b1bac916523584de0b7a917c5450de148b67be922f0c3e48b2477c87111de48d42f99233193948e603480651bc6324c09e8e36a45b0304059922d192e019c74d80651bca00640129229246e09241238ec11cde0b6410f522f818a030c06080b300ce01947788de51d36325c917858b2452150491b8249048e3b0473782e304fa1bc291bc875024621aa91ac06718e23a2c1258e52a46709241238e62a46322cc11588eea45f0304059922d83ca01946f28c97027a38e2915c019004a08823f9c7dd0fe548a6033806506d20c8a913c64d20c948961488faa8e231c4411752078362139c097475b81ae06840b9852321161d6c903522387360ff41f0522183d6487e14f822ea43b046490dc54f097148662439061a0c21f5290bc021004e00b40198f15097948563d887caa42711d41f952118b921902907c6092365483606480b903c9482e2219209874e10b2903c0f102e60562902c6d50e0d480e14a80d50f7114be2978f1ca40315f478e4fd79ef608ea001c33f04ca48040ab800300223f5a900c7630ec21e2c39a8255000a02328ffc52302b93f5e1478fd6a3fb017c0d28742a3f703940bd809ca3f30ed435851f7852e08d28fac05507a547ce0bf913ca3e3068c0924ca385f20bf41be8ca2912b225433150f187a2014c2f54d67831a43c407f8f1c8aeb15d428b85ae9a6b359c6b584c91a6947be033823d005603328f6c82b0ffe175a8f5c67323d31b4438251e78926479636d86b0a3c712ec260849707a5478635082f6a3bf1b541b48708a3bb126c29a91370a01476e1dd85d6a3b31bbc8ebc18d0316013405051d58caa026c14340a580a20292852c087010a42927cbcc711d2a0ffc74b4e5582220bda44ccf9700ed221e72a8899110d474e3ee84d69f031b447c04d1b84da346a8e6c47f0d19472604380830a8a14e28e3d1c719f210c467951c7886610d46fa51bf85ea1ac272ac3451ca9453e78d86f8a167190c8594e658c961bc272fc63f0c82190c3434d4b9aaa352c0b88cda90d314fc4344e5586862202728c081010a0a1c141865323953856400879a98c3020404282d9239922661a788989163151c28b9128914f199c44ac7ed0e85105e6a8817119a5105620a84171f3921a604380830ae614e242cd1c7017a021c00d8085005608ec42c8e17071a0e2444a8e15113221a4630821b110222c41069093114d22c604288b098c30e340428c61229d38562a786f1069e31841a1888698c3006c01591d30ca60882458ce1511620cfc72a8c6104923992458ce5f1b660bf47284895912a22c2802c087010615048ea4859a00a472442c5005868e46fa70bc0810106401270ac081010a020c67e8e1504ca385a8eac4950a75474e040808501060a0c144838d0dde06328e8c01b0056086a8e7c5f90d6147363278286a397006c0158220a167021c04290b28e3f1c7c42051c98686215244ac3431129471e01480bb0259471636686ec9a0705d40b78d02a38702f405882e2a38319b434e51bf86a22262687c1731a1d1c7638e83e0a37b0aac0fe823ca3770a948d951b980a202828dbc203040a1ac28dac07d051e1d0a8d9c1f5047946c6230839f07ce408420f51af8b5616428d6c5f307c946ae03f84630ff546a614e81a70f7116662cc859d1989469e12381eb0425469602691a49e0b165c2b54e459e0a165c2ce8e449e0b3c142cd8e42a34b039c13880a0a34706cc0b151a181d2467e0d680cca33b152422086f0a33703a48ccc1af0199465e76f84091ddd36066c284091b01465623a83f6a3270a8c137919183ee097a8c7c1ad054e) (ReplayFast.packedGroup 6 0x219469683ff209a04f46fa504d896a34ae06080b300ce39047538fd103be0e340c0837f02da3b248058d2a9a5b030c06080b300d2019c82691311d56391c1238f331fa2077c0c08ecb06fe05b46968291200544c62599138a09b01a4032813d1bf521967b08ef509661214012886507fe413484290f8a09b01a473e48659ec23bd425a84851cf23d8477a84f91a8a147c2818485004a43e42f0859f066e1fd48f3879905d60bdc03a88649deb121482684051dea44c2915c0671d5e0a4412380651c0a0304059813d1c9a077c0f2816d03020dfc8018d30a263413420283ff1ec2121427c8067004a3c0489892298bce43e2898c87d1d06091c757504d8a2212140348f08a0531b5c61c4f61890a01a47b08d929f3b15348944f61890a0ffc2028d911f3a3d849158d689ec3019c6b9824709f23d827e8c0c1016607927cec0671ae613e42f38d69048e3d8643e8ef59ec21b926a2c4851b0a12146a284851dde01a424284051dcd37866f0813d1c69351603484b511e33b9c444c3ff1db9121603488f1090a324c20688b91dd222244788069090a324c03288f58272378a439c5e72455218622586f0890b21cc2428861081a23c427c806900ca147c6fe81391b2921ce242886108121034478847d09f20304059806911ea077c0c1851f1dfa1bc4323806900ce3ab4013801907a6179c73f824710e523d62428861081a13e428f926e890b2184204840d11e211e423e8485090601a403284c31a8a23d493784b51be2388e09e8e3e91eb0304059806900ce0194013801903be07940bc8183071223d4378864707a637c47528da99dea209c71148f58de2194432588f49a8b2184204840d11e20304059806900ca35146d581df1f3a04e46fe8df1094e36a27cec8f110c201942068d451b56030405981df00d223546cb8d9509b236a66d48e338a9e37a62f186f09a8b050c09e8d449b5701a40328dab027235626d4c0c10166009c00c81df0a9e12fc3788c7b8c8e0f4a455c4930a9a44c2447c6b50ded222e212863890c3144403488f11972019c63a8065186211e424284f9018202cc28f84c310c231440ef81e5071232840d182fd053a209c620817b02f22ff460b807901de3eb2430c8f100d20194618847d10c2222c09b8c16911701a465c84b3215a2274378864f069e222a430c06911e232e40328c3108fa120c47a854d026e071460b8861096a22ac62c834f111d316632a809b08a930562f6862891e3120c478847d182a23d261dc38903c9305627c854d209a18aa5f8cfd10dc923c61fd840308f2121424180c50182008c4788cb117e2162c2c784c3182a3c7461f4c158de60194617806718e6016c03d819d104e327c3818cb3053e17cc4534bf18a8244e2487c39f083123c645e8401018a03044789271121e2fbc47c858a90e3019c63c8065186e1b5437e86d10e02495c4388ca497df1b4c61c490f818a03042c788f98a821bc2478c8bd11df12c437848ed91da30245f58171180d23b64768bf102e630ea476c17502de2fba45ec027003219342f183d290d7030405981e51165212e03c807f10962fe42218c9489f313e4435887b117a1bac06080b303ca22cc91c840307f623ae25a8c9091b322e464948b791b222da473c015000a40a2470c5bb0bad237616c839691b710246f848d580d2235420184091b19235603488c1982e0fec60a48b380ca36a243dc86b0dd621ec91484f9018a030428c8591116622f644d88bb86862302459d2430806326a43dc86b0dd613e445d887b0806102403480651bc63b6409c8889896a360a43dc86b0a321bac27c80c5018201a40328019004a23ac45988e7024622f443d88ed1bc637a42c585410de22224470848111e2187434a869b044223ba444c89b00ca490432a8db70422222245ec06700ca370a45dc86b0dd6019c638886b0a3222ec45988db11cd22ee43585190dd613e403488d50906237446d88bd0c3a22ec1ee8c9291b7048c46d48dd91f6187447c48db90d61bac0328c2a91ab22dc46a88f691b3120c45e48d580ca048c615411d823e04747ce48b98806102476c487b921e21ec43b48b58e4a1ed41f04893a1ee023a438c2fd117521be32986f090d721c44498f7310d631ec27c806700ca22cc922886f0dd2243c6e481231872239a437c871112621bc63d8067003200949228221116a493472d838d04963a4245ac2470492498c1c68e6890e321ac438489390de21ac63d8871018202cc0f280c30032009492682470492498c110861f11aa0b9c719486f90d631ec06080b31992495462c886f03ca235462b486f80ca30dc7b988d91ee6019c63c8065186e00640129231044231ac1228c8d070e329417e8893041e22e2435cc7b09f202cc034806700ca009c00c802524e2495462c88b510de3dcc4358c37197231e41fd8caf11b2243c11083d318d615341228c8d070e1d5c37886552161236661c923690d73dcc034806700ca100c9378dfd1d5a0e2477b807505fa21aa437c0c10166079493780c10166079462b80691972030c437926b24760f7446d88d9120a187417389070586323246dc4830396237430e88daa4e301a466484031e1949be0348065080637f46e5c13d1c9121ee30f8871090621ea63dcdcb0d9a329a487c61b0c3e48c463d8483117a08ac487526d899236c2747c06900ce))) (q (q (ReplayFast.packedGroup 6 0x65c0338c770166016c00c83bb077a10d4600817f05d202846218c8b0502194c07a829101be31a448081eb08290e0e44e834311890d9606180c101660064876809f188630040b8843510b503e6326862a81ef02a40348cb701f203dc054806919261bac28183830d721b7c41487dd09aa12444508343119903e60258517113e0d0c46440f7815201a464986eb009632ec2d58c5101c20194618819700ce31d402d85730ade0e8c1b288fd11fe1ad47a9882b10523c6c37d86f7053a0bf422f8fad0f72004407b80f90eea20942f7823486cb02a40348c930dd60d941c1c8ad0686234a1b2c0a900d2140c649804b197616ac62886eb0b4e1ae436f88291e3601a40338c7519260d9414e829119423fd4644436580d201946188cbb0746012c2b980e1032e07cc2d1805b004600641b286fb099e1fec3b388af023205b41a481cc86cb01a40328c31024632ec1d1804b0ae603840cb81f30b46016c1c184cf015e1e941b28343115d133e034845f08f632f47b38910870701a465d83a301c21bdc22f8382874701a403f807b196a14c4620438380d20194618819700b61fec3b3806900ca30c40cb8023003204640b68383039902a6025806900ca02a420483ff1e1637ec2d5813d1c8d02a60f980a900950bfe71c84031c6d053671f84031c8102a625a806900ca02a42018eff1be216ac71140a99e0637d42d5813d1c81012e2d1851b0b4613e448485f5120a0bfc28186b70dbe20cc39183a3109e07cc03384b5029a054442383fb18ee0fec1ec84f90be61d540258cc7198a133c0548c8a908f065c27c8909120a1adc36f88291e3620c43e183db109e016c61c8cb1082217cc0708cb3099e321c14880af0f4a211c37b890a908f0a440cb86f30e06327c17e838506c517d617f81f3096a17d2348cc9107f6325a2fac5a303e60bfc28d84f9096617d46568691120e11fc4798c190c551a460128619120621dc87c8c63041e22922fac2ff09f207cc28f80690dae168c1d1851b0a06242403383fb0bea241c63b86e510621c8431585c110ee185c32b8755048a1a422fac4b30c32240c1dd90ad11e50bfe1d185a309f2242406280c100d2019c17f8403080a301c2fa8905205223dc35c86df105620c43ff8721108e49642c886d10c2e195c339868d120d17d603385f51d5d0bfe1d185a309f2242406280c100ce019417f8cc9186e31e461085f5120a40a447b859109a621c436f806900ce20ac3ff88470cf2185a2fac4f912120f742fa85f311ee1b7c5f788292296242a610ccaf07f6330a603c3ff121b100c78045f190ca32e21d1c3a303e6243425985f10b4613e40348ca9180e240c1dd88f3215a18aa603c0690966301c4838cb708fe23cc60cc651004600640128d450436316408c4c0789663992486c069121a0bfc65c490d8be201a417f88659dfa102478445f18b4607cc0348025096a176c17f85f08d470304059806903be07940b6818106fe402c69742ff8b4613e417f45f199720e8691483a105f5176e03480671d5a49a475542fb9cfe103473e41f385f607cc0348c170747168c28d42fb83e601a460b8d93081a36546cb80651a7e16ac09e8d5883e707cc2d182fb07fe100c1d18d908a3701d443b43a3874621cc6b443a380ce35cc1d0c24710ed0bee0f98405080636740328d9b0b5648f46ad41f383e60bec27c851b1ec10bee0f98c1f0b46328c17d42ff8a2a242217dc4c3183a136427088b100ce30340328c051822016c42789091836235422d83a107460bec61082ff0bda133c6078067181a21dc31382450bce302a267c6990c510bfe42782ff12090e8e06080b301c2038c6049023181d0e860328c05018202cc0d18197182630ec60442ff9822176c0338c0d00ca301402d82fb05fe308417591ce83e7307c0f984f9194e147c60e41f380ce30340328c051822031402d904d1812065c09f8c1d1836235422d83fb01c21bac1d083dd099e134c0f985db074601e403f807b17d6306460385312415176e0338c0d018602cc14f829d052230846098fed181d0e8e0cb87431f260e8a0f9cc1d18221bac0338c0d03d607cc0f88c0b0ffa20a42f385db0dbe24321d1c123046907c60f981f10d450e860338c0d00ca301402d884d11fa0bec1d0829d05fa1ee47d68fb7002603dc07c83e70bea17c484243a190ca308217fc7b91f6e0f9c00983a307423eb417f908485f717cc14f87b91f6e0f9c00983a307423eb417f82fb210b1b7c3518828a09b16ac7b0cc1d1947100460d486598260ddc38188fe908f0ee42dc85df0bae240a2d1c595090a219460d859510ca12140348cb70a22168a3cdc79b0f0209322d1c48510ca168c3aac019004a31a466184b3210a08822d1c865090a211c28885a30fee1d540a84c3980ce31e425a8c72917f1aac35284fc908f219424284f901860304033806518ee30d44238cc30a1e141447e8bef18721b6c65188be908f121466284f9096a32b41cd804b0966211c0548c8b1deb04743784d458c5618a42e085ea823b030c059869b0c56194c17140a980ca30d40cb806718ee07ac12280df01520472423c07900f6300462181c502fe211a08ec29100b61d0c7c9811d045902a60338c770522019461a80c100b6008c05483db08c208bc65f8773002e03d46218d2d8a623c72432c48500ca35147b08ef5096a) (ReplayFast.packedGroup 6 0x1a40328c31071232840d1806718ea0e34644829105fa04943a787a706c61bcc37180e308f23eb44138079188205ec5fe447980d20314060845d08f2116423d8cbb196a241c2c7852922711d6e03482e519721bac37181d906751b8e033806918ea019461880c10166008c82281dd19760e341c48c89194232dc071845d104e058c62042e580d201940bfc13b186104760258069023a32dc0bf8cb9080e32a42a3811100321bc42f1864723c505fe0348cb7023a012c0328c311926048c09b812118a216b42d58cbb0dd61bc40bf845d00ce01a463a80c301660b943718291053a0a7c6448ec321ae32f2371c75b00ce01a463a80c300b600943dc87750dc6097c640475b80d201f403f8c810c5e32d2172c0c3016601a400c80d701c62ff464480a10c9a0e3417246e383de0a5c11a85ed0c52192c313469180921d6a2ccc54921590e8635584be823b01a464984c300d2329c65c86eb0a3d012e08e83a100d2012c34843a380d202a66278c5507f63142025c04b0aa6019408e83a10dc602a41d180690dd6147c2548598874702a442685470745223634d8f32909b04741d0884780d21a463488c928eab0194617871b87f630d2371c8d518351a8e8c4868c823b1b8c08e84090d4602a403492491b251b8e38d811d08121b8a38dc383015105361368090823b1a8c1d080a9009601a40328ed91b1a37c40d28efb01ba1174375814d0e3638fc2d686f1108e01a40338ea5023a3b1412482910eaa190c60a822e908f01a40338ea5004a07bc0f58eb91cee09dc406475580d2019c752829100b61dd47c987b9236a01e475c8d2904f23e2238dc06900ca04f46f8414d80d23bec375845d01ba01946f8851f09861c6c09e814c8e3701a40338ea500ca37c406080b303ca077c1c481791b511a8e1d083ff080601946fa80750d461d5402546e3874201a447846a388060ffc1d08d910096154c20183ff074202a40348065004a3b746fa86a3095212cc28086d71ff604f469586f11cf2193c40646a38a2e02a21d0c0a90032009c1d085db87a6178c47745998a021b6c19b448b889221821edc71b09150e8605484b120610bee35786a90a01060e0c18c9308163b620c1c40507fa324207bc6b90dc502a6054804b00d20094423854703060bec07b85db07b63c2472484090b360e8477e43db80d2102c20684b71df50bee2a3818305f6101420083fd096e32b217dc55322fe019c03280250b320ffc2018f011d5e381491484d11d06091c43a4183818202cc0c181de8153012c2a9917f00ce019401280a907b6211c17d86a308ce22346468cc3186e31e4071829107f61344657884d245247f46358f9303d6091411682fd194a16bc06080b318761662446c55322fe16bc65346a380d2154c8bf8065196e32e46188597098e16bc47b42fb8aa645fc0348065113a176c17d840d1bf63b2c263888c85f701a42ed855300ca00947848ecd1bfa102477e922905f616bc3518dca913b154c01283ff080a100c7808ed124523a0c2d7922a911b092443a484780d2211c4468d95081a364a446c40510e3100c6cd484780d23d8460b475589a221d2054c0a907b701a43aa83db080a20962018eee87b73ba40f9c40d1dcd02a60258553015216c42a9917f03e60f6c65385998aa645fc0328c57198630dc2cd84d111ed0f6e0328403080a499c72641f38aa645fc03480f7194e49bc78440f78aa645fc034806518a232e42cc8c31098e23da054c0c101660e342d781e48097030c0f9804b01520f6c412840307fe101442380f71e023bbc2db8f33117a1bc2423c4b71e0103de1ed882503e602a407b451b83de3eaa07bc40507fe100c033806500b6009c00c80251d5e3c047028ed10de248a406d8249117a178c74183d301ee00f42178655089634c413688470a3520960f9804b01520f6c0348065104a10340a08dfa904b176c03480c300ca016c0138019004a3ba46fe8f090812037477e84b7245216dc73f803d0de222f42f18f3307a603dc766842f233a195422582911e0e34bc22c882490b70a5c7d9484f856e092474743db8152012c0f980690eaa0f6c65c85db196e101c6548069004a48a463284b700ca30c465b80c300b6009c00c85b70de222f42f18f3307a603dc644842f233a112c32a80e3052232d45fe84590086209613688471f890f6e3aa80c300ce019402d8027003200944128c3718f2330c1fd8caf096e48a463581eb0b6e1bc445e85e31e660f4c07b8c8d085e112c32a80e305220914601804304da0f6c423c1211119209620083fd195a12dc01380190de2178c63d475580d2324c64c8401192d17d638987908bdf09b47df45a38c9e1bc228dc29103d609b41edcfc501220f6c3998775045d13e6061802504c2097c27c8bf304c62fd227cc26504da316a26ac8fb11ae0b0444640f98cf21c1a07bd02924d61882054c0a903e603dc07c8cc507f612d465844cf818602cc17340f983e6012c05480f70b4e03e41fd88eb07471bc41c1c6eb06cb190c322862a82ff194c327862a81f3012c2d386f10152325c375817f0ca203e20bfc0a903e6012c25a8cad0b560d94011801902320e0c1d1853102fe105665f843518010e8e059864923b10d9605481f3009612d465685170b56315406280c1004e164c2168cbf06ca0e0c0628027085a32fc03f8065186a)) (q (ReplayFast.packedGroup 6 0x2326240859e918b07d411d48bd86d2481245bc2a504810936106824d22861ffc3bf48b3805e007411048af81fa00740188f9d07a522b6183823e914b07d411f489f8ff6003c1f0489da30a18ea446c69323121b92441c0db0e2121f6357832890f70e248c1471191ce1c4243bc47703761c0c2c7487583de47da23dc47b1a1e384a439c547097521ae086852e90cb09bc42fc5e703ee087a42ec4950a6d21360da913c90971ac41d488078b9a00d23d0c39d086210623bcc60124251b8e72b82490dc51d8e30182408eb711bc298858e8eab04147c847238e461d54492820f12691d56105820d12991c8e489891f0422245237cc2df0c9e0b9a2edc0e903ba079416f82e70a96168a242c021074e48721d1c0fd061204b20a7c1b706f5047632c86f910821e8440383010d4217da062c6a50d563dec061c2a504790306028809c80cf101c21b804508b60e6c03392230f6e1dac1df4067880e10dc02280d70a120efc88e848680b70e6c22d8437008a43747e2873302423edc1f040278d6e16ec8f686e0804b17cc90f401980ca03140128019004e1014025c4031c09009e0328c37080230d200cc065004a047406280c10166019c013801900b6012c0618c2718463f440ef83a306fe0e340b68c2910e612c461286f12016178c4568bec8187009c00c80c30bb60e8a061c403090a053c0614485818202cc032855103be36b2061c40300ca030405980670746371c6d68cf910e63f440ef86eb1dea36ec1bf816d20163762025c04b0286030a0a7c8610745030e0df805b004a0314025811100ca030c5f68175074630d43ad84b1032103ce2a8819081870094032805b023a03141d18c35096212143758ef51852030c0328067184e009c00c83d30bce309412288768187009406283a30962218202dc0250186019406283a300b621cc612405b80ca00940618c35023a03142a386eb00963bd461480e308b6019c61385030222016c02381eb048a21f442480f3116221d2079c29107ba0f5c35c9225045e1b7c3b988291066005c3ee872301e6053c0cd84d68187031401283a300ca047402581110076100c061923d1b59030e375806500ce371c2a38027003221cc6dd824703d6030c6ec80db05221bc445e85e307a61884217844b0bda33e4117877902990e8e032875507fe100c6fa43838a9a12fa012c04b0272012c08e80250ec604dc42583a30b5a1bc408e83830049212e375851f022203040598493097e153c0ef83a2908f194478f4763804a047425886f1117a178c3a7c6eb0c551c56290858a89f314c40b244d5843617aa220c2f922a5030e061844088f705d40b78d04804b012c09c80250276012a220c88d0de100960628c21009604dc62b806718f2047408880c10166330c01281df03ca0e2465282fd21a2019c03286ef117a12ec45b83358d4e1abc19640258096044408e813718ae019c63c8065004e00640128547066a0e341c48c8d194a1bc417e85e309760f4c35386af1e42112c196904f09f2220a19ac547018a012c088811d026e315c661845b00ce31e406180c10166016c013801903ba05b4378888d117a178c646912907a60a440718f29085e112c26a8c03024201e40208fa6823b012c08e8335027204ec64c4335823a03140328c2b080a379a08ec04b018a019408e8c2b0806492a08ec04b022222cc06280c1016604e4423811d0986134464d85ab03ca21ec28f411d8096044408e886b0a8e1bc445e85e30a3a18aa08ec067009604e46388c97066a317c0f5811d004e006423d84410bb511ee02581111166076408888b110ba044c44f4441809604e4217884b01de044445980c5018202cc02d81df02da1544378844b08822fe464a80d7011e0e7c38a43358032009c2f383d30962009491f86f0823b012c09c80b3008201240238bf91922317c2589078818b012c0328069018a378c09c811c818b0314025811d027201a40328dfd081a37ea062c89d009604744268865007601a403286eb10e61d3c09c80731bf6375c6dc83351bda11ec67a885f018a05ec0788da088f7019403480670272371401d80b300b601e4136847b02da044c82291a71bfe1db422e91a888f707ac1489003114a0dfc3998775210608b2062c06500d2019c6e282911bf602cc02d801910be05ec0628da10ec61d8403d819f0f2e02bc23d8459059237e413084430141217e06080b30032077c04f85ad10c10316032806900ce371414880c50186016c012816d02f6368403d819f215605646e885212416097c6fc826104f211647c6837f10bd0cd6032806900ce37144398db903d60a4437580c10166009c00c8389066a077417c816d045a1dcc39888a519ea217c2f188ad88960f4a452c26d01190cd61c48334913b047402581391139228617c8fd4913b01a403288db1bf5219643280c311192196088889d071a030c7f88fdb018a01a4013801910ca0f4c89a85df085a18e2432c865081a102c77d489d871a1bc406080b30aa2409242fd0511fa1213e378869b05c52136025811d109a04446d5484d8096050c08e44858b2a12123adc48510bd1d3e42780691d1e1b8e1238e6685cb0064835411d80d20194618804b19260474172813718a112162cd848481a705d4069447980fa07bc00b40d381a6023a172c06905ca32e40328c3101de1d6c65b8fd106fe) (q (ReplayFast.packedGroup 6 0x13a426e86b094a30d0c528526f893648fa92bd26f24ad49f61798034a4f70acc11e52798a9e399293bc1cb24e949069208fa6a4eb11f42d25273836e0de2938cb7506862bea937c24b048a31c2935c47d082149a636d849f05e61ac2914c54f1e2a00d408a84ba940f281c1a083491391281e91489ca93fb27f45034b5396a60d0c56952678aa62102932c6af0649498e6f78139194949662ac8557141d495e745923319092d1617a83a893fb0d044fe4ac395860d241a08ab095872d145614b47825644ba562cb4715894956367924aa49b040408186b0a4970bcc1925245835e1642921c1ad06f149060d7818aa47f151429a523b83ca062291cc10709f948de0f78c06a463128c29b522b8ac621024fdc34313f548a61a189eca4472b7423e8ad0a43f120c5cf8b8aa433192437848419082223a903c6492407152c3784df58c924342535c50d0a2a29aa6f8cdf5185e100c6f851ff89fa42f427b51f986760c8a8fbc3a507e938a662f8db7027a38a226bc6bf09ad47b603a8c6aa3c71f243e951d98172164a403c54f09751f7636b86b10b97172c40344d78fba3c6c248856309ae1bec08d9264a3a70f1c25f508180ae420252fc34914bd46be8e98828a35b01d462f4525882614928d4cfd9090d469e3d5872ea29f038c34582951f7d206e8a7881aa34301d41284eff815e1ebc2b34a37990e46142c549bf8d061892401c20f137d1f163e288028b43168437d49c5938a0d3c77f49c5938a28da8cec551215929f653e8af09eab153c7aa5197855e1d5a8c2c75708ee321a8c1c46f0b1545fe1a48e568fbf29741a78ab68a4f12442aa87df0a4d45861d883f8a2bb11fc21c514b8172164289ec0cb055e43942c5870aa263042409850eda1da167a3f9c7f30b3d449624e8dd0a23b0afc347511987723512887c49d0d6143ee15f888ca1db1fe441050e7a116438e028818e8d8f12442aa86c6a1b3435c53082c31381435e16082bf1405434e32b87048e1f1c3c3d683c0a117062c0c780e501411b062e09160823b1b0408e508585da1aec180508388de164283cc5891de541ae0978322a0a312042418ac6a09f1454565504d88de11c46fc50478696287a72bce57144d40a6514834b1571409628885091591408e8118af50aaa2ba2811c5590aae2b7a351c47f0d453fd628f84b89fe3144c2868ae09fdb0a8c07382e29fcf11dc3f34fdb816202ec0f28e169fa3143428a8b969f9702e42c54fb38106434a58ac6bb0d722c527d8c0cb01720b8a7d3c18b031e03940f24f9f876e00d27b3c4770e0d3d86065858a973f120423e8b9e94fb0d3c53e4f558926146425c4f258cb21a32791c47507e13c860fd821a8fcb194479347df8fca1f7c3634d69892635a259bc557166d3c26108820f138135a628c8d688b9b1b642e686b09c833904518415180ea0542783c47d0b3d3c1674d8249192d29961a78a64937f08444df4f038ac62f1a77fc20d13bd3bf62a08495097244d477ac3a723e93b2e36b86b09d8b082c50a4ec38a82125475cc05700a612fa1dac64b07693a96327910e9377084410789ba957f2afc1a58a309d1f3a3c1a4834f14cd3a3e51b834b15890276072809c9cf31b3435849c5841e271273bc3531279395e1a58ab69c830d4c4a74e3f8b761adc7914e238db20ca2709c0e905be37fe06381dc9bf31b243824ded8cae1a7226ac3b323f10ed60198021076a0e9c26a4de3809e027a42bc6d50e11214e42983510686215a429c853068e225a6ecc4450de1237e1c286f511bd374636986b09b971b2c30b4dc78dae185a6e2cc3b06a23f9a6ddc347128536e60438f15097212ec1d38115006936ae0e2897c9b5303241bd4b378ab22f0a55acb37156936862a683cf2231367607f8118966f0d241a18b36984307646104b4586862d125a3c343168d365e1a48b3d86862cf25b9c34316e5364e55383411575363617682f68d3f1a7c36f4d81a03a1a726b9c347129135a636684f6994f1b4430b4841994e21026b3c1b1020a0592698c6eb189934be35e86590ded34ae6c08c109a53048c7b64d0f893e1ac25e4c56317913416071900699eb465c64c4cc78042088265fc4710d3932f606381e4996b3d7c3724cb386822aca658c2190bd5329e4168f52988706a4066489b8032226a4b3c9671885328e19b839299432abc1a38950990f1b243844c818352078a63dc1f7044125c662c8351068625c262ccaa9068e252a4b3c34906a20d0c4b3494d95560d1c4a64c4398860d341a0893e988725041a38a9e956b2ad41a08aa09877250c1a38aa09873037490c4c218a96359a001c2930005306602b9046982b067c7cf4c07833e3f2a5fec0d51f611e1603e878497df01e4901493581c6457248fc0612351244622e8f0492170a6487d490988be3d5241ec0dd1079241e07490d8829b010c0a6447980c211e2482c1a123fd240e23491ac9203035c84548ff854e468247ec1af235d095614c8254906f038441b483581be20d247dc461105d208e14d8822915b07fc456486580ae21923d0c4590f411d8e15287628eb706d43ad44f9836a13e2069c04101a523de1548ff091e706ac09748f1820a481a477c10521c52056068881491d71914892486b836a21aa062c5fd0189236e0da90e691af0aac79248d58be61c42469c2af0199233623984df21fd) (ReplayFast.packedGroup 6 0x19248524e0b810e02149084d7fa14e18f26a3c1391afd2ff601c8bfc882f105c6a34d079a0e382c0b98d509a1302fc05d90050a3a14642c54c7d82e634225fbc081010a2fd65fa8c7d17e6098c5fb4c7d84ca099c62e4c5b817e02f404380851cbd2fd65fa8c5b04da31f23cdc79b05ed4d6e019803105e90e862a683cd0742449a9acc085010e424a658c65307a232c29abc28926ab039c04f53538b8e085c893457d8afa40ca9a8c16d11253e9629887e6846307ac12382309e1326c410789229d8b275457b820d145929fe7848ec514fd3e567d28a108baf3e542eb534f852208ba449c0d7259e10cc449534d83ee4b5a9a5c585219924d60718934a693484c28053478a9a40c29a2c1a920354d0e049828aa683137c7a2533f86e204ba99ec325065206dc94491e7025d4cee18b812ca6731ac430b93379ef64cda73ecc69080a39f283fc01f20fd4cde158831504754cd633c88bca66715341e684b8a57f11dc95f53318cf237e2997c6d30b0e1c22996c47708de43d2995c49b2521226e115889a8beb017402f806318610b1e06d828f03da00f4131824b058e17d410941cd8b360732994c05d01b60a3c057532789ba3f5a447c557111d4c9635c85551ec54b662a792d8a42b0e7420d921507814056249912909723ace02a8f569c1f22c42a385171a03015425c4cff8b923aca3c9ccff1c1e3402389c7730eea1c4c3c99014a64703fc0818536a643153c25f52658cd643d267fc1751a012e260ba816f19fd2d0e353926496332e245a1835d1631235623488d4a63f034403b4d5d833203843a24d53a57a1c226a7c54d0981342e6858cd49a93339c6a781711ab9342e6a481711aa53406685816f1a01383e0b98e0ea31346243494a45a63e2a5c1058a44a63f083c1068a1e8f2b07343b48794a63b440c08c531ba636052409e8ddaa6374c7461451afa63605248d7531d827e323298dcc6b027e309298cc241047a0c4c7bd5317805e046298ac02d07a54c4e9268118a1f307ec87c531181ea0562987d1b704bd4c362379208a61714840b25309a36e3d927ffcfff058d4c1e36e862aa60b17f435853038bce1d3a97fc01d25fd4c065198a578686295a7c5c1b9026524d614a8f8b12691e1e0f682630f0d4bfe01883d2968b00cc0188b44a5fb04dc66d498b80fa0a3c1318f8c8f671ecc39c4983931626142ab8982a5f7257448e822b134d4be60fe82ab04754bde96982410212031c09652f58356062a952c10525494bce23683ad07f14bc688483e325df003c00a8faaa5db124c27d52eb88d6117c2cf52cd8c8a4b32974c46b0cd1440632782848def1094880465d8a7e15cc29b455d8cba157437b52e781fa04c2972c2b304814b8e0db8132a5c30adc349522d81b648b403b52df88b2122296ec6d30e0a15f496dc46f08594b6678a84b88acb15940574cbf997e19bc31c52d780ae3482441c29111054b560d48162a05f038c817433d81c60a6c22c807b0e7a3eec19e82589f3706b47cd473f80ba1cfa969cf7b047d4b46304858c915b22b41fc916100660c4c11f52cf88c20e7c1f0420584be081431c44f9820a13e283bc1a520ed4b362e1863aa59719b431d485d8a8221728d7c13d1b791c7e06d80768d7f1afc38f8fcc9177104c31c489b85de0c0207bd1af01ed006644d8019117546268c486e0a5931ab43528328a2d745ac03b52c78cda23aa309c61324f524d614a89349217067c4854eb38c863aca893c651224d053606a814ca4631514918513b8a8244ea92fc0fd11e515d62a38574890b0ecc242405b80be016a879c19921e51146123925e889f1144377844e9f6b17cc7da8024a58b0b5c16880cca57714fc95d52c38ffe1772342c6d10d0a1c1a33ac4311c99075e33a81d6a5834af4383870907260e4495fc2a923354af61b6836b01994aee2b985b2a57318ec46b8616a56f02040438452a56b44dc22652b382520ca291fc30f0d6148ee0418081016202ec91d400381aa000a2bdc545247e14ec2bd81b5019927861a189e0a56311f464b4cbd816e32f2957c1a91e394ab68c9869ca5573a4c1238c8ea54f12741db510f8db6443a94ec671254e1a72942c3411441494e4e6850f13a935566aa8c4d24a6304275ac3cb092e12fa759c66b0c75343e36b8d0e9cbb06b494281e49a373acc68d8e5c9a43021c94e4d1d9a3a3ad469082671cd13476955826304da3472955cd1304ca3982954c35b06b228e28f2d27d23c92cee1a18b3aa463058491851e589364792820d0410a714a8e06592a2a54f0a8c154863aa08f0d2482352a5836204ba7ccc0c71f314a8e05c82de9203011448052a19932361c09c8de6a53f06cc78e5103805e440a94ec3a700693f1e1d38cbf085929461a78a5096e30d147e34af395e60d0c5b85299a532357460e813d1a854a6e16c828aa5334a5c61b81431b5d4a5e09b813918ad4a5619b88dca527170c2f55291876610b2659c329064a06dc0974ac5958a0d24659528f8926147a8ecc0b523b14a36158823ca107420c29d528b88e60fca931c5c30c9623ac31f81f725050bfe17f8c4c82bf057c29b4d8ba4c6362a92bc6d924fa1ac28d6c20b235948ce92b8c5f2466394a7e8c5131fa14a26194928782121ac2942c0b7016a0de226cc4d909c207ea941c63f0ce2097a93ec2f124f94a0618486b0a4ff))))) (q (q (q (ReplayFast.packedGroup 6 0x184e5f58613199a031c0398ceb19b63ff418888c48c27031c9ec82f917d601cc09e807519d633447fe81a9035e07d48d9916d19d2184c2f68ce120ee134423387510f7e0f929ecc0c7047607d45f580731ffa33aa9eac0c720593ff6669824b213a3362504c1ab19a205245f5407380e61e966739187029206ac66840738f4a01cc66847a5818e04f46668cdb0f4a33541888241278a08ec30384dd1ef51e9606487a5027a333406c819300ba06dc66e82a10362333c03d87430fda06e467486f525d217b42f98ffd19c101ce3d2805d035606a40d781ad199a333c6748cdd00e6336c66a93d5141203746724a0985421bd403d819301921d1441387a9098613443338ce10bda0fda3d2c46b0f4a33a40dc91868f4b11a4235846519c233a49a08ce280e704f466881ad19ba06bc67486f519b6195c02f87a500e61c2c0388a08a7af13441f247a5835a337415081af19d21bd423581a9199e01ec0c980c7015e1d143d287a927aa199c2f68241237a0be44858cd6a7ab031c3448f3319b24f4e3458ce4a13b02d430190b1237a42729e8c00f19ae0f9c2f691bca79f4be403e8cd6a79b09bc17153cb85f208ea9e4c0dd0e7d4f1e47e80eaa2cf11d41fc452f836e04d2190c46f19d107fe062845b054a037420181ff278e00dc01e803f19a6337c0fa916683ff018c39287290f6a0f8c2f691bd047a090466b802f03fe0c6c19086b119ba4e540c981a7033e33a42978ccea78f100c06e845b00c60a949be92a5199e01ec9e185ed0c060f8c6758fb7278a0c6c66e82a1033e1ee29e2c23b005e04c29e1c2a5237609049c88cd2a06b03a481a53c188b20e7420d53bf89be23f29dec5ed112b33941558cd700fa0a9466c82b319d6017c14680e308be1a2c44a481399d61a2c22f80e30bda0a3406584c31026333402f81a3277233541558cd7236a4eee3f68662a773068c02f82fd24a21ee47d68775002208d2928c00b001a49429dbc2b1276b4dd466a481387da204a682c68b1a094ece7df8ceaa763461c5f553af999a0c6c66e5287820e4a1a9d6cce508b2116c22e845f19c633846748ceb075a13c479153ab81d24ea6668813d17d54e9e09e93a5825a33329d1c4c309a24e12877c1a50342066c6668ccf21de33429d0d3790c063c4a9cfc4f119d13cbe22e8f2ea73b17b434c8686a73705b40b1539983320a4c3fd539782c6333a9cac07d05321ee29c9c60125e54e46123938f99b60c4466a5165875245929c6c1b9025d4e2e66c824b01c60a5434591bd0592098c66b422f845e12329c4d17b17d64dec125803d26f94e1e1c38cdaa70b04d466653839e66336a9c0c1ad0bb54dfe1c68cdaa6fb037403b537b88062faa408c263048a0b223e3d37319aa07d407187c70fa220447db87ed08d2018c201848d045e17b48de91b319ae0ac48da8cdd0346333411f8d4b8622336a117c40308d2205c80483e51a96338c2ad822f19d11e3614d82570f1a198a9bbc63519d633a423582a305ce0b7c137937719a633540f5829f0d12198c4088775046a0be41988cdaa6f30c2c66d537785460b9c8de861d0676336a28dc07d0a354dd66729373a6922faa9b8c5f308d23edc3ba83e3002a00929a4c0e3053e0924954c40311a9473e22d8ce4a137038c6724fbf88be33927dac29100c23eac7df81e903de09847b28cd6913300040068898845f116c7da88110f8e3edc3e883e3205e0e6400a839b085e08bc66f4fb5852a1a2c22d8662845f0a54345845b261a14c46678c19033e06746698cdd199a3ed466a85f3048a198c84d822e9f6b0c6c7d7c47919b5352e1cd8cdf001e0e6414a868b01c6116c03187450e86401c3d4878b085e198c2f685f319aa3064669915f237a335a699c1b70266138c673840119c92dde381837c88f3064c23c8cd1209604140998ccf033e33741c4887b016e0dca23cc19511de333a035c4690be607bc03e829f00c23ed41f182490f6e1ef47db8cd91f26208c17c806b16ee1ee2035c0d900d6334423c80ed20952dde4778ccf032606540cf813319a23374074887a90270a8422f83f107e6130c27884e70bda33a467386f5034e199c48887af10251e567d7838503321e522ffc5ff239d24365bb890d195d2dde1fd83ff19852cfe2499348966b4d9c54fc34506962a7a3c9c7931a952c6658c8b7706ae2cd2533cb1906b60d645874a4989ca136c3584a47948e28ec524835d14cd291e9548a4706ae296a58bcb1706ba2cfa678c141028e05246994ced99da099c1318cf099db33b41328db4a6df13d4358536d803e027c141536b82564da636d84fa82bf15140af536786920d3c1a18a48a0c315442264de19bc232426c8d18b1b2136668308d99086a3392830c4370862338a7eec0dd20c24b7a2cec45b0b3a100424642139fba0d0c109536588624b7c9b1c7d30f92106a9b0c2f910454b7e21892dea6bf3f64244535da37a46ec144401380260f82586c1b50a56059a48ec35906b62c3248cc91d0396071448c491d9406070c48e52b78216058a765c9cb13762812440c43f0a524c3242ac4931d95214642a835110a121564408854a423021c0429090a15312042d24d498ca242a2440c353110111ee23d8d4890a30d3c42850a98a9a0f3495b50a7810202148545041817e02ec043808320813946728821aa14b099c1328d629cbf) (ReplayFast.packedGroup 6 0x1fb43e6882f19d610742368ce10be64dd466c86630d124e1c173441d820a333c03d8f9b08ae185466a80610e8a1f344178ce319d6115c03d8f9b00c21d143e687b91f6e1d0c3f688eb083a148c674847319c233942f9839f0cc60f8c23f841a883b115c018801d083e10741ce842f07a6337a417c45708ea11dc2388ce119d220bc67144f58c2a33540308105199e01ec7cd819f1222431c27a845708ea11dc238874519c233a467187cd105f148c41744f59222042408385ff1222431c0828ccf0c2a3354084810700624d0427a936f19c513d6018891109ea4c0c67090c7020a333c03d8f9b033e185466a8061020e04249a087450f9a0e7c0308073083e148497e86b10c6648da97ec6fd09e6164a27ac911218e0414667807b1f36067c30a8cd500c200c4083810926821d143e692fd0ec203b4674939119c6148c482833f19ae18cc358841f073e338427a9166a723333c9b7c0610c6a48de91b8cd6a6834d04674846708c633846719361a2ce18c49b75341a6064c168e78ce0a60713c48b352fd9222431c0828ccf033e185466a806100f604240838f9b006202bc97e8ce919ca116c22c8ce119c613c430592f2a5fb119c670860b2425244648890c7a64e3392488cceb020a333c0cf861519aa018403d8f9b200e13ac05787b90f5e3edc86384c3122233842f9890307ce00547d592e980ea2faa488c4c3020a333c0cf84f109ce33a467386f512223392863c105199e01ec7cd819f0c2a335403084eb0e861fb401890c719d24ba42f983f519c14ba637a8f9b25d1431e2758031218e33847c5861519aa17cc0308105199e01ec7cd819f0e863e4c17c8875046a335c0f5937519a6464c66c44eb820e0414235846908ca33a46708ce309d64bca803c073200e1b5c36c8132a00f042408385c90d6118566a590068c1b183430a86b0a37701cc09986d7260940b6017823ca00f00bc11d4f9b9f360a34017823b1f36401c67582a127a9401e7cd828d005e40b27cdccd5052233640398029051a3e6c5f5829d19ba008c47f8cd1019a0a5c66b829f19d600bc7b282d706e6447c1798ffb02123ff27cdccd5052e335c1488cd9053a337414f8ceb051a01cc803837d1f360de41798cd1070e18cc944831f25fa3332803c29f0cfe33aa7fdc6ff0c661ac23aac7050d4a18e20a7c28d08ba154c0398755061a3e446678133020e127c26184e709d233843588403029e338c29192cf0f761ebc2b68d5d8de60df20a7c30d051a357466c8387029e18c419ccdf90671357614a828f19d6301e31a8cd69413069c23c830d19b91e96039812e8e3f04bc6664201840207f401983f308da190238bc19b1e5d15be22f82a10f710d7e66e81a7033233a466880e919ba068c666819f199e04140cc8cd100e60e3409781e50ade3c7214dc2490e3d07fe1cd845b00c60f8c09e87bf19b6333427181ff1f164a9466a830d199e0a7c66e807b1ab9004e00981a7033633746689387054e01cc2ed401388064c9c2348063053601f405787fb0e8a3d2c39287bf06be1c5c2f98cd5237622dc66982f9007a01dc9e18ccd09a2004c83b471780fa0a6c234835f00c64c9c3a18f930e8a1efc20180730e2e4f5c1f28ccd09864f0c66a936102650d7e03193270e8a1efc20180730bda1c5c9eb83e5199a130c097813305e604249c886c11166334a12cc2a505c6098432b80c508b60f54237873b19c640243db87bd1f761f243f687a50c0e282466b829b11f620f4334825906be055466e8ccf10d64ce2504c2a504c211bc67190090f6e3eec3d2827326591e968de823d19ae07a412bc29b04ad1cee2f6873b19aa0a9445b82e705c64d743298623065e336a39dcbeb0bda116c993806300e617cc6758477055241d466e873b203e033466b808303de301c667473b80ca333466d88f70c2304f4668407397d618446728a0919c203242048cdf0b1a18040398cea8c233394308845919c611746748a0919c21cec9a08ce68e773394308845d19d206e466681af027e3342308cbeb27b63344308807b199e06c47fe46118c2233549818a0919c201cc675860119ca4c9c803861119aa064c39d824919b2336c3d286991ff54f6e6729327200e184466a8193035206b45f58ccf19ba01ec14e873b0492336c0398cd911ee33aa993c0dd17d5401e5f585ed14123384672861119aa01840c980c9264e0fcc89b8399074a338c66f807f231600fc3d287b9200e1ec434483c119b6174c3a753278c223354981c29d264e3372504c61119aa4f6c66681b719ba0a740c981b1199e01ec67281ab19a203840dc8ce900c22fac2018f2f0d12116c3dc8fb714124c0c2f993df19d54c0e38883e3048e0e6c6698cdb2606337a9efcce527b633340d58cd101c206c4667807b0326184466a8061036e337414e81b919d22fac2018f2f0d12032406385ed0d0e321c31453dd87f6428a504cce727b6282466653dba752339422d861119aa06a40d781ad17d6333c6748cdd01ba134441353c599d6338c1d68778a64f06b40db8ffd19a1184e31a8ce28c232fac30980c700e61e946758cdb062209049e28611264d4f6622e8ce4a7ab4de466e516d8c1208f2309c61319d601cc5f54613a7aa184c84ecbeb1ffb04f4666461383ea07f466b861319a206a40d68ccf19ba0cfc84e8cd719a6336414182631371)) (q (ReplayFast.packedGroup 6 0x33540128ccd0462338415a82af19ba335c17e91cf0465030e0308cd50462338420e80c300c233540128ccd054e337417e90c703e1030e863823119c2018466a80c3083b4dd466c40c3804a33340308cd503e2336c17e8cdd018601cc85c4361a012338a0f8c23119c211a40128ccd033a3e6c03d805f0e8a1efc3a18f9300c233542f981579eba08d400a92e907c5030e1188ce108d2018466a85f3004a054c666819d00f6017c7cd80ed05f20bcc087848f218e1d0c3a28fad1eba3e4c3df84d326ea08d400a81eb03e20f8c3be91a080c300bc0ab80612136030c66c406182ae0654017836105560ac41528cd719ba3364030823286c3055c816419584624c120abc02f02ae0ac49bc823a82bb1c0c8ec4157a18e17f4018801d004600a4017815719b23f4c78a925682af009466685ed19ba180c67585fd02ba017c1188ce108d206747cd807b0e8606543f6802f0466335c0ab825f04c219a41188ce108d20094666819d00f6017c7cd835927a63ea20abc23119c20094666807b033a03b47cd8fad0992339c2688ce900be1d0c3d3873d0eba43cc1b0815719a20dfc0b69042846708c46708025199a01ec0ce80ed1f363eb42648ce709a233a402f87430f4e1cf43ae90ab067e41540b690f306fe410c6684195833a22520aec23119c233ac2348025199a067403d805f1f3603b4018802f05f2065466c909b04764be439e80cb19ae1d7419f815d0a422272118c025199a00c411881a5033a33a46678473083908c63068cd5004a33341188cdb05fa33745f5823307121842119c2331f3613d42f68beb004a333411882fd19ba185417c807306e5185615382ad19b2335c84d82490a351836304823289eb08cc30093b2846700c41f9823105f200946668031005e032c05c824319aa0bf466e8cdb07ea21ec9d44231804a33347cd80ed006213d422b847308da33a46718ce5034a01fc9938fad09860fd427a847319d200946668457034a339499380ed1f3611b4671807f1f5a131c67384c300be1d0c7c985ed17d604f466d8cd10c121bac66a851f10ea08cc11885ad0932335c1248cd3097e219466c44f599ca00c41f8860d19d213d45f5460da64e00c41f985ed07e2127c2618025199a3e6c07681a508ba3eb403d9251199e3354085860c8adb15b403b460b84920a6c2b6c005045913d601284df230d13ae3a68874883b042c0868f48832b0a9401793ca80e33eb4030c2f9047d00967cd80ed006204140838109199e01ec20e8195004a33ac15482b5055e0acc66c8cdd19ae335484d833f00c2401c0388ce1260633a49b08ce3120a118c7d0447983ca3342038c41d004a33ac1598cd5055233647cd8061213606540828ccf00f601c48e7873c80e310740128ceb056a04141578ccf19ba335c19f82b309e900960ca841d020a333c03d8109020e3e6c23c8cd9054a15b401280711e8e3382038ccd500c211a4863873c804b15b43b9841d08f233641528cd500c2041466782a319ae07bc0ca807b1f3613ac39e860b19c200940388bea8c1710740658ff88adb0414667841d08f233641538cdd0546335c19f82a509eb33540f78f9b1f76096a23cc47919aa336c0838109005e0c448dd823e88f342dc84d847919d211ac0ca8061020a333c03d8f9b0f723edc3a18f9300e613d467085f3004a3d7400a82f907ce130c09944f5883a032c084810700623d2223ccfbf21362fac0ca8061020a333c03d8f9b0f721074065803100e613d467085f326e23d7420282f920de339a0cac41d019602dc0828ccf0212041c0188023005206840ca819f19d2334466e8f4111fe0ac46758beb19b2335423c8ce12692339223cc4f11e8e0fe220ec105199e00c420e860b19c211e40d08ce909eb13c41f844798052008c039841d019a2354668917b0ada33ac81a8cd90d16117c23c80cf09ea337430a8cd5020a333c03d89111f6923562b68ceb1f7e04146678195122215b46758029004601cc20e80cd019e185466a806100f63e6c3a187ed11aa19a2488c60b19c21074018909891ab04146678195083a182c67080310de6426430a8cd5020a333c03d8f9b0052008c039841d019a033c23c84f5201e3372305c56d19d611e4014802300e6107406680cf09ea337430a8cd500c20414667807b1f3617cc234860b19a206543a18f5d0fda0be46ae86688c17033c8bd937b11aa2faa2b6c4790052008c039841d019a033c27a8cdd0c2a33540308105199e01ec08481071f3600c42b692f119c6182c48893410d6218cc1be8cd705f204a40f78f8f0ee61dd47dd87c90f72096c0aa92fc922301cc27a891119b9182e0398107021213d466e92f119c615b42f6860b1a663382978c63112221ac2699c4790052008c039841d019a033c27a8cdd0c2a33540828ccf1f3611849b78ce91a660654668917b26f61c445f54d3380f63d7497882f91a654dbe03d81a1201f403c7ae456d8052008c039841d019a033c27a8cdd0c2a33540308105199e01ec08481071f3600c437986ff0e061ac467481a10c62338c2318523015e1d143d787cd0ada130c97ec5c9083e459c1cf8ce0a46f336485bc24917d5244637f831f06f911e630a8cd509ea33745f5824919b642dc66c441da18e13d466e841d19b60c3423c441d88ae02e427a8cdd0c2a33540308105199e01ec7cd87430e8a) (ReplayFast.packedGroup 6 0x1fc031932708ae07d40fe8cd319ae0a3c30687430f16457a306d0ef034a069c9d744f589ea11d4100c20122d913d6275807323dd13ae45b84d381d2107666883e799b60f7e1888ffc86f700f4067814900ee334412580e919b10ce601191871f22336a11ac291004601cc39487750c16461c118c2f9025908961d2909b091a1a2c3bc8cea83e30924148909b00ba17b444c87fb08be18046754195914a0c448c3415780fe338a061c12f025a1374274928080e30acc30191ee80db0e943bc4061804601cc84f40258c920a2a011c23119c2473c6728023032a3342011c22502ae33ac0f880c319d2431c036807119aa08c46708025199a017c7cd802300524afc9bd8beb19b241f403087bd0f7e3e4c396811f0c1501861188ce100e233549bd80290046055c67580c319d24afc66c822517d6220c2f68025199a3e6c02f806d218e07c483e81a319ba41d434a847700c2333c01892cf07c2338c1cd8531085a337c21f86f0844b055c675807119aa030c67480230052065466892bf246d055e0128ccd2752055c1128cd919ca01b40128ccd00e233548638f9b046233842f993b919ba0e2c074937b05ce240c34493bb0f7908961188ce100e24ed20abc06d00e233541188ce1004a33347cd90c702ae33ac2f993b919ba0a9c9db8cd882af01b40388cd5004a33347cd80ed056a0abc66e8cd703460bf4815406da18e08c46708025199a132467384c300e233540618ce900c2333c011802900da065c0d18cd119ba16ac18e8beb19d6055c672934919b2466c1c5920c82af16ac05b80cb11fa1f9c1b58161190101b60128ccd024601b466e823119c2009466684c919ce130c0618ce9004600a4112823519d607c423b831d0e063d040ab939d01d501b61188ce1004a3334261807119aa017c7cd82fd046a33ac0f887b90e7a1ca43ba815707ba0f7c03682298ada2faa036c07119aa0094666805f01da08a400b806d17d5055e0128ccd1f36017c3dc87751f6e01c466a823102ae338211ac22500e233541188ce1004a333402f8f9b0be60ce43dc8fb70eea08d400a83e306c74dec6724339846233840388cd50be6195c0618ce900c2333c011802900e601f403f88a919ae338c2378531019a476431b8ca6844b01c466a80c319d20184667823119c201cc065822500fa01fc66b8ce3055e14c467585930c6e17cc65388a8844b089466c807119aa0094666805f1f361ee43ba833919d60abc66b90b71f1d0ce6118937519c108960388cd5046233840128ccd00be3e6c15482a319d6335c2f9807d044a21d2038c071004a333419c82b119ba068c9de4071818633a419c82ab19ae01f47cd82a519b2426c0128ccd00be0ac466e81a30e8a1f341f387430f4e032c076802f00e60dec668838500e2068c26185930de6048c1b143e780c2333c1188ce10a4214c447d8ce286f70ce41558cd700fa3e6c1528cd921360094666805f056233740d187450f9a032c0618ce900c2333c1188ce106f6130c2648ce70b5608cc3f38ce30a4223ea1bdc339054a336484d8025199a0ac466e81a30556335c03e8f9b01da00bc0384339867233941188ce1004a3334076802f17d6100c81685ed07ca1eec7a5823b05f247c49ea433999ca030c6748061199e08c46708025199a3e6c01784c30992339c0908beb027a33442d5823319c60ce441e431d88ee1c0c47e423388de3e92061c02f0186335411982b12796030c66a82330562009466681a5046233842688061199e04340858f9b01da00bc83b87510f7e431c7d6807d00fe003c66b8ce307ce17b41218637063a1ac219cc5ed047908ce66e823119c203b40128ccd046641dc3a887bf0e96030c66a81a509a2017c7cd90c71f5a4e549e842338186335417c8025199a0694017823f277a08ea061c025199a08cc17e80c319b908ce1188ce1046633ac2f98025199a06942688f9b01da431c9288fac8187030c66c823119c208cc67585f3083a154c03982f919b60e1c19c837a883b08c46708025199a03b415182a719ae337417e84eb20ed08ce0618cd9004a33340d2823119c213447cd80ed00e60aa486381f11f5a065417c82fd19a2463466e4195804a4272061cbeb2136009466681a5046233842688f9b0492030c2f98ceb032a07c603e807f0c26335a0cac025199a3e6c0d28cdb0462338426880ed1f5a04f48c382f905fa334466e83891fa9030e88492ef07cd018603080c319d600946668023005201cc15490c7032a4eac0664195818633ac0128ccd033a01ec1188ce100be3e6c22b847108ee1d146718ce919ca1efc1cf84d126f60f82030ccd921360094666819d1f3601ec02f82330e8a1fbc0308cd5032a336c17e8cdd05f207c40618ceb00e62ddc674837d046233840128ccd09a2067403986f30ad60dcc1c48cd10b363392119c025199a018466a819505fa337417c8cd903e2030c675823119c201cc2338b7719d106561188ce1239e33640ca8cdd2136030c6758025199a067403d823119c23e6c076802300523eb426184d1099233a467384771e821c0c9e3419583e2426c0618ceb00c233540128ccd033a01ec1188ce100be3e6c011802900e6065439e8743104e08cc3e487a7098613442648cd719d2339c41780cd0c6a338c1cf841f0a4247642c586f30b560d8c1c28cd083e3426c0618ceb00c2))) (q (q (ReplayFast.packedGroup 6 0xa543458201006e092c66987c70cc500de84d8beb0bb600dc003803f007a205c66f8cd30f7a179c0fa8797043e098416442018d16116c5f5840321361c9439687b50fb608ba062c07119c2004c15b8beb00e646cc669803d0496176c3958797271608f430691ee80e31824100860900e611d48f7401397d63364009807119aa0a9430484f480e3339466c801300d201cc129807108be11646758ce30552021c066407184ae094c0388cd7052e01f45f58cdb19ca4c9c66c801300d2085402e80730f721dd443a82f9018a33ac1548feb10b2033216fccdd04b30bf49d240c599b208540388cd7052e33949938beb00ba095c03e87b90eea21d43a1878b0e8a1ea40f780c5054e19a412d835d19b9095e0388cd703de336c66c8215015a0d7c15383871fd60b9c16f8ceb0d1209843c6425380e2335c0f7829717d6336c672932719b2004c10a805d0196115c239847519d233ac06281e39412069466640c580fa1d143a187a90f16198c12b868904c20b8a038cbeb00e2336c1238cd319ca4c9c66c801300d20174039901f00d60964432847308da11d4344838d070e337c6748ce319d6334466e840900fe0a7c0cc8f2e80e333949938cd9002601a410a807319b6031480f807108ae11cc236847519a633a46718ceb03d601fc910829f1f26094c7d540c599b633949938cd9002601a410a8beb00ba01cc66b807d052e216c3ba8f9303c60314066845708e61d0c6748253941247f466640c5810e031443c41e399ae01f49938beb00ba0aa41538ceb19ba0d7c2b740c58bf61804320407199ca3364009806917d601cc80f806b10ca11b43448cdf19c600fc2048fdc8027078c670821517d601cc67293270806116c0098ce320123edc3ea807119ae021480f901919aa031419086890d321224675918b053e1074432824719a503160328ccd17d6031441e829d0c6d03160cb81a308c901c6670821517d633940098ce320121ef47c980c500e2335414b887505ca20f40ffc2f91f5e3332038c2530026078c0398070818b094c0098ce319c233940f1807303fe3354038c0c500e219020ffc21517d640243db8fbb03de0a5c41e8feb19b633ac1af8257054e3fda009cce119ca116c5f58403264e078c10a805d004601cc043901919aa004c0ff832119ae0b9c7f58cdb054e33ac66e835f272a3edc3ba83e51046130c1b0c2f905fa4e12190c073099e407a0ffc1e300e6021c80c8cd519c208540ff8ceb055203340328ccd180e0b9622d8beb264e017466d838719ba0d7c17e93950eea21d20ffc45b17d64c9c02e802300e60a7c20e824719a6336c1c6838719a233740cc806b19ae4e543ba882305f24e9a035c2a32799004e0f18073010e406466a8ce519c22fac34c8ceb053e10741238cd300260b641728f6880271a646758ce50d361bc45f5829f083a091c669825919ae004c6748cdb08060854039888119be0e6c03591870b4e07fc23c4259854648d20f1cce1042a2fac06584570c2609647f582e719d6339434481e319c611bc674801326ee335a0f1cbeb08064c9c03990091f6e1f5424692df0b2a337c258854f19ce078c2ce8cd084b30f7c22b821517d6096466a937f19a20364672832119d611dc238836119d2338c7db807f123e18de9c38cdc86432fac14f841d048e334c66d826f070e335c1af8013107a0c8220ecbeb264e4aa21b0cbeb08e20d84672425987be0b64377935d0c0633ac67280cb17d60964674801319ae4be49c1841c87bf085406590b105c633ac5f58ce50d124a8c01180730c6e335466d838d19a20f7c9d3463797d6100c22b829f19b60e341c38cd119ba066441e8ce308de33a441b86f50fb21fb433346138196213c22b80cb17d60174011807304c21bc434d86f904e609f466b8cd300fa07b466d8f33070e33440c88cdd01b2066414c87430f1609549cb45db88064df2232c61319b9085667282151fd633ac31b8cd50be633842f6913719c6119403f8069053e2fac02e802300e64c9c39d82a3203e1be416f82e708e609bc3448ce919a61bc412381eb007a1d34673876f0f721dd411685db05f21dce9d38cd08edf066c66885ad24191d362068597217e4df239dd327042a3fac675863719aa17cc67085ed226e338c5f582d519be163406586f90c790b56232803f081236641ce921526ca174c84642158c6e33542f682150d121a6416a8ceb19ca0a7c2f98ce1264e01cc7df8beb00ba1d3489b847319c633a403f938719ba1bd40d387450f52199210ac63719aa17b410a90b105c633ac15185f319c2189489b9092842b18dc66a82d119ca09842f68beb0c5218942e9877319c217cc201873b19d60854669826f270e321c79684712125085612381eb007a4df410a876f0e551dce2f6862500e644dc3a6875108ea33aa3a8c65711d51d3603480cd005a0fca31bcce50bda46f466b80730e9a33ac15291ef0c6e33845f580c5002633a439d846f21211d36858864926b918de15284f517d518567bd823c8c270e2c668456da73e3332190c32119c508c601187a48453116c1fd905880c3338466a829100c64c9c22b802300e64dcc675847108ee338c674807f073e4dec03087430ff61ee47c987251f6e0f849d182f9045101860118073034a33340308beb259e1ef43df8f930e5a08c42b6460d99d611c4671847719d2) (ReplayFast.packedGroup 6 0x54666801317d602b48bd8610815b030c3da81fd002602dc8de916d0159030e5f58409002602e43e891bd19b6180c2fe86d9060e33ac358902f0a6610bc9484069802a33340d18013019e02dc5f5805d0ff61ee43928fb719ca00dc0348cd919be078c1258cd3241e46cc056cce10bda08a2034c015199a068c5f5805d0026033c3fd8725017202cc0588023006e33640758cdb060e0c4c0348cd300e34e249688ce080d307d48b240378026134c5f5400185f200546668cdd0346004c06780b917d604f4668917b01d23364124803700d2337c87f8ce108060654000800d21920a6a034c03f03c6102439f8725001a3e8c116403797d6004c00a8ccd027a33448c3822719ba068c067802300e6130c36d882727720cb466785ed0d5e058c78e8545006e137c8ee403797d6004c0748cd9049245ec00a8ccd019e33848978403032a14c40ab40158026033c5f5805d004601cc11884c3002a03a46728cd1006e1ed49d693a702920f9c66d8ce719aa0c342738cdd19c2066414e8403113d01862cd856a806f004c00a823117d600dc66a84eb0dae018467384dd1ef63f4c01b938e80c3004c5f5801501d2052466840378fa21c94009801501d233445f58037048e334c66d80610292339a030c013002a03a46688ce504622fac011807309ce138c37580c319c233a42f08403106e1a242e48622806f004c00a80e919a2339411884c317d6052467384e709c63384674845b033600dc14e8cdb029e337200ac231002a33842738ce717d601842068ce480c308c400a8ce109e233a42738ce717d633640308cd50026033c11a87d519ca11742cb8487091a08948c5868b2789005611884c300d21c943da836319b2018466a829117d6004c1248fa300463394075845b07c2005411682f9209501a60118073025a2fac66c806119aa092411884c30026033c05980b100460be436d806919d213b42718ce7080a0dec03b8cd3007e047c0fd916519bd01a61488beb0492004c2338037033633448bd937b0bb6182c00390cf0ef500de00980cf17d601746728403006d018601180731a9604b201bd07d0002176a009c06119c202b4009847300e233a2009c06119c22fac009803719aa092405681f1199a068c66e8073033a333c0418069034a33a47a08ceb19ca1a2c8b88cd702aa0a4484d81ef0e4a1cac7d1879710b60b2440885ed04c2334c7c283f883e3055411841ef82aa33940308ce117d6004c01b8cd50492078c87f8cde82ab01846708beb02aa33740f784e7067107be0308ce1015a33340d28ce909be4ec20aac0ad00c233840d181a70ad902b667280ad00c233840348013006e33541488beb0492426c011807303de335c0aa8cdf007e10240f1873f0e4a01fc0068fa319c608b423682f922e20b7a0aac06119c20e940f78cd7010a33940308ce100d2004c039815507e645c406683f119ba0abc409415599ca02b40308ce117d6004c01b8cd50492426c23a846d19d6338c345807f03e20fd42f681551f6a33720f8cbeb00ba004c84d803719aa0a440308ce108da338c124847319d246ac3c78ce508ea33ac34582cd06fe07bc66b8073098607c466e81ff0de6447a0ffc013006e3354148909b17d60174056806119c211b4671807f0e8a1ea4672847519d61a2c33241f1802600dc66a829121362fac02e80ad00c233842368ce300fe1d143f7824908e633a48d5878f19ca11d4675868b059a0dfc37a88350ad633442ca920c83df3394056806119c2004c01b8cd505222fac124909b00ba01cc03e81ef0a3646d43dc85ed0f161fb439481e319be0e9490983f319d6032c345893504b619941bf835920d233720f1c03f08124df20aac0ad002600dc66a829117d6092484d802300e63d7417c8258823f008c039812d0612336a056cbeb02aa461c08f806119c2233426f8cdf19ca2fac01f80ad00c23384009803719aa092422c840926fa338c39281f125e505560308ce1004601cc09784f1023f4f6467440c585f2008c039811f2749019601180730986048438f406199ca0f54009803719aa0a445f58249213601cc9a480610806116c67587110bda031466b8085055e03340328ccd02aa21240cac05d0f721cfc83e8775000a048c11641558346078c66e40c5806e33545f5801304920a4422d909b08061c442f6934919d60f54030802303de031466e82b5032a078c66690c30106021c6678ce303420e7c6748ff3046a1e243e5825b02aa107a0f1c02300e606740d28197199e33a466890750d2a1bc40be852b02c9065601b8cd503de01f422d8beb0806004c14882492136017401180730f7241f43ba84c3045a048c38f40c5806e33540f7807d08b62fac20180130522092484d805d004601cc06287b920fa1dd426183610459031622d8beb0806004c01b8cd505220924011807303463334062822d0ef63e8c392829b000e04bc26190ce818b068c0ff40378026426c5f58037051a0acc1558ceb19ae339422f868b03c6338420180c519a61f1c0ca85ed0cc506565f58013213600dc15982ab19ae33940f18ce10806031466982b719b6065437586270c52192c34e41e399ca00dc1598ceb0196004c84d8beb25a2182466f913705aa338a062c03d049601dc3928fc922bd00de01b8ce480e3078c66d403780262fac0388ce108b603142f6860319d6)) (q (ReplayFast.packedGroup 6 0x124c707405b87f6016a3c7c0531eb515ee24d857a8f1b0bcc944477d8c864a0a3bdc45f229d1dd61b5913c8ee7153c6dc476f82764a5a3b2c6432539173617885cc8eb30e941d784be8eab2e545d08559173911d631c863f08ea234a3a6c0e521f911b62368f4509b63d220abc53102ad1d1e0298f708e87046402a913a8e7701441d3844307a517be06a85ee8deb1a9c43e45f1834e1bd445343fd8be22434202840107fa32b22f8c5f10e76102c2038cb68e773bec2068ca88e3f23647734713822e04542e5471185620902387c513196a3de234fc50f1e0e1fd43fb87ff105a1a7c8ed470d8f8a3c421d1c51907463df237cc64f21a116fe2dd85bf0e1d1b160ea83968d7f1b1444d46978ce622f2177c12305dd1a562c090cc89a71964269424f8456093a334c6eb192d053e0d7814e85df0d7417786be8ccb1bac6f24663865e448a31bc51d0975188e28e812f01fa042443946138a963daa308c075082118360f783d28c174b841cb45a78a8e14742d7459d8eb21f822bfce3d1bd604f464e457782164b52021c24503d609b406a80430e2515ae2c1856b0a7214d40d986a70e1915b606685810cfe14cc2b5c6ef0ea914ce86d85388a5715fc0af451b8416083457e44f78cf243d4320864911ad13d636a8325267e0ca2275c63f0c720abc34344d390361a32267c54d09710b961728ced19dd11e607481e488cb4d6c1d8446389fa03f48ff4457944a0d0c5254441864e0ca41588614884338bc6e1813d18e10eae2f1862486730ce438443a3892644a425c805507a600c41d583a509ee13f40dc812d0746479a20fc645252510761a18a5887f301141df87b3011d0f9e1a189f887bf2d441a18ad087ab045c25a8f9e86f71a5c378436389c63e2a0ebd2bd265e075a1b0c60325c90d7e36885770d061c1219cc39307224afc383432182c605a40da8534862732b42198caa85fb471c6f942e5811233b46d9826d1b990b7e04482651a350b561d883f0859b02dc6ff42c981ca028a159c66d11790aae82e8708854b4b9c7f7932f02590a6e19f8786852f118c8ba42778bb6116c45a425b80a6013c0c742598c9e23e20b2c0ff02c9095e07f81a902c9094e072809f809a027a11ad21f173e2ec2119c63f051211c490542318c8e222a117c425216908b66428ec108123af2113c227045a312c1238e2c845b092c1228c48844f389c62382491c490896240868c843f1ffc3cc91e10bb108563368706840319c485041ff879e0e0a0fec5470b6d07c61b490c083df00c4010811883c7021c23791988333077c0748390832b37946c28139192d05ae5e2855917ad055e0da918282ab4a840aa8d39028e30aa0aac141027630420a7cf4f0b21047e35386af064d031693d863a818706c40b540b385b20e42056c6530bd501ce1a7806880e3153c7fa406f8ca64342034c345155101960dd8590806f00d478a83c72641008e35686a50649005622e81a70ff5004e15a919e800f117406b84330a4605643b287610f9a1cd420c8007011d004607090c4801b0144690400b8d0e11c431f40058842191c87a4001802a33345f586110002004c0748cd9052633741478cd7052a33ac14893a119a9000600091cf19c2339422f8459278900060028cd5000200546668beb027a336c668830b20ad001600a8ccd000a334c0f5800b00221c947d1822d19b6000400980cf17d6017409e80c519a21fec1c4800c8023001466981eb17d600f40058001002a333400980cf017201dc09e8cdb19a245ec07481e30bb6336466f8ce1002243fc2c684c30bda489482d9250800b002c00a8ccd002602cc5f58023027a33448bd80370e4a078c66f80050ef61dd47c987bf00ca01f403f8cd7269a338a032cbeb00260054666813d19a245ec0f18cdf230e033c02e87b923fa019467488cd19c2100c83d85da800b002c0098015199a2fac09e8cd122f600dc39281e319be015c002800119b60e248c388a1045900165f581e319be004c05980b1004607a400280350bb60e94670403780022fac00a8ccd19b604f466883890016004c067805d00463e8c00687fb018a06741168f8f199e07a466b91a31eca05f413b86f0801b01f403d800d19ae333c220822c8023004c00a8ccd032e33448bd81a519d22fac204840d19be2334673400b802a33340098beb0492030a000c015199a004c5f580c300022fac005824b049201a466981f519a9002e00980cf17d6017400a8ccd19ba068c00587b90eea1d2c3fd8725000202e401b8cdf00e2335417e8f5d0c1602b467285ed00de00442ed91f119c2130c8364071800200546668cdd03462fac02e8013019e002c3fd8725006e337c05b802300e64e9c66888c500e2334a005c00119ba00546668013016e02cc011807d00fe003466b8ce30016334c0fb92d719be01a401b87251f4602b44628cd4815b0bf41164069802602dc5f582490476335201bc01317d6008c03981e322f61dca005c001002a333466e8beb0496002c66a82fd10d9002e9e7800199ba000466a8069015a337c011807d19ae07f403f8ce3002602cc96b8cd300f6333c00582f9002a333405c8beb006e3364075918700e21c943a391f1098643fc670907719d216ac1194071802602e403840ad802a33340098beb015a030e66c80e90c2102b6034807b199e01fc671807d19ae) (q (ReplayFast.packedGroup 6 0x37546f58db717be373a4dfc9bf1bf12fae364854f0de24c845f5819100a20f4c1748f0297d74c8497f8ecf0a3a153c7d986c90746075477d818f1e5a4abc2c08beb1be61a043ab4f2d8d9237e433f8d529df7073c364873b00a205ec29d83d31df628da788cf110e11221e4438df29e3315e43844ce599ca063a4dec9bd13993b3e2a791350976130424c849707a63b3c0288ce49e2b1c247f387069e231eec94f4f03872a3bee1b48b449daf12fc9478c0494970d0c5254ed58a9e12ec25c8117168a0f4a4dec21113793b3e62183d29a233bf43dd49ef9a2227ba762c0e705cd3ac69ad82d491b31aac35788d89c7b09b44de495986a225624c2c3511309075e3d481d6973f0d444c0492b92560d441a98a249257250c1a7892a8147039c051401980322e7a5f5c01917d538b600c92c08943006425048a1803222823a3c0190e8d244600c8910928f00644a34475803211d2389c0190e250ce600c833887ab00641ea41e38032078a2e5c0190b951f7600c87dc8403006410041d78032075a006c0190019389e00c92d6802700640094037803200da712c01924ad383e00c91169aa700646a94e0180324b626ffc019258937ce00c92bc9b9b006495f457b803215ea690c0191a41370600c91e49b7700649144db9803249f23b9c0190ee5212e00c884a9b67006480f4d818032466a6b7c01922e123fe00c88fe95a7006480e4989803244120e8c01903a115ae00c8f68819b00640664035803200d2214c0191e290ab64c4835115a508be2e79124840b0064326866d2166109421482050ad63602102c64d0cda10941178231040a1a9415682149ac73d1430b4d5d8a8a44e2214c019019602e4064842899db19b42b9890d19da40f435386d50f8a454c32e4d4b861a4b8a525c34f1495351e1978369117a1a641c84d3b8f4e189a69cc5c9257134ce2a890309a3b34346834d1186862732686c34506862892683ca4b069e2a82682c3431b7533f64b48cf786a22a82339c01923d63e040dd86730da2190c2e487a719fe4cb427f917125720b6c34e46c580320ce41b692c1258a1b1207cc6d101f12d265a48343158d2d365a68343159933be1e890f1097d33b629f85730d561a9429a8631121933ae2ef86b099d31ac4307c0190c1d24362b987048adb150c8184429885215b2482c90d1209339e33c91e899cb4abc0c84ce3878e133a670c38b27011a8e35186de99bf03f40974cdda50e04ba66dc5c90c92190446b8dca86270c4c5fd43bf87360efa464c8c9044a154c86945078a0e4c9266cce871992091c7584cd7989a326c2cd8c9699ab08ac08e4cd38c9218ea607cd6f181e091c6b14cd18a8244ca667cc27048a3092666c2272636052409f91af048a309a65fc2471b8132d65fa8d1d02820b92654c5210859329e0918dae9943194c9014c818a8e16ba2dfc679194d16f62de85be9897092c63c4c4380aa438a609c4951e3124e649c835114652d7e31c863f055e4c3a5a8cb5f169212045a84b5f88fa120c5af4c0786c64b8c6434c058a9e1302575c22b210929fe1b8932e83af075c95e90e4935b10cc40a499d94fe3b1220bcaeb082d05be0b7817302e2356a0b7c00102de34324cbc99d132e158c4d64beb8106310a575cd0702ea05bc67e4aa9a0462aa4575493588be24d25efc68b01c63f0206ac0d51a4e038c68f40d581aa035c7604bd784c634425e2c70506f914b6296846f252111a623483e48ccf117c14a868b0ccd2ec622c8433090e3f640484baf8a8e13025cfcf15097d242e26484c71d9d1e8e0cf890b067e1e8c3ae815a8943128c250803485fb471c17e8cf7086e38025cec04102e645da5cdc45f0d1612325ccc5b7035e16ba224c44921f9254e1a3834312a52e5628f8efc96ef19242e8825d0c752cd66a38c8e961b1fdc87b90dc95f701ec8094ae183664ada554cafb0ac62b8252ccf0317bd28262ab8555173527e69c6832c912b225479f492986a20d3c494497788be34124b6d0a50001251e93e923e923f06dc0d583931f31244638392bf0e11243e03e828f0f7124362618fd10a122e92230c46120424b3a482cfd1173214445e5484d90d6213458684ba920716ec8ed48fb86de1a1246cc2d50c2d235699986ab224d059e0b481671ace043401880c907e61402469c1b502cd22d614a92eb1f190546288815090cb1b4c1d2886507e522a62408692914f19e487a48a1a4fa00d42e891e6913f006c98a488381ae220a44ec4710859209e22c88269137304c0a08d3a913304fc6024379856a0de244ad28b117d19f633e90f485a70b4c34e429b81b60a6a441c4331105222e249913e910711647e2487d85ce0a0a220c6ad088121ee76a8ebb0d163b5a43cc30909f921d63568616853b0a7414c8e888afb19b42be486d99420d0c1a8897690cb16148be485b820e14ba427c3150e0d2126190853a906b20d45528347128d20d61a8834312d920be241847f175d13de2e484f6854b03f4152482d88ce4f5a411c07d2651206e22f902e9027190c65f4775818e1dd2001c19f00051186230890e902310c49e046378a8e18da3fbc45b27b91fd61388fec8fdb11cc9df47e784c22cd23f0c54d23a51f3616c91008f8f00e498f47c58c864b2a3dec64f25351eee2a0911484a70604129425782f2095a3d4c6d326951e9e32192648f4b) (ReplayFast.packedGroup 6 0x3ea605b80c703bd2e5e1f883fc9413077c06382e28eab2e5c3aa8a09174d3e6e01d8039000137ee20483ff1bf522e62418f9a911311cc87f471f8e3e22e44448c96979714442858bca83e707cc64b8401192507ce20281f29f4b19448324fa3a2aa46546fc4fa1a5c63e2c3844f879f0e3b7a5e0c47d178122e645c83fb19213e7e0658fc29f3743b43494f93881238d211cc23926793e3e0bb843c9f0f32641ff8ee89a6334c462b4b5b9c1e36e48f34b5796ae15545ad4f818daa24327afd1630b96389278bc18b15a90e8628792751ebe3c5a00cc3a1079a4d4c10c8018851302140408288967b0d0c59c4abb967a2aea7bcd0a715a64d0c0664a8b8ca2351251dd04714762a2a7b8c4831ddd3dae1248eba9ec70d443914efb80ea49aa76ac9bb1d9608345114e0d890629ba566c4831765161e2c38acc9b5704cc8ac92e725e925f64be81c31b562dfa701c3af09712e7606b8b9c9737038c5cd486590ca47da030c45d00c1073607081cc90b70c5c42d47e1892e1f821eac4a907a911b61d6846c80870a440214233846618ea685c05d22d51216018848487471b341d14977852a25da02dc0d700b509de201827685bf0adc16f4c7d81be4e62008c19b002101860cd80608f2b037c3ca40078342001a0e6c19b039928ee1a78a3a92fb25f40e589a4869b0d340e5894a91b31a9c46c444d9e8a11322f7c4af0d6103ce03c85ee812b02540794a5380620fb45294aaf868a0d3c5574585a1ca16146f94abf86ba2a92532ced514ca2afa5a0cefb16820d0c55e487382624b9c24c8872979348e4358493f9ed624941a2893e97130d447b1892692c70d444b14b37838a169252ccb3714b12c660dc81b70e11299e5338b1896f7342c5c48c7d1c192cb635b8b2c82d705ac2ab8bc892270d441a7891296e3380c489834f12292a265b89148947328e41a28343143d28e651c834f15112d8e5bd835716c52aae0188a53893a47fa517ca5315560d1451745f1a6ce1f9c9428a2288d711ac2f84f6b86a628861a38a209ed3244c1a889b49ec70d3c73b4b2d8d721aec5964f039e060a127a0ca551e813d8607282869393272489a4f4b8caa419252bca571e952c461a18b109e9728cc1a28aae927324e47a5835312a1294e1a1834f14a53d7607e938c9eb7031c7b04f59a59a424c33f842c8cef00d4707910e86df0dbc33b92049e670f2c7994f4b869e24e27a0ca31068a2ab252ac34f0686295252bc34f14ad3cfe06380b505c50f9e1f389da9e6717041e88dce9e5f170c9344f2d8376163a062d1bd018911ee952847a9407280c1a489d495732ae41a08aa49e332cec55c437983660de2781cde3050d0dc636a83711e313bee1a0834915553b561a48abe97ab0074050411f823e185252cca5917a914ae24d852a9d9f073c1c949c9892a150442480ff0a7526e64e48343069e26e24e4c9c9068a26d2725c80313a5390e05a914a9c2f339487391b9016a3c72701c34706a626e26fbc35113bd37ae24a86b09b9f10a471245918b2206d429d4dc58a9e1aac38984ba9b4f379409e8c9691171e944454d019a0212ea6d2c6b50aae3d8a6bcc7a50a2e222e1e9888a8a1b14342898bcc9ac70a4c00a447b81fa11ea692c0fd065134363c68cb29a0f12743ee4d05835a3e1c0ef4cfd8a2e222a67bc54f22712e5e3aa85570ac62e5a657cdc50a9e486468e409b9d9e026c4df4c7f9ac643d2629c91b06a22732627c3b11e9130ce97f8018947b0d3c51e418b986634340c58c330df23412619ccfd03161be46834b0986862c220c5c18b068e33da0c5c18b1a0a25a25f5c42909752f7e9918742821f043c0ff8034969306ac0994acd8b0a03320c5cd3303152ad60ea81cf0712461434280cc937f153c89a84bb0932339233ad1af0cea38ac0a08da48f0b082c1068acc8ceb46bc6234415871624420c5c62b0d922ad42a7818b022a10544df8f731daa125433a8785031919d655a862b0d9226fc309818b1ee63b5425784950a9e0e8c9738625082a045c37882e9072a0db4998852d0b1602e4050828113de2d245ef8675028204fc6298c4f0862315233ac675027a32bc6618431198119d672186751c952f7e5ef8beb185e30d42188c3297d705246d3824b1b492f7e7028df70862380a4dfcab50c56062c20a8e17022e0454364854f07461bc428e84a9137e06343a7839306d64a7c5ef81570e061604362930f0c1e19025efc6c91bf218b478849bf831618ac20a8117156a153c37882e9110f1bac1cb44158c561b242a78ab5074607640e784151ee63cec76a8389092a28da20ac415156a18ac364818b04a6073c0ea84b51a12221c716904d16920cf619e89bf086610c469149bf9db610dc692488787121d5c8c286810199105655a862b0a9e07546fc8c87243219fc443431386261054218843717fd0cf66938eed086a3b720c5c62b156a153c5f5849509320cf40c5878590d64a7c643433d956a18ac2a78beb093212546728ecf092e1aac28e8fb30d920e8c378837f03aa073c47992af146e0dac1c4838b1be641340ca89bf1eb21c0c2fa8bdf04c20a0413c878518fe0cf409c8d65049635f263fcdd51b6e092c6154bdf8142190400f825e8f0b17d41308097050209e401a81e917be1e1419ecc9d187a325463f8c85033a0cf23c2c0dd027235e43c28d7c97bf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe861a889a885bb3fac16e8a8f127a2a5454681c507411696351888c85bb3fac0e0896701461b7435d86e110561f3c2d282dd1fbe194c36e8fe715961e068c486a3856e182a2d2c1c112ce028c36e82dd0b49184620f84b12271169635d86e110621f0c7f581c10146194c36e8d45077216944a889431cf218422d2c5a50d761b8441987f90d462b748288b368d471b7405186531a8a0ee47f585a50d761b8441987f910561f3c3518ad115963e3c85446a38dba194c6a283b90dc220ac3e783a108fa3e3a305c28b0112446421e45a59fd6316216ec7cd05b24be40e3c337246507060e081c703af0d0c48b41c786a207067f580a304c2259c1bf925313aa218c43389cd122a271c4e786e50d7611f441987f924ea07040e381d713b60b6412c89d31b4a141c4ef892d13a1075e37288330ff211f444688b50d45028e7f5894b0f02028c3058feb125616947fa892712ce0b74325847d10a20d4447c8a8b1262075c6d2893a8b4b3fac3c080a312ce16944994781869e028a127c66d2599028e30580a31fd62dc41278a25145a249450f8a2708fa0e8449c8619146222dc11581771a31093e73b8feb0c162dc437288310f020adc49589390c320d4c4a78075049d24e67f68ad8926f143c54a460b9fd6252c305492d8c96107c33688eb0afa3f1a305c9391256182c493cfdd1259182e305893912ce2dc449f8ff50dca20a43cf8619074206fc1a88395124e24dc1aa8aea927f28844924939869e24fa305cb711fd6182c741894b12670d3c49c86dd126624ac24183371ddd3a0e4a58ad8959711fc8288aca95b31b94418893912561c8456c84830d263a0c1258cc28c173fac5b889671fda0d3c2d2cff51272140c37288330ff220c439086dd1256120c2d281bf066e182a7facfeb12670d444994fed8a061b9441987f9127224ac56c90510b4a43ec0e2892495b32be45168ad908fe43ea494c929127d3fae32291409fcf2be42878ad09fbf2b642878ac6929724ac2878fdf12660d3c4a54fdf86a60d445164fdd86a60d445134bbb974e11fc5dd4f939ef223aa405c66d1f251d46405822508261d427e5c60109fe23aa7c9c8eb0c8a1a749519208904b190c4124f91a55639aa3b2c02f0c761d9412f423384ba08ca07bc6b901ed22fe2fd88be93f31b544fc8856840f081c358487d810a020405880bd10f9081e10384289ef34d6478f4b97972e062a58bc66d162e42d2644c0b51f9531d63718c75048a322263fc5c918fd2a2e49989310a0e24ba1e4c3c91515096e12d908a9e3f1a0433f80cc9df34be46e44ef78c9e3de26e8c64323811a161b586848b171b443248679114e339c383846f06da162a24dc49b1ba12b3623f8acc9357151c4d58c809aaf19b46ab82149d5311c43824e79890611fc4c64da98c7e18e43409190864f1b54193938d0e11366691e924e9ac342f47c8870896af2d5c5ac4d57a15e1c122edc03d0bb52fd64b68d608403080431d4b178a521c124d5d1d9161525fe8028bf48bef16ec2fb491d8c8e3c7a1abc357123a2c5a0e1c1c312fe072c4d54bf58c1e37aa4bfc1c312fd0bf66ab831302720bf259cd13720be18e2121c0cb04852c4e23b859285cb0b9409c8bf496172e640ee85b68cfb0f742858ee882ab04c40aa435b8b9219f48c8863e86b30d641ae835b16710d665858359162512868e484a10a6d2ee66268ea91c692e0e0658da896eb127473c45d98fe21762599d20d11f90d5e5ba8b8306ae2cca343c0b701721a1a0b5c16b1b312e469ab828497032ee45c841c3838a070c5c04c5b8d56316c2144ca59df232942018ef69d530ffc71b4e319f2631323bec6430efa18e2424c0310a8210ac4244bd98c0618ea35ecfdf17b1134e35e84d29bbf108c85d4bdb8b9e1902295d0830a6d109e29584270af505ae0b58bdb0aaa2f4a6ccc16b17c5364623787049b1f192c2f54d3d810e020419e88e29717120c5934b358aae2e2a524cb351bbd222e28b8cfd074a222a50bd28b07e623b650b84fa91831b5c2e586168817102c7544417882e23b238dd261048e38c209bc5fb149102a638d8d3d015204dc4604d079a1e341c01a4d59a26e484c4754d3fa41213aa65bc46708ba32da69ec1391a7a34fa460c8c11835355e6cc8d911b1d34fe6ab83ff1ab134f60a1813d1a7a0ffc69f48558b9221527eacc0b048a303250bc0c90eed283650b847d0906283250bca1708fe282a7c3c4b90dde17aa766ce0522e630da5d2cc8d1da2100c7664b9197562e442408ba496f7489c1e948258cd634e22e3c64b0b8e17aa20bc417048e2dea0f9c1f310493a9e7a2919511d537ee97c83612599109e21380cc9be33f54638471b9be237ec38d4bcb854e0b8a38dc71b186124165e589049a4f133c6a4842897973f445e54c779d3a05046e1418383063e1a068d3c90e7e0344693440b9fba31dc2058ea69fbb10342038c729fb333fc9668626904b3ba44128c989fab3a5c2018e9a9f87002c31d4fc19e8a18044754e91855e097a72dcfd322de0e52625cc4b24b631ac1248e6898973a446258e5a9cff31ac74184031cfd3efe7438ed304963322754cea918f13ed673684031cdd3aa675484091d5d3e4e7c98e389f6710246934faf9ca6345c1338e889d573aac63b840118e93aae202840d1d553ab663c8ead08063aba7d5c60505a9) (ReplayFast.packedGroup 6 0x168262dd15525e60fd41d7853498b306fc93a4201a32208025f2c49517c922e62ab851111712f967618f20908b15642cf88451a5d07d60fa80c497b3172446b8bd8956f1b6455b4bdf8c8645025eac20f041a2892515c6791a71200e7258803041a28aa5e0c5fd2591047e367811f064525b6000896d04da35da5d8c1ef0eb10c9e01782f1064d2eae17992b2973f07bc3f04b818a9e045c621932096b717245af84ff1a712ce692a906a95ef4a942954ab18a3a3dca1b3c3671d9d0ede2e483ed08460f1c1db49038d561abc686470d87761c344814a35939a36ec1e78117098125e684483d30979254e4a98ab106a225e220ec41d146a0d14558441d869e1072575cfbd11c122562e7889495b32e045f28bc117552b2e289904e956f388c07e8cb2904b1e9c7a288249567174c76a49d5810a02041434097812e245a229c54d13aa0f1c211827508a52ab65568f291001191e32383c708464182556c0130be12a2e2148ce881c7078c7544013a68e004a06dc0e301b6325a4e4c74712ab00cc66348b58ba618aa009c0130ba64c1a006d07f25fe0032433c2091b1919ce43388b51e39004e40086dd0ba619cc40086dd0ba602244b591cb05b20ac44aa8f9f1d4a004c94a496b843a0222212c4251391253e4b5894e92cb0d444b24801a68e20024cac4950462448432b92669003174c40049378ab22652400c937100225d249bc94510032ab41a88ab3145a08245458f170776177440088310dc21b9435d893695172a2c5164aad945a082455b81c10d762ab255bc93d0d7628b41048aad955a1b82559ca2d04123d4c556c82b0ffe2a562ee83bb195d2a2e4ac821c94a317247124a2d8112259a510c55319cd277e4d2835115ed183625d8d010c1a12e2034ca5100d1109e01684268943151425049db879a349a4eac5cf1bbd273624b8ce2821f1f8408743d5822a0f52235c2a108d51c5e0708716930f0a9c670498599b643d24b0c54117be44d228dc51b260125262a790d104fe06340c880ff253d0ce619b8338811302244a4495583aa1c3a044c0a30112255436e86739aba19cc313495592c225224a6c955129925ee3368ea492c302243368ea51251255e1a881d68113255c6fa8961011225ae1a8834312f525864a489610df2255a4b4c34316b125864b08089014625547a988330ff220c43e1882b0f9e1ffc1a8834312e225ac207896892eb0d0c1a8896a92e7083c961496192b2255a4aac34306a225ca044c0891bea255a044c089129f25541a38ab2811302244a4c0a3260d02264ab86f901111c3e19b83968113256438789450c923d4c418872110561f3c4368971090208944548f250cae0adc1458089221a104c87a888f955a0d1c4a7470f92b2096416c86491ea620a478d89710e1e25246f6888e8e1f0d1c55385570e1d25164a2834715452566324914092af028c49fc9290a9e44e4983440f9206103a498c659239910e61a783451565103e2878f0708fa0eec2ab8559087246c4207487d8a1e3c1a158c337072108e636e8626846709041588390815b4d6c26a40a38dba028c1198931127e1704056861910fa32c41e58db90db2170419d82391e65252e38f8d3c928f401424a913b0b9a3cca49fc2330be124ee06b8bb0926324c436e92790c5124e61a08ab6917747348ae8657117524ce9ac841f1e5e2492498c23312cd24b60658f82924f1b8c63a8c6488831aac220492587a20f2c5ad49178a9e007408b8ce4916b2f54610486783b2152c8eb47879a0e00d435783ed0a011d96925938d0645184616383430f0d08ce0519359083e170c7f583cb07a236e48f38fd1083e0f2c9ac80a307a2170c32282331c4a12ac37842338dba18a43088feb01461b7420f86290566170c1e5935907a236e48f388b50c8a2ce42d2823305b21a6431c920901921d9443385891de63ba47778c9908061d52433c38d0a3e0464097929884671b7420f86290b4a028c15988b507a20f2c2e193590c8a245c145823310ce1d3462d8947119d245e36e841f0c52170c32288b51f8e18fc8de80a30b86107c1e5935907a236e48f38feb0dba147c62589b8916b107c1e5935901460f446dc84950d82150436e8e650c5108de11b8fc290cf0a2c431c74d072d21461b486d5067116fe2e18fcb0b7d1e0636e86288ea30d0c52746a394560d1455340a38b4a028a305c6452405169632290d080d301a451643a190621c8441587cf0ea10d4e1a8896085bb0d0c4ba41c786a6287a0e0c3510686255a051c6dd12ce028c16e87cd25f2070416c81c685bb0b747f585a50742182c28789588c170d444ae43a18b4a0b747f583a10c16143c5cf43a18d761b8441587cf0b4a028c32982dd1fd60e842878351130e120435143a18d761b8441587cf0ca60e84351847f13091a8e36e87808b4b169437288310f86028c32986dd1a8a0f445c892f907720b740e086a310c621445cf486386a22642428c4830822223412582491cb11a8e16e85a51fd6182e1a8898c8b4b1b9441587cf0146194c36e8d4507720b740e08feb0c16169435189588b4b1b745988b1f08fe1692305c6e510561f3c36e80a30ca635141dc82dd0382182c3518351130e12042d246a38dca20c43e18efa8c170b747f589851fd6028c16e86530dca20ac1d086bb0f9e182c15b847f2311182e36e860b08fe)) (q (ReplayFast.packedGroup 6 0x2e403c85b51b86017c0d287fb0e8a1f443f78487085e10dc2198e951d3213fc2908567098643fa2dace9b1d3e117409b80cf017202dc05885b51c5e40d46388e8b00ba00e44668e99075a237c57d8e1b11d201dc61c872d086e1f6c74a8b9b127701b475048e998e202c4919810511de4a9436d84e709de3a743a388e5828e35c246fc1371d36033c3e88487173610dc750806d1d29233663880391d163a6c22e8137016e10cc49d8c3904c2099456492328b6b01e474d8e9f08ba16d426188cd0022017463848cd826e3a6c06787d1090e10cc37bcf451d3116d674f819b00f23a6c22e8137019e16d43fd8eff0fa21484243842f08661bda2dac1bf026e239447484e70b6904de74d81371d3a103463846f789fe3a6209bcdf1017204dc30086f6826f37c405c88cd16ee3a542c683a521fe17b409b860509ce370c46f8e8b01d2108246fc05f1d3e3a8474d80cf016a02dc05882b70d162e1c68b805101ca36e47178bc5071e3a4c88588df08d52e1e74d8ea10d160a5474f845f019e01e49dd91fc96ef2d6c74d48cd9d3637c44668e9516b710246384b4b874e18d41e98e890bce457c7294b0b80da3a5a564d1911d112af61328a638c6a3a22528c4b51f2d285e210814309c63d746b845f398e238bc21081431ae2337c26184e70be63a5a4eec08f02da468a4d5ccdf1ae11bde6388e9b1be210242c68e94894738bc638842102861ddc6b8416182c2128c37b432b9b720caa298c55110dd13267578ed10492330a21ac4c918950e7629892da852f0e7421a8297234e023a4b6d1f707ea00c40988ecc85cb0b944b68bf490e3007c98b485190a221c462a840118ad21c620184051c9921467238c51081a3922407ceab1d591d2e29085888be7428c1f28ee30be63a523a4c1d501990f2636e83c90145199e2a783a287af124c28c86cd1eaa201c1e58a1708c50b36197885085832b241a18b4a82bb186c0c541258582294207ace7f1cfa10342008c648097186c30e8a6313ba07841668d5d0a3a2ebc35386ed0a8e17b424c8493092a2c2c4d585a70de6062c9c688db06620be407a8d41024a04e40258dfc824b21c46ca40f596b603d46618c350276306a07ac5f5019e2af403d817f174a30dc60e8cb901ea06740b9804108b61d2409283d70e96203c39e86670526332c0ae8ca48e9701040b9807b0e62005c81d8b9d03d239fc7138cc08e9306742fa87490e961cc4487808d2076320c13091911cfd05fe200817f182d2d6e0008bed18052af662284011881298e24b849307e211cc2d3920c94a32e1c50282bf14c527ee28591ec93bb153c24c849519c91e9e4f889dd24f2192c4b387a70c6a3a924f8d2791251080621680cb0172032410049dd8d3209bc96649bd825e370409649178a82399246bc9fb13b9131e65c84c718612206127866d0c964ab42e1903d0c9617ac44091388f4f336c467477381ca378a0f5c5e11165010e0f58043048a4d3a236cab31d962af41058a628857139c09844238a9e44d44038c050932385a1d9c9f10686273a199c603064508c65ea89bc801b003436c866b0f4e190c1188333076610ac37c8b5a866708c436c85c924221e9c2a786dd066617343588a5105e6045c68084bf1c4e022437c86d90cd633fc32188d7104a34e498484e723f10cce36c85c9242219ac24a849306662092118c5c9242219ac3d38cff0c8608c4211833311ae30f46d08a50866717245bb80971b9d003600985c90cd61e9c67f85d30dba4be455687730666003425a8917040611b45cac71f195d245e08b81150c8619ac67f92f9187a172490887a7006a0eb46e3914100e10036321866b19fe4be461e85d3155a1e9c2a784bf25fe41fc0068d21122e1e9c33585c919fe4be43218c3d0a9e12fc97f907f237e1b5c36e9141172930f6353849318fd1dce2a78efd09fe185c3538d01097241fc3b94a59992a326c2918c3c8d7b1af452c8bd099e319ac3134aeb95d634ba65fceb107e131d627684f303f530a637191e30f41309683f9168984710dc7988228921702dc05a8372846f18048ca40c5a37a08dc06246e388b210c441c425ba0ce096a35eca590d791316769890b1bba13146eb44c998521b8c611824518ea13246134c2398ca132461246e38dc6092c124926c981306b40d78c8688a3051c22881411a6d22660638da48edf4a6467888990ede0514611489999e222646044c299a7a13246da8cbf1851369605a82e6999b33346254579990e1d5c2bc8f1e9af704c4898801d006225e2641cd7b190604e46e94d41828e10340a08d409b170b541fe4c2d8196404244dcd8b1136051c09d8c2c998f0644663818e9aef11e40638d5c89ab13542164d5d81d20b9a6a6c429097935161538756991710046454d3d98ea399a5f6c13b17d9349e38892e50ead34966ad8c55027236b268cc05d00c6324a542c1ef023236e46924a71a2aa46543824a1b943611f423f8a829437383453849c38daa0da43b291de903f207c1cb49038d4e240a49bc351126d1d0623b874088cf3a5c2338e9e85830b0415e8a848583270c1608a1a9a071274953850108de163a0b7c16f1c2205bc6818d4c9a1b4a3493d8756833306641c949378aae24da683c65304320f446a24ce38d5632c42144ce183de485a66dcf611e05331e0d4847897571b6c5d545a18a0a) (ReplayFast.packedGroup 6 0x35c496781f90202389c74c400f801e31c20a6c0e518e238bc007c3e502c9002e0058e9d18e2003c68b80e5029238ba007cc7100163a740078e9b016a053474a8c77028e019c6b88e9709e2337a0a6c269016202e400780b7045238bc6c08c7100163a7474d80b518ee051c6b88cdf01fa13cc27884ed07521d1c0a68e9684d3003c74d842f086610dc74c8e95074e4c34638800b1d3a02c463b81471ae2015413480fd0c1d09a605a80b100aa03f44de422998e2002c0b2c1491d39043e0b28e1a8017106468b8e9b04d23a5c0078137017202d405b80b118e211a471785ab1b02002c0a682291d2a043c2f38e99031623f42c784c30a421182114c209016202e405b8e2f1b023a2c74d8039026e0e6c1ce87330e723edc3d887db0fee08a41e0881b0d8617dc3f89142873b02c405c80b71b023a2c40a826104ca2b220a6ce8b1ca6176c7f0814c821f0e9c2d580570bce12d40c584a707a623f43ad84e309b2043a005c0b10172003c05b82691d2e10642348e2f1b02345c74d842f086610dc74c8e95074e002c3948c190bb5002e217800f0832345c74d84331d3210dc74a83a7073a386c29680b1017202dc1348e9708d238bc6c08e8b08b6018c09b87d50016120424d88fd1ba20f7a24dc4e109c61ac46e18631033a2fbc750400b885e106468b8e9b001e10cc74c852d04d23a5c22d8137019e02dc2468b9b0d123a8431886350bfe18b435886fd001511a60df82ba8833003c07282ba87cb138c09e8dc2873f18d474c42bb9c5e285c6384269801e02e426f8fab22a9003e74d80b91d3e003c2cb8e9d01a63a5c134823707ee23647a3426989ca136c62740d3816a02dc05c8e9b1d3e166c71789891a2e31c401c80e91d1604dc0698e9904d210bc240843708d23a5475083a7052a0aec9168c1924650aee74d84371d2a3a2c130826d04ca394c744805710bd09a60698e99016a02dc05c8e9b0b3638bc4c48d1700f231c402e80e91d16117409b826904ca3a2431a8ea1052a1a2c4bb89090abe41c43ec4269816a02dc05c8e9b0b3638bc4c48d1718e200e402e80e91d16117409b80cf102a1ccc39c8fb70e521f6c3e385db09121a2415d8fc50ab61fdc1f28e950bda179c31240d39d36166c71780e91d1602d405b80b91312345c638845d026e0e7c21980d3135a1ccc3978fb70f564b3c2aa841881a73a6c2198137019e106c3e587ab0e521f443e382bf0911003e74f80d31d2e003c68b82691c5e03a403088cd1d31018663880e91d16018474d845d026e033c23484870fa61cc455e881488d303a4745807900c63a6c22e80cf017202d4058842f086e18d43188e951d120e9c904828f08d21e247dd878b0e521cf48fe85db0342370c02b8e1b020a26f2234c3a722be3064729426998e205de0308e9b08ba04dc067803908d21ccc3ea848708663a6431a8e8904d205dc0464469837e3a6c05a8fb7029210840a18e9d1ae2337c26187f700ff12d474a40619d36117409b80cf00c23a641cf843326c6121a030cea100fe3a2c63880e91c5e018c09b8e9b016a126c2b488370faa1f4423481e70cc201842108143098626aa2b4c07f1d1603a4717819b18e23a6c22e8137019e02e432d865f18463a5423487d50fd6121c2b4842f0be714849044469826e02d47db8469105a130c6e181431355126e6388e2f033601e474d845d026e033c05a87b91f6e05240a18e9d1ae212d42f9407f80f2018c74d845d026e033c05c80b5056e0a545cd87d50fa61f4439487310ff6005457d85db034a3a4c70d8c71119a370c01c8e99020a27742178437025a4a9474a831f265607ec713400f81a63a5c0318e9f026e3a6c07380e51d1638bc0078e9900fe126c75082950d161c5a24dce9918e23a6c74f863309363a52319c6e30fa61f24408449b9d3201fc0728e2f0336039c7458c7100c63a6c09b849b1d120a3c41e87170bda1a2434390930315126e0288e9901ca38bc0738e8b18e23a6c24d85db04ea217a2edcc712466176c729449b873e01fc0318e9b08ba04dc06780b50e4a1cb43da8c7d0fb640241f08e93091a17b426184d10d121a1c6e186ff0c663372008c6351d41003e0728e2f0336039c74580631d36117409b80cf0022121c5cd842f1d4218d4744828f121e003c7db849a801f039c7458063019e003c1cd873d1d2a3eec0288b4a893704dc74d80e71d162e6c750845d019e121c2178631091a1a240728e2f033631c405c80b507c2205c26184d10bda370c31a86871d121bcc41187af0ad21484948842d0d6200c436a81348023039471780631d36117409b80cf0faa1f447db849b00222bec00784211c360f843f7c4c32549126e07388df1d15034e74f849b18e2034c74c88df1d1603a471787ef028635c246fc295051e298c75047ef9c5e02d447440d39d36117405a87ef0fa61f2439888df1d16039c0748d171c5e31c421980d31ae223a60a484211d3a139c66f48df852a3a8474d806d10223a523f7c1371d36033c24384330862345c74a80e71d160a5449d449b9d363a7c22e81370b6a345c07380e518e23a2c3f78b9b09363a8474c806d0dc63a523f7cc7100ba38bc74d845d019e1f4457d81490842386c4788e9c893704dc74d80cf090e10bc27f81371d36033c2468b9b0d123a84300863125e6126c34345b59d363a7c22e8137019e))) (q (q (ReplayFast.packedGroup 6 0x6fc0a48e9d057600440a18d71084203f409784dd24fe01fc68b8081009a1f747078d690c4d01fe70d84671d2e05c407e807f025d024e0df81491d3a0aec23381431ae2108407e81b123e6345c9cd8e97254a01fe26184b5015e3a5485187b70e62240474d4011837e052474e82bb1d3e066c0a18d71084203f406c805d00161abc35486ad0022345c03c803901260be418b82f11d2612d474a80af01a23a5c23380e500fe386c04180c321d64a94937816d084e130c06987471d363ebc586407f80723a7c0cd80d902e20a5c03f8e9881cb031c1468cdd0f72130c7db90a280ff054c74980391d3e017403f80d300c33a2414e806081a701e412f863504c23a8404682a10ee1034627392a51c3605c414b86f6815f12d474a84091d35024e0088d17037e052474e82bb1d3e066c0a18d71084203f406c8fe311de4b9c2158e1b09863a5c233817114a201fe03f800f9c363a4c01c80791d3e017414b90a3001e3a62008c1bf02923a7415d8e9f0336050c6b8842101fa036402e8011012610ac25a8f97195d024e0d88e1b00f606dc74980c7009a020474f819b01fa0be41788db9025604641cc816d094212d402d8e89053a0cfc0308b650a463a641d68e9708ce3e5c38e4061867e01ec2b0833f00f6056c3d187610ac9016e74981bf04be098413882751d160e3c91983850f2a28042aa89fe8023013404086ad0d520aec21080fd0946337418b82f10656130c2738e9323e604641cc8e9708ce386c25a83d500f63e5c1f0800f9f6e4e543dc8e8905420042005c0b1016a002c35480611c5e016c68b8c71001e05b40a184a31ae20134542400f8016016c68b8c7101ce3a2c74d800f1d3e11740308e2f033602bc3b488231d12080c0a68107016e050c6b8804d04be024c08c40af80b6345c0a680e71d16003c74f80611c5e3a6c00580b5039a0e1474983170945016e0078e9f00c238bc74d859b08ba04dc06780af090e1f4c398805b011e00e4638405b81a235c40308e2f00b602d40b68171021d02be74d8437015e3a52068ce9b001e3a7c0308e2f0b36117409b80cf008205d40f38e95015e46a404740af80b63a6c05c842f0866482474c4061801602e405a80b7131203a468b8e8b02ae018439980b5016e02e44c48d1718e200e402d8e9b019e43744d680911d2a3a64217920880c302bc6b880b5016e02e44c48d1718e2003c74f800b026e3edc09c81471b863a7408388f304d2130c74b80d3259e0182057c0b5016e02e44c48d1718e200e402d800f1d3e002c35486af026e3a6c058810104ae386c0d080af01a207e43a383990442086c2e985e704c23a5421b90dd0f660f02068c0b5016e02e44c48d1700f231c401c80e91d163a6c0078e9f08ba04dc9198e530f8e03441368727052a0a3c3988ea11d1226b41cf40af81d23a2c05a80b70172262468b8c71026e3a6c02980552466394c74a87c704da3f8486e405b801e148442e805b02da002c05a92b680b73a6c0078e9f08ba002c09b80cf01ca345c03c81771c5e03a46388e8b00ba00e402d859701a63a7474b822904d2370c05793111c360e7418e808d1d26358c39740af8072017403c875f0ec21ca439a80af0f8e0ae4046431d98e2002c5708179027235c2134c10709ce23ca114c00f01a63a5c74f8e9b0b2e3a7400581a1034a069c70d8dc31d260c5c8ad405b82ee38bc07480e51a2e003c74f805b015616d44668e9700c3018474c405b819e3a6c09b800f1d3e11740728d1702ee38bc63880e91d1609a40f38e950016159c261805b1b86216c7498293045109a601c87eb0fd21ebc39487310fae1f1c04682bf0919016e0078e9f0172130c268805a83cf10dc8d4890082ef003c74f8e9b0b3606fc0728d17001602d463884210292041c0978e9d09ce05dc74b40e59d36003c74f845d0016033c05a80e701ca31c47458e2f00ba166c0cd814d04d23a4c1c28293039a1d9c0f38afb0ace1fbc70d4269820e4cea0a6c0e50841016e87f8e96801f016c007800b0d5a1aa405a8cdd0841016e007800b0d5a1aa405a8c7100b63a5466e8dc302ca31da02dc14d1c3602d405b80b91312345c74d843700f231c402e80b11b023a2c007800b0d5a1aa409b8cdd1b8631dc0ce89771d420c74749829300b6055e130826d04ca394c74481f904bd016e74d8437026e01e402e89771d42002c35480b50d5a33746e1803900b6220c74b93931d31053605a80b70172262468b8e9b086e02c46c08e8b18e2003c1ce88150e5e09a43d585ab1912055c290814c84d309a474e439d80161aa435780b704c20994230414d8f423a62007c00f1d2a3a6c63884691d2e0e742718e9d00ce053468b439d8986003c74a8e9b18e211a474b87f70f6e1cc401f839b04ee02e405a80b7016210844c48d811a2e48cc21b839c88d3137c2788c76801f3a6c007845f08b62c2c7504461a61e3a22007c00f1d3a138c20ccdc307cb31c40b2c139096a35c2007c00f0016140c638814918ee051c717831720a635c2007c0b9016e02c4749814d1a2e003c7178d8118e23a2c14981651d3a08a40cf8e1b04d3051c8708d70845331c401c8079001604dc067873f246607e48b441659d2602c405c80b7001e38bc6c08e8b0526053468b8c710072017403c84c3001604dc06784df09c63a5c6e181a30e8a1cfc09c87bf2466) (ReplayFast.packedGroup 6 0x31dc6384009802a3a5420c8007802e345c06b800f1c5e002c0d5800924be04cc09792a51ae20be4017802901da386c020801102e6016c74b806318e237c40a382c11d3a01b428f85470b563a7c00381a11d3201e418f8e9300ba018203cd24b0716063c0ee406d835604cc59c8623120d016e0078e2f0012497c6b88d17254a386c0b981ab025e03b400a8e9521be3d1474f80071d3100260078e2f035600243bb8d7100b6139c74e814718e1016e68b800f1c5e06ac00487771ae201044778e1b02e6005c09680290022130c06b8e9700c6016c74c8df11125016e0078e2f03561ddc6b8804111de386c0b9812d01da00bc005805b1d26067c60a8e8900bb0a8c069405b835604b401482a7071623fc5c186d301c5002668b80151d2a005c004805b02da35c402084c301ae01e40078e2f18e201740a38e9d09ce13742718e971be23a7c23388931d32021c1d3806d130e3a4c19581a7053a015c3fd8faf220d01b60b68d171ae2010436d800f1c5e06ac00582a31b6646dc238806d0716241c806924280db3a4c0d380d280b7003c71781ab1162406a004cbab0986003c7178017002a3a5468b805500fe016c0418085010e386c7448e9920e631c401c80d722f200243998ea11f6e01b474b8df1259d01fe638803900aa130c1d383a51d323a5c6f893511ead016e02a89870655005e00a8e951a2e003c7178c710072016c0b680171d3a31dc20681471ae2497c03f84c3090a0e9474c88931d2d01fe0078e2f00b6005474a8c71002e3a740a38d7118ee497c82986db01fa103468b80d700aa05b468b8c71007201fc1e984af085e023c39987290f8e48cc045d1cb1391005e00a8e95001e38bc0458dc30356005c6f88093874a09a427383f50266240c7a3401780b605b468b8c7100723a2c00b8e53246640ec7f0937c802f016c00a8e95002e3a641d380570bce08741e98c7b23a9005e02d816d1a2e005474a8c7100723a2c06b843308b245e400b87330d121a2c7db8ea10bce01b43128e970bda4022045c01507ca3a5203fce8b1a2e179c2f18e5324660a2c71e405b802a3a54638805b0d1201fc04581651b85022e0078e2f001606ac0ef85170c4604cc479862b0c5200bc0148f3280ff01fc638405b802a3a54638805b00ff3a7463b81471d6635c202dc00b002a3a54638800f1c5e016c03a923307be179c25a8d710272370c0d581df0b5a168c10e405b801e38bc00590451d3e117400a8e9518e201747458d1701ae01e402d8df100da3a8414a807f0b2a022c3bd80f307b60984729842f0bce4202045c1a1034a386c4788dc280ff077c0f0819306fe24d202dc03901ae4df448d872b0e5a1e5c3ed8489091a165404581e106fe0b3a00bc0d726be023a00acb5b1a2e10dc1dc800f1c5e005c00a898700b500560078e2f002231c402e843701ae01e44c38e9300fe098486e87390e621f6c41c84890b2a1a246bb80152036064c0d5873d1b8631dc14e813904e649246b8401585a2003c717826121ba1cbc7498011039e37fc00a829d054209cc75086f122a23734238817d1ae23a7c74c86911c35005674980d700f2003c717800b0ff600540d1819f1d3e370c70d846f020a4a942bd92ae80ff003c71789871d260044638805d086e035c03c800b00fe05b4480872f0e721eac3ed84890d120b8c79f828d0ff600540d1819f1d3e20446e18e1b1d320414696407f801e38bc4c38e93002231c402e843701ae01e40058e1300fe1f4c3e887db0f921cc44808093015e0b8c14687fb002a068c0cf8e9f1022370c70d84f91d3102be0e9801101ae01e42b580af1d420a843fd80150346067c74f8dc31c3615c46b340af9b9a0dec2d68c808127003c71789871d2631c402e807920364d140c981ab1e7e386c3a28c7702e60a846b88ea109660dea03fc839091216543448a0880b73a4c0418085010e386c744844f067e231a00bcc711a2e3a2c02d87b118e23a2c68b805b086e0ee400b8087089e238a02dc4370e661f2c3ea8815103609947508e890c6a4f0474c40179d1631c421b8045077201e40078e2f1f6e1ca43e392330496005c6b8805300b60efc74b807f24be13bc273921c80ff01746e18c7700fe25dc7508779046e0e6424e84e50782174c4e4407f834a048474f84df0581016e6b8805d006203b407e80ff1b86386c0ce89771d421de474b839b08b60f8c3fb83c10d8616f42ec85f6802f003c717814702723a746e180171d2e09a427388f3006204247a383f4802f0e6c3fb83c10986174c45988f28023117c22e8ea11b9a3a7a007cc71037e050c0a484211ae23a7407e8011001e139c215812f156e03241fb400f802206fc0a48e9d0576050c6b8842101fa036474b80931c3601fc00784b51d2a3e5c1cd8119009a345c0b883f9086e3a6a007c1b702da02ec74f819b01fa036425a8e951f2e003c09884f505f22d0c192815f0d66386c2338e9f037e12cc0c6816d036e3a4c0638e970336036402e82c10996018402d839b007e06dc74980c900f6066c06c805d03ee02bc1f180170e4e01dc9198271123d005e0fb8e5303d200cc1cd8e9300f606fc3b58017077e0f0c07d842f0baa10b48d288091d323a2c1c78b7c815f1edc7db876b0f720efc149842f234a3a2a007cf971d2a119c74b80fd09861374274800f1a2e0134674407f8126)) (q (ReplayFast.packedGroup 6 0x13042f486f0855715544d142a3854e1144151813b199d0aa66ed813919190a9e6078fd5049609246af42a388a24972150c601211e37e214ec0bf0b961d0214bc2a91a890a561158b24851f124c231428da1ae2702142ce2b188e051c6a842779f3a3094895427183422572108c505042109960b0848104d21244577854104ca486451842698a121fca132c2611e81097e05c80bf0cfe016a12dc2c3115103c62d680f084af170c7538b751ab108ce6618e05027205c2117c23b118a4db2114c05503de04648fa85df2499088e1dd91f51e0108462418844841b124c1db42018b9222520fcc54f146907de32a845283cf1a942204041892a212201dc03b008103ce08380f28033352400c41e581562c12002c67b0009078e36b878682cf234c0b341dd865e3df20e9c5e708921ef20e8c34302c907367d280a28393229478987cc827f0e243888c4918f2051409f8c0d1fde309a0b0c16100d106de7da8c5e834f19b41278e6511d610fc6e89193083d06963a388aa83430d1c0b2419f84fa43420cec64911f1066e2e1864524c60ed410041938b86191401083d119623d6420f91911b52032c216418d8da62cfc0bed35b045d05de0f184f70e81002e00581e082eb083c2ee8e1505ed05c66c286eb1b3505968a381619bea25c200cc54d0031057e3758c8482b7153443741598456055e0038153916e08ca03cd2e71a5101262b98ce700f24aea020c04100922fea03cc1530daa3e042b9837110d214fc33f8079222214ca0a9c15319da05642b98c8702ae18820acc1ad02a6056415a837282b3055c2b98df90c55055e0a985730a7e055c29c853503521a9c15541578ae6055c3858153121a1a9c32e91532599055e29f911082a7054c95d81d91251054e29f9218829b449c051413788e645f2090cb4523e9043e79d8389190d002646a86510fca0f342f084c121e20022084c9c3064e49ea081d2f9103a0a12080cb4925c60e5207fc02b0036394207dd1df12cd03ce184813081e316a464040eda546204a072c64b228103767b58c8e81af29144e389b7042227a2069c9c5143a2a1c1058afe81a31c8c4ce81c908d9030e0ed81d30d0a0d7c06640bb88fa2e2a057ca91153a158c54940ab90da02ac57e854f10de295a055c0bb002602bc57c80ab15ba144c372882b106220cc3ff87cf0f861fe4568887d081e154c8ef8b06817702ac56e80af15f22b0428986e510661fe493b83de815f151c5579219146502ae699886c814f12540b089951b42183a050c22b000d027e6b68d75048e307a03bcfb100ed027601580850036021c11186490c7d024e34d86f0811f23bc7c591310a6d01fe4e8820d145101ee2a4854b145901e60e88573121a0ad4384407785c637cc865406d84821b447eb4063a2ce4d6c8b040619aca35f41258c1080bb0e5c5e5839280b71614819402986862c3a00bc5910b11004686f913b1ea1003e0d781de800f001c74d400b8a9e3b5a004c119020612e2003cc7100120044003800f1c5e002c00b81df0b5a152474e809f11c9005e0088007001e38bc0d681ab00ba370c0f08139072243546b840098022002474b845b000e003c717800b0052165402e81dd002e31c46f880a700b6002c008800f1c5e00a402e81dd002e029c055837f000e002474b82610de2419c13f8e8b24663ffc2ed405d80123a5c0078e2f0356370c0d78e9f09a231c46f88c770a2e0b0200bc0290b2a00440048e9708b6001c0078e2f03a631c46f880dd002e016e7c482c9013a35c4217801d00a204e42438e951b861f541cd812f1f6e130c1f04017800e31c406e837f00123a5c22d806320ce1bc4729827904fe005a014c00f1c5e002c00881df0356370c0038c71027235c41298f3d1f1100460048e9708b6018c003800f1c5e002c0b6818102f606146b88e1b01e231c46f880dd0272051c6e18e9d035600440f2805d00523a541cd805b1d3e0184749806d07c2130c0998903097d01b603d87b71f6e1d743dc856f02b20a347508523131211c474c4061830a016c0d5803b0de2241c03084c309d2137413b9233009e1794833906280c304cc09789c324621d5202dc1ab1fe6138c1b181091386016a02ec00f1c5e002c0d581e50342067c74f8e931fe6138c1b183690212016e57b858880530dfc63880dd0de2014400590170896394c8dc82e904f2005e745923313163a22008c007001e38bc0c08d7118e2051c74e80dd02f6386c0c280091d2e116c031800b0b563a7c37881a100223a54028901708960ba405085db1d1609e4394890f1d110046003800f1c5e05ec70d81811ae231c40a38e9d0b563a7c0d085950272370c0d5803b001237c4078807b1d2e004400b8e990a4630a200bc00f1c5e001c0c286f118e203740c08d7102f6386c078816d00123a5c22d8063088e18bc12d8e89246630544c38e9280230e6c06e845b00ee1cfc61c8d0b0e5a0a3421888e70fb6262474c848d08e2196c7504009800e003c7178c71001200446b882531f12195400b804d1fd1005e63b8dd9002b3e2412984b32091004663880091d2a003c7178139028e370c74e81ab09ce09a44798031254a386c099890308123d1484b83f505823a6423986c11d3e14f40c58523174215646144009800e003c71780091ae204e40a38dc31d3a06ac04940098916094a003c0070012) (q (ReplayFast.packedGroup 6 0x1e62f680611ee618942f683d680c33dcc548822b0bda018457380791a4e2ba455f811c80f301847b98a91045617b431282c121a2178c20540619ee62a4411585ed0c3e0b045718075049a28a432781c918f24094901816080533dcc8e28f35005201e403081591521018603c802902aa3cd48e28f7300c2271c08189ee80c3023c30f80790052055479a8f73015e058430980f1043a01840508a8d148a27ea030c23f10e20182057cf351ee6054c047807900523cec7b980a105d224f412b81c6811f055c03c80291e7647147b9816b15222a7432c8a8d138e08440b0808f1a5e210c390911d12b2287a047c079238a3dcc5488f3b153a00a4546821102c20f744e38f35015e14fc62d808f00ea131a0b5cf73238a3cec79a8155005201e40b5815682b305644e8416b82d6040c57489d1157e3352081c123020505ae56a89ef19aa0d74550415780f200a479a8f7302d62a6a081c3dd0a1625b46fe92e71b2901e6081807900523dcc1f3815704562c42030c8a5116e0182081c1030dda1a9c79a8f3b238a3dcc30f8271060612f489d921b103207bc2c483f502a60b740f987548607040c37686a7227d09c608186ed0d4e47144f78cf50a16144489f8a1084870d3c4db41c186a2256a081c1c10c3e040c5a691c51e6a47dc7b98f3b0052090c12bc0f1016623742d1854f1a09090e10e867d142646b453b41c180f20f7c8e28f3523ee07ca0b5c15907cd040e03c81c11ee62c440e085d30dda1acc79d91c51ee6090c07880b305b2193c081816b2466015c4aa8b7a82d7278c4f5816b13cd090e7b991c503823cd48fb85d3043a035c07a8a3c838305541dc82ed005216ec2e980790dda1acc79d83510686175c47087fd100a3c6c3cf879d1b1a083c0e083550606090c5bc89c50df23c22121c3550dda1acc8e286fb099a27ca0e0c07907ce0e4405980930a9e244a03cc2431e6a471403c91f7038200a47b98153000e08ac33e89ee848701e48e28f35063907060e08079077200a412b824315d6154c64042439ee6095c309859506a2090c4af82698ca6450212bc1c100f200a48e28f7304ae178c58483510de2153c4ad821112b907060e080790052055479a8f3b238a3dcc8fb826904e20cac33e8bcc86573dcc8e28f3b02aa0704134827109061444777427185822e9c09185091bce4b9c6c3426980f21a2479c85e32281070679d91c51ee62cbc12b8b090a1600a48e28f3b1ee62cbc58483dd1e6a09a203cc6ed0d4e3cec7b98079038212e42a7896484d33a9c77441c180f23dcc58481c1005201e437686b30d4e47147b9913f099e12e489d854f16560dc459142578d123cda121c34f1712184c52141c180f200a41088f7306860704309816480f33dcc79a80290d12056403c862483433ca44dc418387ea0fdc019824280f33cd48e2818313dd00a679a91c5034209a401480791746060e753818280f3095c7b991c51e763cd40aa8079034209a4014861f04e21bb435286a716420b04195835d169d0cae7e6883f0f32219c7c342579e6a09a401486ed0d52095c0c1427197a62f8c5f48ba90a0a3dc2014c079069e01e41a180291e6a27da0b5c55911ba02cc4f781bf06aa1682014c0791e6a3dcc01481a100f2074403c8271041e055410f883f065614240d080791e6a3cec8e28bd314f2486419f8f6f02d6151418f433f86ba2d9a195ce71116605546c3805304d21bb4353921c84e309a40d086ed1e6a3cec8e28bdd179e2f9c2ac82711de644ec7a14271979e14245ee426984d201e479a8a5484d33cd40d081551e764714134827110dd09a63768f4b03421a9479a8f3b1ee609a490c86490a82153c69f88dd1a0a02ca16ec0071ce6091c64d42718a8212dc2c4816b1b1109a679a81a10c4a1be47a788dc84cb21bc30640f18b4603c446e41a18c2601e479a835105b901e61328f350dda1a9c31b8f73153206848e28acf00f22762132cf3502c206841328505159d099679a81a11ee62a6479d8b0304d22b6c13281610ab2471472092190a8241e2132c1610ab2153c1328b010b463d02134cf350a9a3cf46998e4083433cd48e28ae482ab1bb408886a7238a3dcc84484bd02aa068479a81110dda1a9c403888f02221bb435381a11e6a3cec31b91c5226a05ac8448807065609c408989a7131e26844d98481092209a2195c1a10dda04443538f35238a2b94403831f86a2266a0d0d1c51e6a044437686a7034212f418ed1f703e60b020d0c31d04e21bb408886a71e6a47147b98637211212f40a9800704560c7c0d081558c3e05520d0c3e7034208444f7431f84e23dcc79a8153000e08ac79d8df7063b3cd47b98153063e0c7413886ed02221a9c79a8f3b238a3dcc003822b0c6e44d497d858924b21424779431f8dda0444353880704e23cd479d8f7302b2248a0abcf351ee6055a138c33f02221bb43538f351ee6201c1a986ed0d4e04447b99135211218dc403833f06560c7c35991c504e2258c1b88b2304222c221b8c659090224dc41d433f86560c7c37681110d661a9c79a8f3b238a3dcc54c8a9b0cb218dc844913502c22a3c55491448657187c08886ed0d4e47147b99089097a055697f8154863f3cec7b98a9d12ca0c7637681110d4e201a174c61f233a2a3454b870d151d0b8e5d883f0857718ac313866b1fb10ae61058a76856b) (ReplayFast.packedGroup 6 0xe4023807d02461dbc6a181131e96274c4f780df02e633ec3a68ecc81bf048c6d1852703520584609863681b30d444e340d780722dc2047c03903ae2452037c04709863dcc0988b4902fe11ea01cc047007200f628589ee807316940d083b319ee01bc0d08029008e130c7b980391a9645649738131026636ac7c58101031200c491880c701921bbc64387f5085a35fa01cc0d700de05b40148f7306fe36bc01c83871bb6037c01e808f1b7a036461b90d104f218446e9408f86fe3dcc01480d7070e376c130816d103a372461b90d105220a0404740d999f6376c104900b1df20a0a01ec0d7007a0f9a01cc0d707ce00e401ec21d1b7a184c7028481133900e606b806f072a067c6de803904c236bc6f7816d186e0364868827f04e633ec6e9808d053207b4399872f0eda3f241094039986e00f401c8dbd04f633ea06bc047024601f204fc1230236035c930407d9ee6027a037c0290342011c2618f7306fe0e241c68b4903aa01bc03e8123013f27844e3407d84c205b46f78ddb052601f46de8c37229a023e5fe8cfa80fb0a4c0b6900319f606040bd902704f230dc6d1829b190501be2618b4902da08740378dbd1bde376c149900319f606140c091b9098101be0918243138d011e023806113a20d0c4f94061808e01844ab8f7300de199c30d83d680df011c0d04061808e0184037808f1ee6018409080f080df011c0d080618d9a3dcc4f7806103de0a3c096861d0c360f9c4eb811d02c2120c2888b711e96088c4e74061922a3dcc4f786cd1f3a22c44e7816108fa071428882331c9a01f4825404780c2011c0c1809f00dd040e1ef82bf144901be08188b102063dcc3658a530c3601bc249912b00ae25e2037c1031ee61b2c09d86ab0d5a17ec03791fe82773dcc3658151027605120a8c02902c2040c7b9860902aa13c40a880750a2233240ab8c570b36330a0a8c02902061b2c304815509de3dcc477816114a6186c30e83df12863e74895897920a24bfc028904b02dd040e7b986cb0c36187414788190c1217ec08e8c3b02c201d4288810302a6254208ec5fb0f4a4c4a081c029189649341c6811918ae1e940e28160813f060c023806102061b2c30d8b4d1ee6294c30e809f117e124c27d815102b201d49898055009a1e9426792db06262ef45d98acd02390566926874282a31b2c24984fd0c12186c014827702a9027e0a886cb0c362d347b9802914a6187480a85470a82027c8298fef054a0e5415b835113be26c44d788b9133d027e01490150a82151c2a684931ee623bc895897904ee41fc97f8051209642f46b08e5b082e027c4d889a50aae267a0a8c6cb0c363dcc0888f9d2256124c83f92ff23fe0bd47a341039ee6011c36581830c3601840818151041e05d4088828f1032087c300877f04a20adc0ac41758926294c7ce912b12f20ee497f80570bba47fc63488050c021e0c637868b04a10546081820f1ee61b2c529861b0c3a0f7c249815102223e748959135116225e402892ff00ae2fcc8ff8c6b18d213fc63381130a2210cc4c6415187be083c529821f0ea607046bc8175077626440a88bb68383124c7ce854d051e34042fd931282eb05d440c822918c505d613b8c0a8207083c7b980290d96294c30d810309263e74895827725fe0ee48ff83ef0c1217ec7a4815505d6055c0ba81430509040e14784930bf6493408c874300aa340426786ef0205060e030883482ab1dbc1c6815482ff04c4080801d26a904fe0a08db1049236d203ec10700df127c018801d00de44aa023c04700fa3dcc366828f155604fc0a2801d093e25e209fcf730d9a04fc0a2c49323fd04fe2e1813b893e2f2203ec0470d9a01847b9807d025b07bc1f9928b092623b203ec04722561b347b9858d019211cc03e812d25d901f624f84fb020e33ac457406f8d62177c4bc4047858201bc0308f7300ea07040e3822b02220b040148f73027e0514789823f114a090445b8183005e07a406381630262226c2fa813b197230dc1548c8318d631141ec80ef00fa098c023871904a904ee08882c1027605fc61a414598f2051409d8c491692309a0e3ca910226256a0e0c2c100ea01bc03080291ee6071c0f98871047e084411581c1152108461608c790a2205820f9c075183a14443748b2b0456303412092f703933ea43b741c7838e0b0403a8f7300de2a44115854712b228a4126911315c5071e160807500de01847b9835112b608ac176879b041e082c4cc8269125d05460e2815080df2b9418f806180c201bc30e81c715ca0d3c37c8a78838f01bc30f919d0ccd05ae6258145054d05666378c690d1631720abd04b020e343a0aac2a31895040e2e4860109fe18e2037c10300dd054e2418cc282073dcc08180f08243186c33341038c3634cc333407f86862d9a037c2c100de184c79386550ca2087403a80690a2231ac03cc07900fe2b8a03cc20f057101be30982c100ea05842888cc3090611f45d640618bda01e4312806f0c2601e42f686250fca040c160806100ea0d3c53a8a1b023b1444661410380f217b47b980f187ae189203cd19d011e01e2057c7791d4901e60578079004217b4019802d23ee3802057c0291ee64674160854f1cca168c1fe84230dd2048203cc5ed233a0b041fa854f1cca168c1fe91f50845018603c919d00c201e4047c61f0ccd))))) (q (q (q (ReplayFast.packedGroup 6 0xf206cc0bb00ce3dcc02384c30a9e36ac01c91f7086a434434d83aa807b29144ce8509007902ee05d806701af179486840bb843a37d40334077800600240338f73008e130c2a78dab00721d54554850b1a52132405d81d080cf018c001806700ae179c843406780c600a437480670bc201dc03ed24d200101de01486e900ce187c03185e10bca011c261800300123dcc670861b00ee258425e91310ede3d3c087842d09d5019e7b980470986000c004806319c201dc4b08819097a35ec357876f1e9e043c3b98067085a0b5417e87551b3e2b1c089898080cf3d3c6c5406381ae018c014807712c200240018039008e130c7b9807d098212f437786ab226217ac07881550ede4be4037838d19b63d8c1648d35022603647428e811d0e34540338e7a80fb035c20f807d008e130c7b992e7007201dc4b0806301e219d4079820f00121af466c850913bd03ce4388f731cb501f643881ef008e130c7b992e7001201f2078c009008e130c7b98161155214247048123127a071408d8e4e81b3130c4cb85590555035e7b980290006036407880470986040407986e901ad040600181ef096e37a48fa40f38072055401440f1916e3f4c30d907e81b300a400480031ee603c406c86e901e6186c114907f039208ea079cf7300124b4c12084af039101be304806e81b303c40048039008e3dcc06c8ccc81e3011c2618f73020103662618b491e9e43fc21a40d7a2624b9c0798ceb1af5027e4ce81c50e45018e03b8039008e130c0148f730d92321c6fc8fa1070e0d8421a81370c02018a03bc009008e130c7b980770a8216247ad80d7013e349c304806d02ba12ac1fe40d7801201dc2a080290dde011c2618c891e5616247b98f8b0006035c1c3875710b21a64858806b01b220643b740d98bce085c10c8d4d03de3d6206bc0290dde3cac02384c31ee63e2c1ca878f0edd027e01480770dde011c26180090a82322479585891e863dcc7c5809f10b2035a04fc0d903de027a06cc00900ee15040148047098616241c39185013e12dc20f8b96813f00a402384c31ee63e2c0aa803880ef011c26180291ee63e2c004803900ee125c24a85891912027c1c386f1230a1d5c3b190b110de09f45cb84af02a9027e02384c3001201dc24a8f5b0b12125c7b9809f118a08ec06c88710981027e03b84970932000c0789001013e13044378c2481e3011c261908f1ee63e2c21a803881bf349c342823a81b3011c2618f731f16000c01c908f086a349c30d868520fe08ea04fc21d20020ad203bc02900ee011c2618f731f16002400180390972340425d8119013e14ec90c846f2206036430690ff1bf610d206cd2190a760e1c37891390c5a3cfc3ab852a813f12ec25c800900063d0c114407791b634046ce84ba8013151c2d785470de219142a38f73000600a40fe838d00ee184c02384c310e600e430686a70d56125c24a852d211e027c004821d162610d497c8640813f21640ed838d0b4618940618b130b26185c06592f9045d01de2a38b9880df090406588ac80133dcc014838910b2076c2bc40038012211c03b802900063dcc02384c30012152406f876f071a00e47a580d9001e166403789fb151901de7a5800901b200a42a488d51ee6011c26180df000600e40078675071a16640378a8d143e142c08e406f824634a40818db4801f291469487851449002602384c31ee601bc7c580090ede40c437785510a86322479540098a9a011c01481610a12130c7b9806f1f163d2c01c812119123d0c2c48009043a003c8ce885900ee312c6938ab502ba027c7b6400f843a130c7c5800f01e1048609087e5084904866998f4b043a011c2618f7300de3e2c0b0803903de21c403e80f0823b3d2c01480391ee60e347c48c4b25f232d2037c56d1e96011c00181610a1201bc3f2821d0aa23dcc2618dab0072046c33a8a45024634a4704818b1551046e023802902c2142401c84c3071a043c5548fbe80df011c01481610a123d2c01c84c31ee601bc9738871101a2354078838d1f5208ec62540f18a1219d43918a45038a329a037c0470052000c0b085091e9600e42618f7300de1dbc4e68d4f071a3d3c08783f1079a2aa4262821d1992092c743406f9a9604c40998c87005e440c0638aa904763362001c06f0a923cf4001892881bf2d247c585b081b3211c10e40d78072011c1ca8435026e37ca037c00300de21c406b89db00a6235206bc00300de21c402384c31ee64b9c2a689cd0072206403e8f3d0cea023e1058a451a52115a03ec039008e130c0148f73071a3ea47a7823b07e210d2037d1350006153425d84c1079a3cf410e804709863dcc898803900fa01bc5228d6b1b7a04e4635407d9a5208742618b4d03161d5411881230ede053c6df4003800630144df844b1e4d000e2a680470006142c79e8a4a800701f47b9854d008e130c6d587e500723d2c694821d169a08c4001407d9ee63d2c51c406f8a16142458f40038052011c2618f7325ce36f40b6803918d604f47158389071a06040bc8e75189639a46898e1925f2000c730403d82461c6c61b4039808e00f406b806f007212b490c403980de035c0ce8111011e011c7b9803901b20d4409189d302c20714363859d029500e606b8f4b0072151c132406f811e00e402384c31ee601f4898908900dd01f689a80d7011e) (ReplayFast.packedGroup 6 0x62c1dd802719ce299205ec073002620042a78aad015229a452e8a3f14de1aec28786e110661fe489c8a1b223502a66fa8800814f126424a84970056025c01a4073814e01cc21c40a78fce029c04482610ba60872053c0a704c224a2053c34f04c201a40538345154e155c2a686b522722abc7bf8aa0814f15340399041014d01ce3f380730152144c37240a98dba004c1a780a903ca22f432b88310e42447499a80bd1c7e276205ec013117a195c1a786dd01520794418872104d61a3a054c2b3002502766be8dd502723212042c085010e02f405f8d7e812300ac110408f874a47d202dc05b0df24344329862a80b7153c02d40639b32349200dcdf512ce00040be80630c92097c9a388f9085a229c00d81930c4d006e000817d04be192447c9347085a229c031801b1eb242d4310401b80361924378800b00124d1c47c802b04be018c000842d006a229c0478575092621dc7fd81070319023e32488a705ae23ac6e8862080371924378800b00c61b4c00083388017006c005406781ea203c12282471896322c49340638a323cec00180010661016e7a5886f074501565f0822b1661014e6f28c9702823bba023c64f05b2336c46e402b8066011a005c02b26b2002a023c6490ba2011a026c085007d011e12e803e808337fc1cb403b9d72088201cd27912cd002e377822105110006005804705e6192400090d10231002e000864900aa0134005854d08a9002e000811700a6002c28c806312cd002e0008053022e00e2000c64911f2002c32480470d5a124c00081ff09fe18e401087788017011c0008df50d5a32c424981ff004222c4324805b033a00fc005826f04ea015c895803b085a204c315403b8d5a0bcc0b486390cae01040c580450aa6260c17d8309007607843c940418e3e34ec3a7403f8c76227431f400b8002124c0ff80471bea28b402d895280031924868804705e20bcc3248001051200d400583a500b61f844588a2d0082078415681c3007d016e36d84930a3221e47be4041808e0bc4179864900020a2401a87e103ba00e201fca2d05fe21443758952807328b44a9400b808e0bc4179864900020a2401a87e1126622c4356849319a235349908519145a0ab400580390076078c313403b82560c5c18481988073078419d81c30c4e0fb45dc400b945a0ab45c882f305e20a2401a86ad09be138c95386350db6002c38393390c4d002e68181af0151000602386ad00024d6404e4001808e1ab417882f300ce00ec45886db006a07dc00085530082002c6a6851909be138c953846f007e00e46818f2d035e355418387a70c52230432b80a9008b016c15640398db600e431485bf0cf2213a01fc2f10441002e02382f105e6002a01dc6490926153c990803b031d0006033804705e60bc4356864909262174000854f2642339401dcd2104ea18fa005c92504410006023800106120c5c06c88b10332259a000c0d900ce217402382f105e600d40fb88b10d5a192436d8493098609849b4850103c614641d283ad07d211d431c863f019e195c137827501f613ac06f86890cae033c1cc903901d6023c005895506fe174c17e803b000230bc64f8c73195a32ac4138c3e80033e6c01f8091000204e4679403f8e5e1cdc3d58797007e01147638ec908b2106a022c249059d00fe7468ea305260b2a01dc03b007e03c201dc04500760002078c3c50f5a1ec43d58733012230044088bfe807f00fc20483c50f621ccc0488001027233e206fc68904c20c54182911f000e0dfc047833d1a5608b401d829105961e4439880911a463ecc5fc40d980ce217402382f105e600d40fb88b10d5a192424980b502564dac5a38de30a0614641d283ad14fe18e432b808f01b20bf45b08347132503664b8894f10821b9441987f906ee0d540de81bf0aae49d405dc96915ad023e15682fd00b62e4c59a8b8c80cf011c17982f10d5a1b6c2498083006a019c0da812b168e078c1d28cd12642059a033c04705e20bcc041803502c6153c75a822080b721045aa4047808e146402d404780ce011c249880712cd01de01a8fdb0231011e03386db23ce011c2e186490926022c1448ce9022e259a037c161069a07144a0406783ba016e8f385c310aa189a023d1e70252080401ec4b3243100e60d39359007215f42e187c51ba209bc0cd4039834e00e430f803d01460da4561403d8daa192c2f586ad0c3e028c1b78619007a215c19684e307fa2d4a01ec23d2366171a01cd3590c321ea41f980330042192c43285c50bd6086c53f8ad31ba100a63f28966801f49fc896400984be1b4c6a9805b0d02161a001c0670a9e44e400180d90c49000e0018067007a3014007825300520e3405d8f73008e130c2a78dab2432002497c806f196a0ff422b40099ee600a4023803900ce00f4261854f1b5602ec06c800f001244ec1c481cf146e162408d9219011e18741c6807719b204fc636400f81b2019c05d8f73008e130c2a78dab0072486433a808f001d036601e80bb083d00f60338e331ee600f41b0800325f2002402384c320fe037c11f823b1cb617f406592451a224824320403d805202ec0338f73008e130c2a78dab000600e406c861b007a0e3421a83a523ea055201ec06701b2000c30d889f1b8a00a437480bb1ee6011c261854f1b56002401c92ff20fe0bd433a85ef0136)) (q (ReplayFast.packedGroup 6 0x11c05c8009000601ac6e584df197d01ae27b852d00d9011e36886790e0e0e247058ce70b921a140bb8e2c8013004436886790e0e0e2470584151ba2030c005800903aa254a004c6791c16002c004851f15b2241477740459a3603c45eb8d1e802301140088626808b011433680110c49011600888bd0eae463c6e88624803748cc074401180221b2400d88bd11d637e482680df0159006e0088c0926b21b2420a86810cfe26247bc81d500361914378867f0006170c32285190d92000c0808541094a02b45af401b8c8a170c364800326b221bc14582cd207e07d431a84b10dd61464538833d0e3e2c745c780a118a50046314802b00f9002e36e804701ae21bc00580110b52339c0aa4011808e035c437800b00f6085c42380450022006c72d85be8037011c00581f10051004600586dd02a9002e02380d70056020400d82d7002201ac00540118036011c06b886f005600443c0401b8dba03e4387804701ae194c4ea808106da0dac07f83890036075436280e31f25006e08881bf01ae043c00d804701ae03fc022808106aa03e4015858b165a1b7c418882910661c843cf87f910da25c407688c90686056c5ab41119fa2006c06b408181f21b7404082b0821f2fc44b84081821e035c16b82d101fe1c1c384804701f2194c2c3802d0102021c42c82890ef2179c227894a821f03fc07c80450dba3c5465140ff808e035c01586d10f0103e606b8047266a00ac3c040d7808e035c3f2892881af24a402380d7014502ce7f2803e808f011c00980b3145d03967b38708816737d4057804784721b7434b862a808b011c0228259125101160229306815f004c4a640478ada0114917864912d501160e68ec30a8221bc2f285e721a24c746684039807200ae072865305b225ec12c80470c3e49e434e802b2272074c0ab8ce1000202bc022402b8ca60b6434e804712f649e430f825901ca000411b802b008b195c0ab83fd0eaa0112015c5c302b609646588c610056338c05a80b70166011c2f383cb0f7a36e44c486b1119e0c3c46e40b38ca60b64337869c808f3a9430f833712f6011c15780b311ba06b41be40478c3e49e4023865305b20a1c37884452125011e19b804681db03b42aa813a81db01fc55289d10d7e2a4203fc07f15c903a61728f6880fb03942e1824f00fa03a46c78fe523223b0c3ba40e98cda01f4159864b21a24b1c1da824f07a20f3496e88811eca00bc101852f234603a47e3885d0e0225fa074c38b070e1bc425b8d5480fb01f41e68917101501f696383b5049e170c6c780ed1fca3b0c0d3842c805303a44948029068603a49ac807d0a9a151c2a081650c322d441a888350a0e25ba03ec5c1029a085c104802900d220ac3cc807c81d3153c0748e650a6217040a68217005201a4415879904120d0c418872101f201f667185c10db23ccc03e86b081f3230c46380ff11a211fc97040e98a9e00a4034882b0f3217040a6820906861b64322835b1e8a28ac69c86570c6a03a40888eb517ca00fc1e68d4f00fa2f64281810f06860d3c0348829149a135c52d40e986860bdc175834f151237ac526922b149d01f635782eb1caa12fa038c16120a2167a014c1730052256407c8029805217040a686d900d220cc3fc81611fe201c4828807d17ca408c2cf407d82c201c48288ff100d220cc3fc859f02c200a436e902302ae251a038c5c1029a1b64038853100fa0062038cff102c200a42e0814d0db201a441987f917ca408c2cf84831a3900a603488310e4200a445e86970cae02ac346807102c24144241815b0fca24aa038c69700d220c439088bd0cae02ac34782b706d2151c4378fcf125100a60b980290b82053403488310e421b7454f80e902c205f4038896682fb289c511825b136901c610b8fdb1e66338c038417592722a8a0b9c619015503e6305892881d30d7c02486d901f2247433c88eb0b7e0c5426a406982e61b8435c806901d21adc5729335157105ce07480690dc21ae40b9933506922cea0b9c0690dc21adc35c807e81d33d4c03486e50a1a01a47a986e10d722ba41a7895914f501a6034857500023d4c5444069800201a4372850f00023472008c6ef0b8217ac36880e90cf21c1c3828387096e12c425585471aaa004499c40e9871603a44888707051242c2067c0cf08d505be067873c82d3033c3fd4167819e3eb20afc0cf1f19057623b870300c905665a8816482af000428f41558c4e03943144153879e10a20a8d0ff019204ba0a5d0512445051623b9244828306cc0da8c86827f1bac38f413b95262bbc4e986bf154d04de3018764825b01d420889730f81048608486a2823b2bc408dc34316dd04666cb8d92821f0d3c5274109869e1d42081c6c90e120c9c686876482030da445e832f021103ee5b98af481eb057c64640ad815a10b2079c4dd226103c668d82df04ce398a075c4e71e89002e1b692190c920b5c0058df31e3e334c31e86a51b21037e32288eb01b314a437840cf819e0d3c1a28896819f033c6fa8852819f22141a1887e817b1474001408598c20212039c8010a9e486405e80730026200455680cf14c2290c53686bb07761b84013883115021c840068a8314361a4c161828c819f02f40098a3b0d76033c34f8cae819f154c00980cf195e1b84415883110661ffc3e787c30ff2103c74740cf8ba6) (ReplayFast.packedGroup 6 0x16005800500e200140058a2f003e0014794804c803f007c17982f10d5e1b64002800b129a009c044808b0442015c9904027800a009a00fc005260e007c42a86d91049007e0058005003e481c4a6401f800a007c2e486d90d62002c009894c803f397c42a85c90db21ac4247806910561f8c00286dd093237ac2a6800d003e2a2c0a98029013214948744029800a002c36e85530d7a0284315401f84ba0aea002c0a7014600a476180a7014600a410c8021003e191400286d90b923f2c01f8e911a7100a605380a30c8a001430c85c9005202b403d80b28053000401440a7800a029c01440ad9f0a0f22053c645041a0402042c483195d01ee2f086dd0c5247447c28dc100510136005894c804f002c5a04013892a125c3558649009a029a005c5d3004e0424005810f1bea28b2005c00b00d220ac3ff82091529002e03d81090232004c005810f0c920214053811b0b9a02241048e3f0159046e08c8109021e01ec0058649010a029c2a785d30076022208cc10f12ea043c4a2411199a2003203dc07b021f3d2c084c5f10ba625ac699892881ff14d400640fb90ba003207cc2f906b22d8a07bccaf0fda1c7a076cfb11f3e0e42066cf451e461eec6fc86bc817709fc37840af805e30ca055c5fd0c0e1ac2054cee11db6148c70e40498a3a0122033c067195d012600180490be101ce1fe8cae80db03346b79196809314740244063883e1892024d2070087000c4b34039875247d200cccdf025e126425f4005804e3fac6578515000a018c01c86e510661fe402186dd066e32bc1a88019124226a44c880752561010e36e8337007232bc03e8161192e2cdc03a891480331b7419b8027195e0d4473c888d1bf63c144ab400580c6010c01c80270dba0f3419b85c3195e18a40028d0700324c4c302871e800b00141e68337173e32bc88180490e3d018e2d28026809335247e08f4d09260692021c1cd004d00e601389f10072009e0388aad00c602bc01380a922fd009e6578071009202ec7a9882b0ffe20a43cf88310e421f3c35a8063015e2004039854b0776009c8ed85dd0b721a841a49139015622ec23f8649231210f451d838100860c02024c071155a018c0578073195e20040248575240e00341a5834900da28ec72b8a6b0922048c1dd802701ee288453240bb80c62b12057c07100e632bc40080630dba02ec08b8115155a02a428a80ed0fbe0eec58a86df10561ffc05740ed99fa145c4458d79155641fc69085cf0dae1df431040a9815201c205dccaf00c601c403988b1162a20049038515155a1b7c41587ff0fbe0eec057cab30bb90286336870480e32d04031d30719ee02ba006c119001a000c28c80f902c202ec657847d01f60034038842f001203b405080030a9e36ac03184b50cd204f43758e3081f7003407680a10006153c6d5866480e3028407c80fb00e22a4c0b08adf05de2a9a038c0f903a203fc08480bb01f632bc2ac847d069e03b407c854f0b1202846d58e071bea01c2084c0ed0a9e2f0c1a7886f14e503fe05d8caf08fa00340018503077604b450780bb195e11f400680030a060eec09680fb01f21624050855913ca02ec657847d01da02842a78dab0246381a07cc0bd001902ee05d8d3301d90286076800d023204243f2832f06ce03e408780a112d103e63f28fb91842328408d40a1821e07440068109021e174c07c8caf01420444410893101fd028600681090232028407d41118ff203b4006811902121f9430f82350006140c65792750232003419781bf07260d54084810f0ba603e426980ff868603fa087c0ed001a046408487e50c3e03e40018503065e32bc4518af115ae0b3423f80fb09a624c41aa88210cc60e4c3fc8c5902c10426657810915da03e400680ed023217b4312919d15ae0cbc5588f7d02c21c3456f410981da03e42f686250df2042207cc00d01f2187408740f9823a003407c861b021f2bbc1a18b6c81f3043c076800d02320444794832f195e04840ec882f192e04ec1a180f8827732bc03a89f4824303b4006811902220cbc1c98949072d0446076821d100634cc08c800d065e03b41b381111f72308408dc0e70ce504460068119065e32bc4178e6e812f0fd48fb8e0281230f2c1e88db8811b144465740719482048c539400d80e2003455d407186820d24553400d80e200342f685d30c4d0036088808d01da003404885512272046a048caf300e2174c0768089012e0242006c08d15e601c40768aef001a2bc2088c08d15e601c42e980ed12d6154489c8a7c811b1a2445a8071821e04840888af301da14c4130800b01f61ad40b6860b1ea620ac418882910661f3c3908f1b0ff204ec038834311962d640b28225090222a41d0855d0cae197c16288eb082632bc21d887d077a02342af873102dd01c641987f901da14c4565807100b62aa209dc9d3068627d2088c02b0239043e5b5834315d904069ac8f2f0b86124c2a68cef114103fe5b5861f16dd004619789c30022040207cc07513a503c623f8cae81db03b41a18d7281db25bc1a88aa681d3100465740e3880e32ba06fc40d195d035e2048cae8187100c65740ad95b60d0c5ae40a1a6b20b32040c159068601f60a5816080f705d41a48b3c80db40a41a78a5e80d7138c66e4047941a27ba008c6031179002600886d10d0a172467393350cf2))) (q (q (ReplayFast.packedGroup 6 0x129c008862507ce03b42ef83cb07a2179c03a86b11b72470c5fb4011800a0024000808923ee000c00886cf096212d425380cd017a187c02c8fa90c2a039c3568cb30de2193497f40e7800a00040a7821d0d9e1ac43c6857711e6039c07d40ed800a1b3c3128891012233aa044c0050112044400480030dd6033405e800101da1d2c5ca8f4507ee0fd40648031261605b2076c0050006002437580011f462e52044c0050006000400480cd03de0fd404440e7816e491c06985571339033600280030a9e1bac8688009019a00045ca8f4507ee45541fa801b0eb2039c1cb869b1bea3ec2073c001172a3d140bc80a900b903362a780cd0de1039604280f1141503362a79139000a00241d540c78c36001200fc2bf003d02be03a8c92809b323c735824b1d75010e0bc81e0807f3c2c7878109198900f6002854f00850016002804c8077020c0aa402b80ea3212013cf450035001601f814d06ca00ec01580270002147c4828cc300ea001201dc0010a9a00ec1e6844d079a000428f8072807700ac315401580e2005200dc00b01fd00660638f74802b0c8406840138e2a03943a5400980061bac05e8001003600f401d8b951e8a005400480f7002600642a78071103e4d14090401980022e547a280af039e00640ca805d895205e409080fe802700f4001803b002a1bac00480f700022e547a2801b017a017400984a901fe02bc0bc80a8815f00047a782e280bb153c038881f268a02a2009c0bd0c3a005401e861b000600ec375800901ee2e543048001046e12fc3ac84990016236447980af1e9e004c10e40158002000c375803b172a3d143048237007a18742a68f3d089e00541c187e111b2240c15080ec807700f400d80030dd602f400084b50962129c01d81df1e9e41140d481ab05c600340b981948077000c25384b1096a00f430d86eb017a000486881cf00ba063c01d88891e8a3d1c07f810b01b102be000807d248e033405b80af041e158c2aa8bbb07cd02de62f8db70272359201dc001000612c425a861b017a1bac01e84a721a201740c792a50c3a00ec79e821d032a02c40a58c5e81632674042851b07cd00ee0008003096212d430d80bd0dd600f425390d100ba063c952907f001200ec0ca92a50c3a186c03e80951856324c62f80af09a2326c3ad8145130902be7ca8057010a2eb204ac0c311ea360a02ec44b0e7601440bd800901a20f4c3a583a50231016610e8099254a1e4c391812c807b000c01e84b100361bac30e86f10c92017201ec01b00061bac30e805d007a187400186eb00b2153c073819080b3000c37586cb0c3a006c0008b950c1217ec02e8393072e025425f82e30de2039c35780bf04fa09cc02c8206812b00042528f4710b63552020c1bb0e29006e00186eb017a000405880b7016a02e400d84b3096a2e5411b8f4507e20b8c0198153012a01047b28bda8037000c37580bd0036025605c80b5016e02c40cc81530725006e05a861b00061bac28180bd00021b2c0b784b1094e006c0b88095025e065204fd3370155025664b80b1017a0dfc00e80af11663cf404a8e6f2612027c3918eb71c7206540898907058e3b0200dc6cb017a000c375861b02de129c25880b50162058c00e80af11663cf4984809502ea057404c810b203647ec055801a82eb000405a86cb0b92337204ac0b9016e02c40a9809482c702e4000816f016a02dc058812f02ba058c0a9809882bb02e400090ff094e12c40ba80fb02ba172499c4175817243fc05a871502e7016c1d39031195105be05c80b500022e5411b8f4507e20ebc65f88bd00621d649908e4302c601c40b6c121015302a406b8a5882cb34c462a80e918a1056e43a8cb28233048402dca5901863bac70f85231dc900a60148c9101863b62014c11901ae324a000c0010052000402d803e80c3037c64940018a32018400083311ef9056676e8c97021e3b9a000c00102b2146403085f082b3000401f41578daa36e43584155810e03420a9c1cf0e9104860908eec829b481c014414b818639b209fc31b1aa904ee03a8c5e825b39b462f80c31cdd039e1cb86f101ce09fc02e41219de2148c71040ff80e203fa08ec00b00e212ea08dc1af0e2904661fd8cae821f0ffc6574109880a32ba03ac075195d04061ee8cae81b3148478e400d8a6e0032068c53b001902ce29e800c814f160400640718a820032035c1b900d50186261806080db01c405386f900da351c2f840ad995e08740f081b701a20bfa053c06d0566259a051ce370dd63922050c61f00e1022e23283f2811304fc657406d811601c4364806d0a324602036c08b00da01c43648bdf0111022e03880030a32301c0454099896a3552045c0030dd601a428c8fa3195e1c7c25884b51aaa42b4004407b83f600ea036c0710d92190c33680a100da036431c406d80e21b240508583042a42cc34a86ab011601b4984890b05b601ec00488870005022e03886c90c862c5c37840899aae3d6c050407b9e520812038c04d005700ac01f406980d2187401f406980d2187401540698c3a013202bc47d195d00ae16c864f0d3a00ac6784005800a235a026c005158500fe002841c805300144a94027800a2b62005c49500190016013800b000a49e449f40058dba0012013cdf50017002c4a686dd1252259c0158005800a18a200fc2bd1635) (ReplayFast.packedGroup 6 0x2ba02ac0551c76072c50a8075193501560bc8c9b07ee01d477581011425001e030807f17ba04845f381cb0ab2286403a8c4d01ce326a001c0610006015c034800709ce0152003c00300c2014c477836301e6015c03480a1005212d40a792f7000e022c002800d00be1cec3c984b10b6605fc97d807519ad003602980290a9e0624006873b0231022e0008b4880af00040018131020e0184079814f0d62014c2e4805680bf04640594057800604c4018813301920fc4030810701e6053c35886250bbe00a202ac3f507ee00c40648134809b044c10e899d0146398a022c069022609840d5805300c201d46aa8c2b189a12d402f819701c22e5464886090c02001c2bf845f053e05a439790dd01762fe2001c0e300060582008c21d133a38a2001c00301ca038c00880f701be01a402280c71e520132022c04500a5013610e851b027501161a4807c8023000c008806901be046a008c001028e0044091807518550046001806901d1000e07280e30006013400886f91371004607180e50006013405080110df20872008c0e301ca000c02680a10022018491980450a9e168c0bd819b013101160718003009a0284008805300c2053c0368b9501163e7c0228f908023090411f80cb006641fc008404d80a6015c003819d0e2222dc97288a501860f9c026804581f20652001c0e301ca034c022818b0006024c794819d00a6044c0038055014648cc64285e701ae3af2069d19d01c9011607880e9000703942a880d300063c4c45b8241114a08fc8ea80cb009a00cc1f98181172a218402240038aa23ca400380d300c2140c08980dd2466060c0c0862501fa179c11592b5000603d475f810f1d7903c607285510126067479480fd022603a491985e7256a2e52074c0df07cd030e0298085032a21ea02bc05701d2030c0428295176903a61f38bbf04562c9a02bc05701e201541f340e581ca018400080e903de12d41fa8b9481cb0184071813900d205640638d55096a20640b28de1034a48cc0bf80e518990596030800103de12d41f88b9482b303a4030800110e212d4259823b01960b8c5ca40e981c604e46aa40e581ae014a071c0ff00c30594029815900c1037e042805281870394029406181be030c8fb80611dd1037e07480e301be3242074cedf01ae3262061c0e901863262086c187064503e602b80f88217043408586b081f303e40c98b2882cb031c0348f38800b059406f80c3000900fe01f81cd839a32ec0748cc8839b037c0618f0c839315542b19270838f02141f341c1838200f490c818e838b0c1c05541c3807a37a20e0c10900a506fe2f390f881fb19343288624803f0d2407e40038006007a051c00321b100160518004815b000c056416582ca0012024c049000906f614b800481f3000c07c4141828200120ddcd31000903d607a80048207040c00241b7800624b20dac00306f106ce0018cbc80ef000c03b41af85420012037c00300dd012e0028003009504960018124835b000c72e41ab800635da0d3c0031d8906960018c2c83433024002419f800622620cecd270009047e08f80048337000c23c4199800648ea0cac00306ad064e001835883233e8c002418f800617c20c6c00312f9062e0018a02830f000c92141858b4e00120c1c00314cd06060018a4682ff000c48c417d9a1200120bdc0031f3105e6001920c82ef49540024175800649020b9d185000905c6826800482df000c7ed416d9bf200120b1c0031375057e6e5800482bb321c0024159a38a00120aac0031eed054e3ab8004829f1b9c002414d8d9e00120a5c6cb000905260018a04828f000c78c414580062dfa0a1c00305cd04e600181e0825b000c4e5412180062e1208dc0031635044e00182e082131bac00240ff8a3a001207ec00313d902ee0c380ba81ef000c50340ed97a2155c5e340e780062cca021c003008503560a481471ab5034e001837480bb001400182f3005e1b3c11e832924e64952020c0050d9608dc15087050e0e0fac020405381aa0654029800100ba3d1425a815880bb001406a80530a3a000c00080d31c7203540ca80530966078490684a900ba05e408d80d081ab0004001800501a638e40d58c97254a497c6c281471dde14740f0854f1f4d034e64b81490286369c7778d85096a03f45ca8ff309ce3d14952812101f5033600285030dd6028c698810f1c6902960528004804f00044448026804b000c66380248183000c56240bd80e2481c2d18115022e21bc8688f29000a01c400584b9007600041d591f51dea1b2c4258b450036005c3768307053902d600189fc812f00f40008096814b01d469840898006259a02cc003066100461f98b94801330440618d828007001400186eb000a000c04484b1019a02f4000800923ee004402c80a50182110c05a80d31c86436c08c801a81a7022400880cd00b202941e68009012701b43124059800a00440018089096203343788f4b04fe218a008c011000a000c04484b12431002600480048023001400180890012004434484b101250046002800301120024258801100b2024e1d586f080b300140448003000218748fb8d190c3e087403684b1096a129c06680bd06fe1b9c02c92d31692053c00381950126035491980b7248e025404e899d01a632dc2af8bf9052209b40af4011800a002436780030112)) (q (ReplayFast.packedGroup 6 0xfc2ab80c0802700042ca874b012e006c0a381cb014900462ca8001002205e492283f7001e004c01f801b0aae2da2003c011012e0054003401f8a8e03fc2db400980120032001c1c50005007698c8002802b070c00a401b830a072401f4015807a44e431280118006052c08480c7268e005444f8c25002208a401c808f0e260164183815f11ee019c07b40118006031c9a3801520fe227c084803d097600445f540158006042401e8001097201cc24b80030212423c1f885af02f1004e08e804301f50046028804a8013012400780090022031c0c780130ede026c09c4013800600440a6830d06122c640a9815d0bfe17e40114011811200240078049002206cc0bc81a1131226fa008c0890036004400e801e8023006c044800900920664009800f0ede00540088189004a05ac00fc343003d0096001830d02ba0c24012401b8006002402480890332004c00781610036072c096876f061a0c2400a815d002206240b58025809e00940948c750cee088200ec0030012004c007876f003a0c3400a815d0022089c01284f100090096001830d02ba053458c938d03d63372011c4ed19b9006e0018009001e006c3b7830d02e61634002801d9c9a035462a401b80060024007814d0ede01cc18683090762054c981815c802b000c0a0830d254a0414900815c8013003c0008009092e12bc00a816d1e46001a004c01d0036003c0a6803d097206fc0448115022e0004024806d0c4a00242e683c700ed0026001800f00260124036814d0382011c01c808f060a019c0cf8008803b003c01e81c30971006e007803d011204540008013009201b401d801b13f20bc40fc80810381006e001800f007a00ec00d8089022a045c03683051ebe189200dc00f0016053401e84b90076177c04885ee802b423c0394013800601b40a6830b02a640dc30190391ef6004c25780628027000c0a6800f0616054c81b8f7b02ba004c4358049007a05d2009c003001e0c2c0a9903710e2012409c83110edd0046024806d035606f40d38188801f0424001400980920022006c05900050026009815c800f000c08480728007001c024800300da020402940039f4a00440078007009201b4001814d00c2000425384b1096a01ec04988fb0b9a00540a092a5001a1ac408592b701b2009c00d8ce7001200dc0298d55016e01f402381ab1312083c01580250249006e003814101b2000c0a68171014e3c4200ac0070006003c03084a70002024c0a684b100f60124036801502e206940b9868301a2027c020815b2466014c97f8f4b00510056003804900c2003c00084b50962129c87f801500620e9c068805f0e2a3fcc0d08d54802b003c000806121fe001c00184a70022024c0a684b100f6012403680150012055c1e98f4b0bfa044c91983e701be0132004c0070006018400784a7029a12c403d8049096a01b400e80511fe6014c00480b7004a02c200ac00719ce024a008c00f00c2020c0168087017e129c000817d07e2017a007c00700060534000800f0206057409b8152801f2e540008007032206bc24b800f000e00040248b9500823d140388111002a03440218010801f00040038031172a06bc0c8400d8006079c5e08002800f038c0038088801304e40308d55103212d471480cd031a01bc107817e800f0034003801b0012000c0a6806100a6003c064812b024e06c40dc80fb005e008c30b80eb02a202a2017c0610006053418c82d5172a129c055400f800600bc18c85fd00060534030800f19b900be001814d00c2008c30b84e719b90026003806900c2003400d802f00a606ac00183230bda0be43048d19172a12d4004809d1492025406d8293193a30ac22f868b01de068c06781671936130c073402f80060c8c0308d55096a18245ca402987ce0214026401b801a000c0a68061003600a41918325168605dc7f982f1005e139c5ca805f0a9e310c690402f800600340a68029064a0bc40bb8b4300460c8c00d816f00a6001c0348cdd033e031c2a7807b170248cc01a8647008d00a630180068037001c001800d003606c4199401b800e000c006814d0bf2180c191800119b90036001801b035a003409f800300c2240c26e86f4801b0004003801b0006053404f81b7035a031c0aa932121fe003495281b52592057a00dc00700c212d45ca8609003606b4008401b8006018426d8902802301a403080c7096a2e542fd860900a6000c0a690f9212a00447948047008a48ca008c1132466071c00840078002000c030814d000e00a4017803305e20fd46598b95094e1852003c0610036001c2e980cb036600641fb8b95096a129c02a92a5001a190c33882d3015901560308099172900a60298003047a015c08f81b700aa0fdc0144057800608f402b805d254a04bc9c680c901f60fdc5ca8d210231015e03080530006053400e802119660fd43568b95079e0154952812f00d603ec02d80c90be5015603084b5000604346aa401b800e174c3124007800e0284001814d26b219142e18ea7018a4cf40488b94800f03040308007003605240a3814500ea04042ac8c9b22ae324a00dc003029a006c3a58019001618540aa8764803701840038003029a140c02a801b14262f1c07680750396002c07d8071037601ec0d48c5f027206cc0bc86251dee01e200dc1010392156400d8a15226e) (q (ReplayFast.packedGroup 3 0x3240db8017000a004c03480c7002a050c30485fb1896337419a807a800b00340088003007a002c08e84b9004e0704002859b007e11bc068884d017a063a00bc03d0b2a000405a80170016047425c81bf19be009c0e08675010a00141f3817f0396028437c814902c604b200bc59500021d2c2ab803f1992393c04b85fb027a337470440038b2a0004001874b003602d42ab803f19923c3c87f80d71c89000e01e814d0b2a0004005803b023a12e46808027038200142cd81cd00ca006400b8f5d074e36e419680030039006e01e814d0002004c00a8609046e0b541f890ff11b20bcc010921d0eb1005600085950e96) (ReplayFast.packedGroup 1 0x48003000203fc0034003803e00060b0800f011a003401e814d0022000400180cb0172)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32614 : (runProg 6 (evenMask 217) (s32614,get4 s32614 0) p32614).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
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
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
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
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h12 h28 h30 h64 h68 h76 h84 h90 h93 h100 h104 h106 h116 h117 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u42 := (R u106 Z2136 106)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s32614 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3780,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z853 65),(R Z5119 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1823,(R (R Z6726 u68 68) u104 104),Z1823,Z1823⟩,⟨(R u116 Z2645 116),(R Z7278 u104 104),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4192 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1121,Z5293,Z1121,Z1121⟩,⟨Z2044,(R Z6822 u68 68),Z2044,Z2044⟩,⟨(R u117 Z2866 117),Z7549,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4626,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1363 u28 28),(R Z5409 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2241,(R Z6922 u28 28),Z2241,Z2241⟩,⟨Z3256,(R Z7808 u104 104),Z3256,Z3256⟩⟩,⟨⟨Z689,(R Z4991 u100 100),Z689,Z689⟩,⟨(R u30 Z1608 30),Z5636,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2441,(R Z7129 u28 28),Z2441,Z2441⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3831,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5194 u90 90) u93 93),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u117 Z1900 117),(R Z6747 u68 68),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u116 (R Z2713 u100 100) 116),(R (R Z7357 u28 28) u104 104),(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩⟩,⟨⟨Z296,(R Z4282 u90 90),Z296,Z296⟩,⟨(R u7 Z1149 7),(R (R (R Z5328 u90 90) u93 93) u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2126 121),(R Z6849 u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2946 57),(R Z7596 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u12 Z500 12),(R Z4918 u84 84),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1387,(R Z5449 u100 100),Z1387,Z1387⟩,⟨Z2295,Z6988,Z2295,Z2295⟩,Z3335⟩,⟨⟨(R u7 Z720 7),Z5031,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1674 1),(R Z5686 u100 100),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7181,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3883,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z968 u84 84),Z5214,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1956,(R Z6772 u68 68),Z1956,Z1956⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7463 u104 104),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4374 u93 93) u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1197,(R Z5349 u90 90),Z1197,Z1197⟩,⟨(R (R u106 Z2188 106) u122 122),(R Z6870 u68 68),(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨(R u57 Z3031 57),(R (R Z7692 u28 28) u104 104),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u12 Z555 12),(R Z4939 u90 90),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5515 u93 93),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u126 (R u106 Z2380 106) 126),(R Z7048 u104 104),(R u126 (R u106 Z2380 106) 126),(R u126 (R u106 Z2380 106) 126)⟩,Z3386⟩,⟨⟨Z762,(R Z5066 u84 84),Z762,Z762⟩,⟨Z1735,Z5750,Z1735,Z1735⟩,⟨(R u121 Z2535 121),Z7216,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3653⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4110,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1076,Z5240,Z1076,Z1076⟩,⟨(R u7 Z1990 7),(R Z6797 u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2843,Z7508,Z2843,Z2843⟩⟩,⟨⟨(R u7 Z343 7),(R Z4470 u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1230 u84 84),(R Z5383 u90 90),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2221,Z6894,Z2221,Z2221⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7745 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z632,Z4961,Z632,Z632⟩,⟨Z1574,(R Z5540 u93 93),Z1574,Z1574⟩,⟨Z2412,Z7083,Z2412,Z2412⟩,Z3446⟩,⟨⟨(R Z807 u76 76),(R (R Z5088 u84 84) u93 93),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1787,Z5844,Z1787,Z1787⟩,⟨(R u116 Z2590 116),(R Z7249 u28 28),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3786,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z864,(R (R Z5137 u84 84) u100 100),Z864,Z864⟩,⟨Z1831,(R Z6733 u68 68),Z1831,Z1831⟩,⟨(R u116 Z2649 116),Z7287,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z247,(R Z4206 u100 100),Z247,Z247⟩,⟨(R Z1127 u94 94),(R (R Z5313 u90 90) u93 93),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2053,(R Z6832 u68 68),Z2053,Z2053⟩,⟨Z2878,(R Z7568 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z428 65),Z4666,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1370,(R (R Z5419 u93 93) u100 100),Z1370,Z1370⟩,⟨(R u12 Z2249 12),Z6933,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7823 u104 104),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R Z699 u94 94),(R Z5000 u100 100),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1638,Z5646,Z1638,Z1638⟩,⟨Z2448,(R Z7134 u28 28),Z2448,Z2448⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3858,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z921,(R Z5199 u90 90),Z921,Z921⟩,⟨(R u117 Z1911 117),(R Z6753 u68 68),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u116 (R (R Z2717 u84 84) u100 100) 116),(R Z7401 u28 28),(R u116 (R (R Z2717 u84 84) u100 100) 116),(R u116 (R (R Z2717 u84 84) u100 100) 116)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4295 u90 90),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1165 71),(R (R Z5333 u90 90) u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u106 Z2166 106),(R Z6856 u68 68),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z2957 121),Z7608,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z535,(R Z4923 u93 93),Z535,Z535⟩,⟨Z1391,Z5463,Z1391,Z1391⟩,⟨Z2323,Z7009,Z2323,Z2323⟩,Z3353⟩,⟨⟨(R u71 Z733 71),Z5039,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1694 65),(R Z5701 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2484,(R Z7192 u28 28),Z2484,Z2484⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3903 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z976,(R Z5222 u93 93),Z976,Z976⟩,⟨Z1968,(R Z6780 u68 68),Z1968,Z1968⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7470,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4386 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1205,(R (R Z5354 u90 90) u100 100),Z1205,Z1205⟩,⟨Z2198,(R Z6878 u68 68),Z2198,Z2198⟩,⟨(R u121 Z3045 121),(R Z7707 u104 104),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u12 Z564 12),(R Z4944 u90 90),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R Z5521 u93 93) u100 100),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u126 Z2388 126),Z7055,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3424⟩,⟨⟨Z774,(R (R (R Z5074 u84 84) u90 90) u93 93),Z774,Z774⟩,⟨Z1744,Z5797,Z1744,Z1744⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7223,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4128 u84 84) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u30 Z1084 30),(R Z5247 u100 100),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u7 Z1996 7),(R (R Z6801 u68 68) u104 104),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2851 u53 53),Z7518,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4485 u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1234 u84 84),(R Z5389 u90 90),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2225,Z6898,Z2225,Z2225⟩,⟨(R u116 Z3106 116),(R Z7750 u28 28),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z4967 u93 93) u100 100),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1586,(R Z5558 u93 93),Z1586,Z1586⟩,⟨Z2425,(R Z7090 u104 104),Z2425,Z2425⟩,Z3472⟩,⟨⟨Z811,(R Z5096 u84 84),Z811,Z811⟩,⟨Z1802,Z5867,Z1802,Z1802⟩,⟨Z2605,(R Z7254 u28 28),Z2605,Z2605⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3821,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z882,(R Z5158 u84 84),Z882,Z882⟩,⟨(R Z1844 u52 52),(R (R Z6738 u28 28) u68 68),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2657,(R Z7302 u104 104),Z2657,Z2657⟩⟩,⟨⟨Z270,Z4244,Z270,Z270⟩,⟨(R u7 Z1135 7),(R Z5318 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2095 57),(R (R Z6840 u28 28) u68 68),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z2903 u52 52) u64 64),Z7584,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨Z440,Z4726,Z440,Z440⟩,⟨Z1375,(R Z5428 u93 93),Z1375,Z1375⟩,⟨(R u12 Z2260 12),(R Z6949 u28 28),(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3318⟩,⟨⟨(R Z704 u94 94),Z5009,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5661 u100 100),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2452,(R Z7147 u104 104),Z2452,Z2452⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3862,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z941,(R Z5203 u90 90),Z941,Z941⟩,⟨Z1925,(R Z6757 u68 68),Z1925,Z1925⟩,⟨(R u117 Z2757 117),Z7419,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4316 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1172 71),(R (R Z5338 u90 90) u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u106 Z2173 106),(R Z6860 u68 68),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7627,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R Z543 u76 76),Z4929,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5491,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2336,(R Z7027 u104 104),Z2336,Z2336⟩,Z3373⟩,⟨⟨(R u71 Z742 71),Z5046,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1701 65),Z5729,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2503 u128 128),Z7202,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4056,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5228 u93 93),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R Z1973 u104 104),(R Z6786 u68 68),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u126 Z2815 126),Z7489,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4412 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1210,(R (R Z5360 u90 90) u100 100),Z1210,Z1210⟩,⟨Z2207,Z6886,Z2207,Z2207⟩,⟨(R u121 Z3055 121),(R Z7723 u104 104),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R Z4949 u90 90),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z5529 u93 93) u100 100),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u126 Z2394 126),Z7068,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3430⟩,⟨⟨Z788,(R (R Z5079 u84 84) u90 90),Z788,Z788⟩,⟨(R u106 Z1758 106),Z5806,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7231,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3689⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R Z4142 u84 84) u100 100),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1105,Z5265,Z1105,Z1105⟩,⟨(R u71 Z2019 71),(R (R Z6808 u28 28) u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u117 Z2855 117),(R Z7527 u28 28),(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4502 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1276 121),(R Z5394 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2233,Z6906,Z2233,Z2233⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R Z7760 u28 28) u104 104),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨Z654,(R Z4972 u93 93),Z654,Z654⟩,⟨Z1598,(R Z5564 u93 93),Z1598,Z1598⟩,⟨Z2429,(R Z7097 u28 28),Z2429,Z2429⟩,Z3498⟩,⟨⟨(R u1 Z825 1),(R (R Z5104 u84 84) u93 93),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1813 u100 100),(R Z6716 u68 68),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2629,Z7265,Z2629,Z2629⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3825,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z909,(R Z5178 u84 84),Z909,Z909⟩,⟨Z1893,(R Z6742 u68 68),Z1893,Z1893⟩,⟨(R u116 Z2693 116),Z7316,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z292,(R (R Z4260 u90 90) u93 93),Z292,Z292⟩,⟨(R u7 Z1143 7),(R Z5322 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z6844 u28 28) u68 68),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u116 Z2911 116),(R Z7591 u28 28),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4908 u84 84),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1381,Z5438,Z1381,Z1381⟩,⟨(R u106 Z2271 106),(R Z6966 u104 104),(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3325⟩,⟨⟨(R u7 Z713 7),Z5023,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1659,(R Z5678 u100 100),Z1659,Z1659⟩,⟨Z2461,(R Z7158 u104 104),Z2461,Z2461⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3875,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z958,(R Z5208 u93 93),Z958,Z958⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6761 u68 68),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R u117 Z2766 117) u125 125),(R (R Z7448 u28 28) u104 104),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u71 Z322 71),Z4346,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1183,(R Z5343 u90 90),Z1183,Z1183⟩,⟨(R (R u106 Z2183 106) u122 122),(R Z6865 u68 68),(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R u57 Z3021 57),Z7660,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u12 Z548 12),Z4934,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5510 u93 93),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2345 u125 125),(R Z7043 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3380⟩,⟨⟨(R u71 Z749 71),(R (R Z5059 u84 84) u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1712,Z5736,Z1712,Z1712⟩,⟨Z2507,Z7208,Z2507,Z2507⟩,Z3645⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4068 u93 93),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R Z1047 u53 53),(R Z5233 u93 93),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u7 Z1981 7),(R Z6790 u68 68),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2830,(R Z7496 u104 104),Z2830,Z2830⟩⟩,⟨⟨(R u7 Z339 7),Z4442,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1223,(R Z5366 u90 90),Z1223,Z1223⟩,⟨Z2216,Z6890,Z2216,Z2216⟩,⟨(R u121 Z3059 121),(R Z7741 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z621,(R Z4954 u100 100),Z621,Z621⟩,⟨Z1557,(R Z5534 u93 93),Z1557,Z1557⟩,⟨Z2407,Z7075,Z2407,Z2407⟩,Z3439⟩,⟨⟨Z800,(R (R Z5083 u84 84) u90 90),Z800,Z800⟩,⟨Z1768,Z5827,Z1768,Z1768⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7243 u104 104),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3694⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4172 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1112,Z5280,Z1112,Z1112⟩,⟨Z2035,(R Z6814 u68 68),Z2035,Z2035⟩,⟨(R u117 Z2862 117),(R Z7541 u104 104),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u1 Z402 1),Z4602,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1341,(R Z5400 u90 90),Z1341,Z1341⟩,⟨Z2237,(R Z6912 u104 104),Z2237,Z2237⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7787 u104 104),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z679,(R Z4977 u93 93),Z679,Z679⟩,⟨(R Z1603 u93 93),(R Z5585 u93 93),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2437,(R Z7108 u28 28),Z2437,Z2437⟩,Z3505⟩,⟨⟨(R u65 Z845 65),(R (R Z5112 u84 84) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1817,(R (R Z6721 u28 28) u68 68),Z1817,Z1817⟩,⟨(R u116 Z2640 116),Z7272,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3782,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z854 65),(R Z5120 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1825,(R Z6727 u68 68),Z1825,Z1825⟩,⟨(R u116 Z2646 116),Z7279,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4194,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1123 u94 94),Z5295,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2047,(R Z6825 u68 68),Z2047,Z2047⟩,⟨Z2868,(R Z7557 u104 104),Z2868,Z2868⟩⟩,⟨⟨(R u65 Z422 65),Z4650,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1364 u28 28),(R Z5411 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2242,(R Z6927 u104 104),Z2242,Z2242⟩,⟨Z3257,(R Z7809 u104 104),Z3257,Z3257⟩⟩,⟨⟨Z691,(R Z4994 u100 100),Z691,Z691⟩,⟨(R u30 Z1609 30),Z5637,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2443,(R Z7130 u28 28),Z2443,Z2443⟩,Z3515⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3833,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z915 u90 90),(R Z5195 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u117 Z1903 117),(R Z6749 u68 68),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u116 (R Z2714 u84 84) 116),Z7370,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩⟩,⟨⟨Z297,(R Z4284 u90 90),Z297,Z297⟩,⟨(R u71 Z1158 71),(R (R Z5329 u90 90) u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2128 121),(R (R Z6851 u68 68) u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7597,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u12 Z503 12),(R Z4920 u84 84),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1388,Z5455,Z1388,Z1388⟩,⟨Z2310,(R Z6993 u28 28),Z2310,Z2310⟩,Z3337⟩,⟨⟨(R u7 Z722 7),Z5035,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1675 1),(R Z5688 u100 100),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2479 u64 64),Z7184,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3608⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3884,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z969,Z5215,Z969,Z969⟩,⟨Z1957,(R (R Z6774 u68 68) u104 104),Z1957,Z1957⟩,⟨(R u126 (R u117 Z2800 117) 126),Z7464,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4376 u93 93) u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1200,(R Z5350 u90 90),Z1200,Z1200⟩,⟨Z2189,(R (R Z6874 u68 68) u104 104),Z2189,Z2189⟩,⟨(R u57 Z3032 57),Z7698,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u12 Z557 12),(R (R Z4940 u90 90) u100 100),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5516 u93 93),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u126 Z2382 126),Z7049,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3388⟩,⟨⟨(R u12 Z770 12),(R Z5067 u84 84),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R Z1736 u42 42),Z5790,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7217 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3656⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4125 u84 84) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1077,Z5241,Z1077,Z1077⟩,⟨(R u7 Z1992 7),(R Z6798 u68 68),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2848 u53 53),(R Z7512 u28 28),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4472 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1231 u84 84),(R Z5384 u90 90),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2222,Z6895,Z2222,Z2222⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7747 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z646 u93 93),Z4963,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1578,(R Z5541 u93 93),Z1578,Z1578⟩,⟨Z2413,Z7084,Z2413,Z2413⟩,Z3447⟩,⟨⟨Z808,(R Z5093 u84 84),Z808,Z808⟩,⟨Z1788,Z5846,Z1788,Z1788⟩,⟨(R u116 Z2598 116),(R Z7250 u28 28),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3787,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z875,(R Z5141 u84 84),Z875,Z875⟩,⟨Z1833,(R Z6734 u68 68),Z1833,Z1833⟩,⟨Z2651,Z7293,Z2651,Z2651⟩⟩,⟨⟨Z267,Z4210,Z267,Z267⟩,⟨(R Z1128 u94 94),(R Z5314 u90 90),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2054,(R (R Z6834 u68 68) u104 104),Z2054,Z2054⟩,⟨Z2888,(R Z7578 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u65 Z430 65),Z4670,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1372,(R Z5420 u93 93),Z1372,Z1372⟩,⟨(R u12 Z2251 12),(R Z6936 u28 28),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7824 u104 104),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R Z701 u94 94),(R Z5001 u100 100),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1640,(R Z5655 u100 100),Z1640,Z1640⟩,⟨Z2449,Z7141,Z2449,Z2449⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3859,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z926,(R Z5200 u90 90),Z926,Z926⟩,⟨(R u117 Z1914 117),(R (R Z6754 u28 28) u68 68),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u116 (R (R Z2718 u84 84) u100 100) 116),Z7407,(R u116 (R (R Z2718 u84 84) u100 100) 116),(R u116 (R (R Z2718 u84 84) u100 100) 116)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4302 u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1167 71),(R (R Z5334 u90 90) u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u106 Z2167 106),(R Z6857 u68 68),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 Z2961 121),(R Z7613 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z538,(R Z4925 u100 100),Z538,Z538⟩,⟨Z1392,Z5474,Z1392,Z1392⟩,⟨Z2325,(R Z7011 u104 104),Z2325,Z2325⟩,Z3357⟩,⟨⟨(R u71 Z736 71),Z5040,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1695 65),(R Z5705 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2487,Z7195,Z2487,Z2487⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3931,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z982,(R (R Z5223 u93 93) u100 100),Z982,Z982⟩,⟨Z1969,(R Z6782 u68 68),Z1969,Z1969⟩,⟨(R u126 Z2809 126),Z7475,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4389 u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1206,(R (R Z5356 u90 90) u100 100),Z1206,Z1206⟩,⟨Z2200,(R Z6880 u68 68),Z2200,Z2200⟩,⟨(R u121 Z3046 121),(R Z7713 u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z4945 u90 90),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z5523 u93 93) u100 100),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u126 Z2390 126),(R Z7058 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3425⟩,⟨⟨(R u12 Z777 12),(R (R Z5075 u84 84) u90 90),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u106 Z1746 106),Z5800,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u121 Z2547 121),Z7224,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3665⟩⟩,⟨⟨⟨Z153,(R Z4130 u84 84),Z153,Z153⟩,⟨(R u30 Z1087 30),(R Z5249 u100 100),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u7 Z1997 7),(R Z6802 u68 68),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u117 Z2852 117),(R Z7522 u28 28),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R (R Z386 u68 68) u104 104),(R Z4486 u100 100),(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨Z1235,(R Z5390 u90 90),Z1235,Z1235⟩,⟨Z2226,Z6900,Z2226,Z2226⟩,⟨(R u116 Z3117 116),(R Z7751 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R Z651 u93 93),(R Z4968 u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1588,(R Z5560 u93 93),Z1588,Z1588⟩,⟨Z2426,Z7091,Z2426,Z2426⟩,Z3489⟩,⟨⟨(R u1 Z814 1),(R Z5101 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1803,(R Z6713 u68 68),Z1803,Z1803⟩,⟨(R Z2611 u122 122),(R Z7256 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3822,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z885,(R Z5159 u84 84),Z885,Z885⟩,⟨Z1871,(R Z6739 u68 68),Z1871,Z1871⟩,⟨Z2658,Z7303,Z2658,Z2658⟩⟩,⟨⟨Z287,(R Z4254 u90 90),Z287,Z287⟩,⟨(R u7 Z1137 7),(R Z5319 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z6841 u28 28) u68 68),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7588 u28 28),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u12 Z452 12),(R Z4904 u84 84),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1376,Z5432,Z1376,Z1376⟩,⟨(R u12 Z2261 12),Z6955,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3319⟩,⟨⟨Z705,Z5010,Z705,Z705⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5662 u100 100),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2453,(R Z7153 u104 104),Z2453,Z2453⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3863,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z942,(R Z5205 u90 90),Z942,Z942⟩,⟨Z1928,(R Z6758 u68 68),Z1928,Z1928⟩,⟨(R u117 Z2758 117),Z7440,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4322 u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1174 71),(R (R Z5339 u90 90) u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u106 Z2175 106),(R Z6862 u68 68),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z3018,(R Z7633 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R Z544 u76 76),Z4930,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5493,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2339,Z7038,Z2339,Z2339⟩,Z3375⟩,⟨⟨(R u71 Z745 71),Z5048,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1703 65),Z5732,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2504 u104 104) u128 128),Z7203,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4059 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1023,(R Z5229 u93 93),Z1023,Z1023⟩,⟨Z1975,(R Z6787 u68 68),Z1975,Z1975⟩,⟨(R u126 Z2816 126),(R Z7491 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4414 u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1212,(R (R Z5361 u90 90) u100 100),Z1212,Z1212⟩,⟨Z2209,Z6887,Z2209,Z2209⟩,⟨(R u121 Z3056 121),Z7727,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z599,(R Z4950 u90 90),Z599,Z599⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5530 u93 93) u100 100),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2401,Z7069,Z2401,Z2401⟩,Z3433⟩,⟨⟨Z794,(R (R Z5080 u84 84) u90 90),Z794,Z794⟩,⟨(R Z1761 u100 100),Z5810,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2560,Z7234,Z2560,Z2560⟩,Z3690⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4146 u84 84),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1106,Z5277,Z1106,Z1106⟩,⟨(R u71 Z2021 71),(R Z6810 u68 68),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2856,(R Z7528 u28 28),Z2856,Z2856⟩⟩,⟨⟨(R u1 Z396 1),Z4526,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1277 121),(R Z5395 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2234,Z6909,Z2234,Z2234⟩,⟨Z3211,(R Z7763 u28 28),Z3211,Z3211⟩⟩,⟨⟨Z657,(R Z4973 u93 93),Z657,Z657⟩,⟨(R Z1600 u93 93),(R Z5565 u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2430,(R Z7102 u104 104),Z2430,Z2430⟩,Z3500⟩,⟨⟨(R u1 Z827 1),(R (R Z5106 u84 84) u93 93),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1814 u100 100),(R Z6717 u68 68),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2632,Z7266,Z2632,Z2632⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3826,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5180 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1894 u53 53),(R (R Z6743 u68 68) u104 104),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u116 Z2694 116),(R Z7322 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z293,(R (R Z4266 u90 90) u100 100),Z293,Z293⟩,⟨(R u7 Z1145 7),(R Z5324 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2121 121),(R (R Z6845 u28 28) u68 68),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u116 Z2917 116),(R (R Z7592 u28 28) u104 104),(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨Z493,(R (R Z4909 u84 84) u100 100),Z493,Z493⟩,⟨Z1384,Z5440,Z1384,Z1384⟩,⟨Z2274,(R Z6972 u28 28),Z2274,Z2274⟩,Z3326⟩,⟨⟨(R u7 Z714 7),Z5024,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1663 1),(R Z5679 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2463,(R Z7163 u104 104),Z2463,Z2463⟩,Z3568⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3880,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z964 u84 84),Z5209,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6764 u68 68),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7450 u28 28),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u71 Z324 71),Z4350,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1189,(R Z5344 u90 90),Z1189,Z1189⟩,⟨(R (R u106 Z2185 106) u122 122),(R Z6866 u68 68),(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨(R u57 Z3022 57),(R Z7688 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u12 Z550 12),Z4936,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5512 u93 93),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2346 u125 125),Z7044,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3382⟩,⟨⟨(R u71 Z751 71),(R Z5060 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1724,Z5737,Z1724,Z1724⟩,⟨(R u57 Z2509 57),(R Z7210 u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3647⟩⟩,⟨⟨⟨Z88,Z4078,Z88,Z88⟩,⟨(R Z1049 u53 53),(R Z5234 u93 93),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1984 7),(R Z6794 u68 68),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2832,Z7497,Z2832,Z2832⟩⟩,⟨⟨(R u7 Z340 7),Z4450,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1224,(R Z5368 u90 90),Z1224,Z1224⟩,⟨Z2217,(R Z6891 u28 28),Z2217,Z2217⟩,⟨(R u121 Z3060 121),(R Z7742 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z623,Z4957,Z623,Z623⟩,⟨Z1560,(R Z5535 u93 93),Z1560,Z1560⟩,⟨Z2408,(R Z7077 u104 104),Z2408,Z2408⟩,Z3441⟩,⟨⟨Z804,(R (R Z5085 u84 84) u90 90),Z804,Z804⟩,⟨Z1771,Z5831,Z1771,Z1771⟩,⟨(R (R Z2584 u52 52) u58 58),Z7244,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3696⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4178 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1114,Z5284,Z1114,Z1114⟩,⟨Z2036,(R Z6815 u68 68),Z2036,Z2036⟩,⟨(R u117 Z2863 117),Z7543,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u1 Z404 1),Z4610,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1355,(R Z5402 u90 90),Z1355,Z1355⟩,⟨Z2238,Z6913,Z2238,Z2238⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7798 u104 104),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z680,(R Z4978 u93 93),Z680,Z680⟩,⟨Z1604,Z5607,Z1604,Z1604⟩,⟨Z2438,Z7114,Z2438,Z2438⟩,Z3506⟩,⟨⟨(R u65 Z847 65),(R (R Z5113 u84 84) u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1819,(R Z6723 u68 68),Z1819,Z1819⟩,⟨(R u116 Z2642 116),(R Z7273 u104 104),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3783,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z856 65),(R Z5121 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1827,(R Z6731 u68 68),Z1827,Z1827⟩,⟨(R u116 Z2647 116),(R Z7283 u104 104),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4199 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1124 u94 94),Z5300,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2048,(R (R Z6829 u28 28) u68 68),Z2048,Z2048⟩,⟨Z2869,(R Z7558 u104 104),Z2869,Z2869⟩⟩,⟨⟨(R u65 Z424 65),Z4654,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1368,(R Z5415 u90 90),Z1368,Z1368⟩,⟨Z2247,Z6928,Z2247,Z2247⟩,⟨(R (R Z3258 u125 125) u128 128),Z7812,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z693,(R Z4995 u100 100),Z693,Z693⟩,⟨Z1614,Z5638,Z1614,Z1614⟩,⟨Z2444,(R (R Z7132 u28 28) u104 104),Z2444,Z2444⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3835,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5196 u90 90) u100 100),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u117 Z1905 117),(R Z6750 u68 68),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u116 (R (R Z2715 u84 84) u100 100) 116),Z7398,(R u116 (R (R Z2715 u84 84) u100 100) 116),(R u116 (R (R Z2715 u84 84) u100 100) 116)⟩⟩,⟨⟨Z298,(R Z4286 u90 90),Z298,Z298⟩,⟨(R u71 Z1161 71),(R (R Z5331 u90 90) u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u106 Z2163 106),(R Z6852 u68 68),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 Z2955 121),Z7605,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z519,(R Z4921 u90 90),Z519,Z519⟩,⟨Z1389,Z5457,Z1389,Z1389⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6995 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3351⟩,⟨⟨(R u7 Z723 7),Z5036,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1689 65),(R Z5691 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7188,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3610⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3885,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z971,Z5216,Z971,Z971⟩,⟨Z1959,(R Z6775 u68 68),Z1959,Z1959⟩,⟨(R u126 (R u117 Z2803 117) 126),Z7465,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4378 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1201,(R Z5351 u90 90),Z1201,Z1201⟩,⟨Z2194,(R (R Z6875 u68 68) u104 104),Z2194,Z2194⟩,⟨(R u57 Z3033 57),Z7705,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u12 Z559 12),(R Z4941 u90 90),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5519 u93 93),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u126 Z2384 126),Z7050,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3390⟩,⟨⟨(R u12 Z771 12),(R Z5072 u84 84),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R Z1737 u42 42),Z5791,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u121 Z2541 121),Z7220,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3658⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4126 u84 84) u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1079,Z5242,Z1079,Z1079⟩,⟨(R u7 Z1993 7),(R Z6799 u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2849 u53 53),Z7513,(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4477 u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1232,(R Z5385 u90 90),Z1232,Z1232⟩,⟨Z2223,(R Z6896 u104 104),Z2223,Z2223⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7748 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z647,Z4965,Z647,Z647⟩,⟨Z1579,(R Z5551 u93 93),Z1579,Z1579⟩,⟨Z2418,(R Z7085 u28 28),Z2418,Z2418⟩,Z3449⟩,⟨⟨(R Z809 u76 76),(R Z5094 u84 84),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1790,Z5850,Z1790,Z1790⟩,⟨(R u116 Z2599 116),(R (R Z7252 u28 28) u104 104),(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3818,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z877,(R Z5145 u84 84),Z877,Z877⟩,⟨Z1836,(R Z6735 u68 68),Z1836,Z1836⟩,⟨Z2655,Z7294,Z2655,Z2655⟩⟩,⟨⟨Z268,Z4218,Z268,Z268⟩,⟨Z1129,(R (R Z5315 u90 90) u100 100),Z1129,Z1129⟩,⟨Z2055,(R Z6835 u68 68),Z2055,Z2055⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7580,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4686,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1373,(R Z5424 u93 93),Z1373,Z1373⟩,⟨(R u12 Z2252 12),(R Z6941 u104 104),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R Z3263 u125 125),Z7827,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R Z702 u94 94),Z5005,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1649,(R Z5656 u100 100),Z1649,Z1649⟩,⟨Z2450,Z7145,Z2450,Z2450⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3860,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z938,(R Z5201 u90 90),Z938,Z938⟩,⟨Z1919,(R Z6755 u68 68),Z1919,Z1919⟩,⟨(R u117 Z2748 117),Z7412,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4306 u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1169 71),(R (R Z5335 u90 90) u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u106 Z2169 106),(R (R Z6858 u68 68) u104 104),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u121 Z2962 121),Z7614,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z540 u76 76),Z4926,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1393,Z5476,Z1393,Z1393⟩,⟨Z2332,(R Z7017 u104 104),Z2332,Z2332⟩,Z3359⟩,⟨⟨(R u71 Z739 71),Z5041,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1698 65),Z5722,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2493,(R Z7197 u104 104),Z2493,Z2493⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3939,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5226 u93 93),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R Z1971 u104 104),(R (R Z6783 u28 28) u68 68),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u126 Z2812 126),(R Z7479 u104 104),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4390 u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1207,(R (R Z5357 u90 90) u100 100),Z1207,Z1207⟩,⟨Z2202,Z6884,Z2202,Z2202⟩,⟨(R u121 Z3047 121),Z7714,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R Z4946 u90 90),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R Z5526 u93 93) u100 100),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u126 (R u106 Z2391 106) 126),(R Z7063 u104 104),(R u126 (R u106 Z2391 106) 126),(R u126 (R u106 Z2391 106) 126)⟩,Z3427⟩,⟨⟨Z782,(R (R (R Z5076 u84 84) u90 90) u100 100),Z782,Z782⟩,⟨(R u106 Z1755 106),Z5801,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u121 Z2548 121),Z7227,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3670⟩⟩,⟨⟨⟨(R u12 Z155 12),(R Z4131 u84 84),(R u12 Z155 12),(R u12 Z155 12)⟩,⟨Z1088,(R Z5251 u100 100),Z1088,Z1088⟩,⟨(R u71 Z2016 71),(R Z6803 u68 68),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u117 Z2853 117),(R Z7524 u28 28),(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨Z387,(R Z4490 u100 100),Z387,Z387⟩,⟨(R u57 Z1239 57),(R Z5391 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2228,Z6903,Z2228,Z2228⟩,⟨(R (R Z3120 u122 122) u128 128),(R (R Z7754 u28 28) u104 104),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨Z652,(R Z4970 u93 93),Z652,Z652⟩,⟨Z1589,(R Z5561 u93 93),Z1589,Z1589⟩,⟨Z2427,Z7092,Z2427,Z2427⟩,Z3491⟩,⟨⟨(R u1 Z817 1),(R (R Z5102 u84 84) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1805,(R Z6714 u68 68),Z1805,Z1805⟩,⟨Z2613,Z7258,Z2613,Z2613⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3823,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z887,(R Z5172 u84 84),Z887,Z887⟩,⟨Z1873,(R Z6740 u68 68),Z1873,Z1873⟩,⟨Z2659,Z7308,Z2659,Z2659⟩⟩,⟨⟨Z288,(R Z4256 u90 90),Z288,Z288⟩,⟨(R u7 Z1139 7),(R Z5320 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R (R Z6842 u28 28) u68 68),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u116 Z2905 116),(R Z7589 u28 28),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u106 Z473 106),(R (R Z4905 u84 84) u90 90),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1378,Z5434,Z1378,Z1378⟩,⟨(R u12 Z2262 12),Z6956,(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3321⟩,⟨⟨(R u7 Z707 7),Z5021,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5672 u100 100),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2454,Z7154,Z2454,Z2454⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3866,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z943,(R Z5206 u90 90),Z943,Z943⟩,⟨Z1931,(R (R Z6759 u68 68) u104 104),Z1931,Z1931⟩,⟨(R u117 Z2761 117),(R Z7445 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z320 71),Z4334,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1175 71),(R (R Z5340 u90 90) u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u106 Z2177 106),(R Z6863 u68 68),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z3019 57),Z7639,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z545,Z4931,Z545,Z545⟩,⟨(R (R Z1443 u76 76) u90 90),Z5502,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R Z2342 u125 125),Z7039,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3376⟩,⟨⟨(R u71 Z746 71),(R (R Z5057 u84 84) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1704 65),Z5733,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2505 u104 104) u128 128),Z7204,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4060 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1044,(R Z5230 u93 93),Z1044,Z1044⟩,⟨(R Z1976 u104 104),(R (R Z6788 u68 68) u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u126 Z2818 126),Z7492,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4422 u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1217,(R (R Z5362 u90 90) u100 100),Z1217,Z1217⟩,⟨Z2210,Z6888,Z2210,Z2210⟩,⟨(R u121 Z3057 121),(R (R Z7736 u28 28) u104 104),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z615,(R Z4951 u90 90),Z615,Z615⟩,⟨Z1553,(R (R Z5531 u93 93) u100 100),Z1553,Z1553⟩,⟨Z2402,(R Z7072 u28 28),Z2402,Z2402⟩,Z3434⟩,⟨⟨Z798,(R (R Z5081 u84 84) u90 90),Z798,Z798⟩,⟨Z1765,Z5817,Z1765,Z1765⟩,⟨Z2570,(R Z7238 u28 28),Z2570,Z2570⟩,Z3691⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4154 u84 84),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1108,Z5278,Z1108,Z1108⟩,⟨(R u71 Z2022 71),(R Z6811 u68 68),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2859,Z7535,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z398 1),Z4542,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5396 u90 90),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2235,Z6910,Z2235,Z2235⟩,⟨Z3231,Z7769,Z3231,Z3231⟩⟩,⟨⟨Z663,(R Z4974 u93 93),Z663,Z663⟩,⟨(R Z1601 u93 93),(R Z5571 u93 93),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2433,Z7104,Z2433,Z2433⟩,Z3501⟩,⟨⟨(R u65 Z840 65),(R (R Z5107 u84 84) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1815 u100 100),(R Z6719 u68 68),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2633,(R Z7267 u104 104),Z2633,Z2633⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3829,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5182 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1895 u53 53),(R Z6744 u68 68),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u116 Z2697 116),(R Z7354 u28 28),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z294,(R Z4270 u90 90),Z294,Z294⟩,⟨(R u7 Z1146 7),(R Z5326 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2123 121),(R (R Z6847 u28 28) u68 68),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z7593 u28 28),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R u12 Z496 12),(R Z4914 u84 84),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1385,(R Z5443 u100 100),Z1385,Z1385⟩,⟨(R u106 Z2280 106),Z6978,(R u106 Z2280 106),(R u106 Z2280 106)⟩,Z3328⟩,⟨⟨(R u7 Z716 7),Z5029,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1666 1),(R Z5680 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2472,(R Z7164 u104 104),Z2472,Z2472⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3881,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z966 u84 84),(R Z5210 u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z6769 u28 28) u68 68),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z7452 u28 28),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u71 Z325 71),Z4358,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1193,(R Z5346 u90 90),Z1193,Z1193⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z6868 u68 68),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R u57 Z3029 57),(R Z7689 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u12 Z551 12),(R Z4937 u90 90),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u30 Z1455 30),(R Z5513 u93 93),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R Z2347 u125 125),Z7045,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3384⟩,⟨⟨Z754,(R (R Z5061 u84 84) u100 100),Z754,Z754⟩,⟨Z1725,Z5740,Z1725,Z1725⟩,⟨(R u57 Z2521 57),Z7211,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3649⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4086,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u117 Z1056 117),Z5236,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1986 7),(R Z6795 u68 68),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2833,(R Z7502 u28 28),Z2833,Z2833⟩⟩,⟨⟨(R u7 Z341 7),Z4458,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1228,(R Z5370 u90 90),Z1228,Z1228⟩,⟨Z2219,Z6892,Z2219,Z2219⟩,⟨Z3071,(R (R Z7743 u28 28) u104 104),Z3071,Z3071⟩⟩,⟨⟨Z625,Z4959,Z625,Z625⟩,⟨Z1566,(R Z5537 u93 93),Z1566,Z1566⟩,⟨Z2409,Z7078,Z2409,Z2409⟩,Z3443⟩,⟨⟨(R Z805 u76 76),(R (R Z5086 u84 84) u90 90),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1773,Z5838,Z1773,Z1773⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7245,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3716⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4182 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1115,Z5289,Z1115,Z1115⟩,⟨Z2041,(R Z6818 u68 68),Z2041,Z2041⟩,⟨(R u117 Z2864 117),(R Z7547 u104 104),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4614,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1358,(R Z5405 u90 90),Z1358,Z1358⟩,⟨Z2239,Z6918,Z2239,Z2239⟩,⟨Z3254,Z7799,Z3254,Z3254⟩⟩,⟨⟨Z682,Z4985,Z682,Z682⟩,⟨(R Z1605 u93 93),Z5631,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2439,(R Z7118 u28 28),Z2439,Z2439⟩,Z3508⟩,⟨⟨(R u65 Z849 65),(R (R Z5114 u84 84) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1820,(R Z6724 u68 68),Z1820,Z1820⟩,⟨(R u116 Z2643 116),Z7274,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3784,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z859,(R Z5126 u84 84),Z859,Z859⟩,⟨Z1829,(R Z6732 u68 68),Z1829,Z1829⟩,⟨(R u116 Z2648 116),(R Z7284 u104 104),(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4200 u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1126 u94 94),Z5302,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2052,(R Z6831 u68 68),Z2052,Z2052⟩,⟨Z2876,Z7561,Z2876,Z2876⟩⟩,⟨⟨(R u65 Z427 65),Z4662,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1369,(R Z5416 u90 90),Z1369,Z1369⟩,⟨Z2248,Z6932,Z2248,Z2248⟩,⟨(R (R Z3259 u125 125) u128 128),Z7819,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z696,(R Z4999 u100 100),Z696,Z696⟩,⟨Z1637,Z5640,Z1637,Z1637⟩,⟨Z2446,(R Z7133 u28 28),Z2446,Z2446⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3854,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z917,(R Z5197 u90 90),Z917,Z917⟩,⟨Z1908,(R Z6751 u68 68),Z1908,Z1908⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z7400,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4292 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1163 71),(R (R Z5332 u90 90) u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u106 Z2164 106),(R Z6853 u68 68),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2956 121),(R Z7607 u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z531,Z4922,Z531,Z531⟩,⟨Z1390,Z5461,Z1390,Z1390⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z6996 u28 28) u104 104),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3352⟩,⟨⟨(R u7 Z725 7),Z5037,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1692 65),(R Z5692 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2481,Z7191,Z2481,Z2481⟩,Z3611⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3899,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z973,Z5221,Z973,Z973⟩,⟨Z1960,(R Z6779 u68 68),Z1960,Z1960⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z7469 u104 104),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4380 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1203,(R (R Z5352 u90 90) u100 100),Z1203,Z1203⟩,⟨Z2196,(R (R Z6877 u68 68) u104 104),Z2196,Z2196⟩,⟨(R u57 Z3034 57),Z7706,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u12 Z561 12),(R Z4943 u90 90),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5520 u93 93),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u126 (R u106 Z2386 106) 126),Z7054,(R u126 (R u106 Z2386 106) 126),(R u126 (R u106 Z2386 106) 126)⟩,Z3422⟩,⟨⟨Z773,(R (R Z5073 u84 84) u90 90),Z773,Z773⟩,⟨(R u106 Z1743 106),Z5796,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u121 Z2542 121),(R Z7222 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3661⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4127 u84 84) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1082,Z5246,Z1082,Z1082⟩,⟨(R u7 Z1995 7),(R Z6800 u68 68),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2850,Z7515,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z363 71),(R Z4478 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1233 u84 84),(R Z5387 u90 90),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2224,Z6897,Z2224,Z2224⟩,⟨(R u116 Z3105 116),(R (R Z7749 u28 28) u104 104),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R Z649 u93 93),(R Z4966 u93 93),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1585,(R Z5554 u93 93),Z1585,Z1585⟩,⟨Z2423,Z7088,Z2423,Z2423⟩,Z3469⟩,⟨⟨(R Z810 u76 76),(R Z5095 u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1791,Z5856,Z1791,Z1791⟩,⟨(R u116 Z2602 116),(R Z7253 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3820,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z879,(R Z5157 u84 84),Z879,Z879⟩,⟨(R Z1839 u52 52),(R Z6737 u68 68),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2656,(R Z7297 u28 28),Z2656,Z2656⟩⟩,⟨⟨Z269,Z4242,Z269,Z269⟩,⟨(R u7 Z1132 7),(R Z5316 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2083,(R (R Z6839 u28 28) u68 68),Z2083,Z2083⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7581,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z436,Z4698,Z436,Z436⟩,⟨Z1374,(R Z5426 u93 93),Z1374,Z1374⟩,⟨Z2259,Z6942,Z2259,Z2259⟩,⟨Z3317,(R Z7843 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R Z703 u94 94),Z5007,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1653 u94 94),(R Z5658 u100 100),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2451,Z7146,Z2451,Z2451⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3861,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z940,(R Z5202 u90 90),Z940,Z940⟩,⟨Z1924,(R Z6756 u68 68),Z1924,Z1924⟩,⟨(R u117 Z2755 117),(R Z7413 u28 28),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4310 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1171 71),(R (R Z5337 u90 90) u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u106 Z2171 106),(R Z6859 u68 68),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 Z2963 121),(R Z7623 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z541 u76 76),Z4928,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1427,Z5480,Z1427,Z1427⟩,⟨Z2334,Z7018,Z2334,Z2334⟩,Z3372⟩,⟨⟨(R u71 Z740 71),Z5044,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1700 65),Z5725,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2501 u104 104) u128 128),Z7198,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3947,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5227 u93 93),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R Z1972 u104 104),(R Z6785 u68 68),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u126 Z2813 126),Z7483,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z334,(R Z4403 u93 93),Z334,Z334⟩,⟨Z1208,(R (R Z5358 u90 90) u100 100),Z1208,Z1208⟩,⟨Z2204,Z6885,Z2204,Z2204⟩,⟨(R u121 Z3048 121),Z7715,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R Z4947 u90 90),(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5527 u93 93) u100 100),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u126 (R u106 Z2393 106) 126),Z7064,(R u126 (R u106 Z2393 106) 126),(R u126 (R u106 Z2393 106) 126)⟩,Z3428⟩,⟨⟨Z787,(R (R Z5077 u84 84) u90 90),Z787,Z787⟩,⟨(R u106 Z1756 106),Z5802,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7228 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3672⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z4138 u84 84),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1103,Z5261,Z1103,Z1103⟩,⟨(R u71 Z2018 71),(R Z6805 u68 68),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u117 Z2854 117),(R (R Z7526 u28 28) u104 104),(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4494 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1248 57),(R Z5392 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2230,Z6905,Z2230,Z2230⟩,⟨(R u126 Z3207 126),(R (R Z7759 u28 28) u104 104),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z653,(R Z4971 u93 93),Z653,Z653⟩,⟨Z1597,(R Z5563 u93 93),Z1597,Z1597⟩,⟨Z2428,Z7096,Z2428,Z2428⟩,Z3495⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5103 u84 84) u93 93) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1808,(R Z6715 u68 68),Z1808,Z1808⟩,⟨Z2626,Z7261,Z2626,Z2626⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3824,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z897,(R Z5175 u84 84),Z897,Z897⟩,⟨Z1876,(R Z6741 u68 68),Z1876,Z1876⟩,⟨Z2665,Z7309,Z2665,Z2665⟩⟩,⟨⟨Z290,(R (R Z4259 u90 90) u93 93),Z290,Z290⟩,⟨(R u7 Z1141 7),(R Z5321 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R (R Z6843 u28 28) u68 68) u104 104),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z2908,(R Z7590 u28 28),Z2908,Z2908⟩⟩,⟨⟨(R u106 Z484 106),(R (R Z4907 u84 84) u93 93),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1379,Z5436,Z1379,Z1379⟩,⟨(R u106 Z2269 106),(R Z6961 u28 28),(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3322⟩,⟨⟨(R u7 Z710 7),Z5022,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5673 u100 100),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2459,Z7155,Z2459,Z2459⟩,Z3550⟩⟩,⟨⟨⟨Z35,Z3868,Z35,Z35⟩,⟨Z954,(R Z5207 u90 90),Z954,Z954⟩,⟨Z1937,(R Z6760 u68 68),Z1937,Z1937⟩,⟨(R u117 Z2764 117),(R Z7446 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z321 71),Z4342,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1182,(R Z5341 u90 90),Z1182,Z1182⟩,⟨(R u106 Z2180 106),(R (R Z6864 u68 68) u104 104),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z3020 57),(R (R Z7647 u28 28) u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u12 Z547 12),Z4932,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5509 u93 93) u100 100),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R Z2344 u125 125),Z7040,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3378⟩,⟨⟨(R u71 Z748 71),(R Z5058 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1706,Z5735,Z1706,Z1706⟩,⟨(R (R Z2506 u104 104) u128 128),(R Z7205 u28 28),(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4067 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1046 u53 53),(R Z5232 u93 93),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1977,(R Z6789 u68 68),Z1977,Z1977⟩,⟨Z2825,Z7494,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z338 7),Z4434,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1222,(R Z5365 u90 90),Z1222,Z1222⟩,⟨Z2212,Z6889,Z2212,Z2212⟩,⟨(R u121 Z3058 121),(R Z7740 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z620,(R Z4952 u93 93),Z620,Z620⟩,⟨Z1554,(R Z5533 u93 93),Z1554,Z1554⟩,⟨Z2404,Z7074,Z2404,Z2404⟩,Z3437⟩,⟨⟨Z799,(R (R Z5082 u84 84) u90 90),Z799,Z799⟩,⟨Z1767,Z5818,Z1767,Z1767⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7241,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3692⟩⟩,⟨⟨⟨Z164,(R Z4162 u84 84),Z164,Z164⟩,⟨Z1109,Z5279,Z1109,Z1109⟩,⟨(R u71 Z2023 71),(R (R Z6813 u68 68) u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2860,Z7539,Z2860,Z2860⟩⟩,⟨⟨(R u1 Z401 1),Z4594,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5397 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2236,Z6911,Z2236,Z2236⟩,⟨(R (R Z3232 u61 61) u64 64),Z7778,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u30 Z666 30),(R Z4976 u93 93),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R Z1602 u93 93),(R Z5580 u93 93),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2435,Z7107,Z2435,Z2435⟩,Z3503⟩,⟨⟨(R u65 Z843 65),(R (R Z5110 u84 84) u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1816 u100 100),(R Z6720 u68 68),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R Z2635 u52 52),Z7268,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3830,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z913 u84 84),(R Z5193 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1897 u53 53),(R Z6745 u68 68),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u116 Z2703 116),(R Z7355 u28 28),(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨Z295,(R Z4278 u90 90),Z295,Z295⟩,⟨(R u7 Z1148 7),(R (R Z5327 u90 90) u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2125 121),(R Z6848 u68 68),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2939 57),(R Z7594 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u12 Z499 12),(R Z4915 u84 84),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1386,(R Z5447 u100 100),Z1386,Z1386⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z6982 u28 28),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,Z3333⟩,⟨⟨(R u7 Z719 7),Z5030,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1672 1),(R Z5684 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7167,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3882,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z967 u84 84),Z5211,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1955,(R Z6771 u68 68),Z1955,Z1955⟩,⟨(R (R u117 Z2770 117) u125 125),Z7461,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u71 Z326 71),Z4362,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1195,(R Z5347 u90 90),Z1195,Z1195⟩,⟨(R (R u106 Z2187 106) u122 122),(R (R Z6869 u68 68) u104 104),(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R u57 Z3030 57),(R Z7690 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u12 Z553 12),(R (R Z4938 u90 90) u93 93),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1461,(R Z5514 u93 93),Z1461,Z1461⟩,⟨(R u126 Z2377 126),Z7046,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3385⟩,⟨⟨Z758,(R Z5065 u84 84),Z758,Z758⟩,⟨(R Z1734 u42 42),Z5744,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u57 Z2522 57),Z7212,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4094,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1070 u93 93),Z5238,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1987 7),(R (R Z6796 u28 28) u68 68),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2834,Z7503,Z2834,Z2834⟩⟩,⟨⟨(R u7 Z342 7),Z4467,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1229 u84 84),(R Z5382 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2220,Z6893,Z2220,Z2220⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7744 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z629,Z4960,Z629,Z629⟩,⟨Z1569,(R Z5539 u93 93),Z1569,Z1569⟩,⟨Z2411,Z7082,Z2411,Z2411⟩,Z3445⟩,⟨⟨(R Z806 u76 76),(R (R Z5087 u84 84) u90 90),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1779,Z5842,Z1779,Z1779⟩,⟨(R u116 Z2589 116),(R Z7248 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3719⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4191 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1118,Z5292,Z1118,Z1118⟩,⟨Z2042,(R (R Z6819 u28 28) u68 68),Z2042,Z2042⟩,⟨(R u117 Z2865 117),Z7548,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4618,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1361,(R Z5407 u90 90),Z1361,Z1361⟩,⟨Z2240,Z6919,Z2240,Z2240⟩,⟨Z3255,Z7800,Z3255,Z3255⟩⟩,⟨⟨Z683,Z4989,Z683,Z683⟩,⟨Z1606,Z5632,Z1606,Z1606⟩,⟨Z2440,(R Z7128 u28 28),Z2440,Z2440⟩,Z3509⟩,⟨⟨(R u65 Z851 65),(R Z5118 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1822,(R Z6725 u68 68),Z1822,Z1822⟩,⟨(R u116 Z2644 116),Z7275,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3776⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32614 ok32614)
