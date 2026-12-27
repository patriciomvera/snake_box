import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s41221 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3441003) (lf 1071984268622544976) (lf 90117)) (node (lf 15235080355) (lf 119857237147676) (lf 15235080355) (lf 15235080355)) (node (lf 13758980237) (lf 8265123232001670463546) (lf 13758980237) (lf 13758980237)) (node (lf 69826438291535) (lf 6051252709085342334988) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 647199) (lf 963856091224653852) (lf 647199) (lf 647199)) (node (lf 11879686309) (lf 1080987063388209192) (lf 11879686309) (lf 11879686309)) (node (lf 14295916693) (lf 136355146301546) (lf 14295916693) (lf 14295916693)) (node (lf 16712130775) (lf 7453277320681902964756) (lf 16712130775) (lf 16712130775))) (node (node (lf 116558702772373) (lf 16643981323) (lf 116558702772373) (lf 116558702772373)) (node (lf 101717107957911) (lf 9150566939844758159404) (lf 101717107957911) (lf 101717107957911)) (node (lf 69825498701911) (lf 9150639029324633423974) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326217) (lf 936849887898239002) (lf 3326217) (lf 3326217))) (node (node (lf 18143888187405) (lf 8412490000317058220056) (lf 18143888187405) (lf 18143888187405)) (node (lf 1630403) (lf 1026943867054456884) (lf 1630403) (lf 1630403)) (node (lf 127558718603428) (lf 1071944679626637320) (lf 127558718603428) (lf 127558718603428)) (node (lf 3547567) (lf 936849888703545382) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597603) (lf 3506547) (lf 1597603) (lf 1597603)) (node (lf 15302172834) (lf 981879282806915112) (lf 15302172834) (lf 15302172834)) (node (lf 53331750395977) (lf 119860458373196) (lf 53331750395977) (lf 53331750395977)) (node (lf 1080995317913796782) (lf 1044926382410612748) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 3288473609) (lf 128649974317063) (lf 3288473609) (lf 3288473609)) (node (lf 1433767) (lf 963864884029063212) (lf 1433767) (lf 1433767)) (node (lf 14430036119) (lf 1080983764853276744) (lf 14430036119) (lf 14430036119)) (node (lf 16712130745) (lf 7674755343157132083220) (lf 16712130745) (lf 16712130745))) (node (node (lf 6715326495144419672198) (lf 1080980467862077524) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653868811560468630) (lf 1080963973643681844) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245099679) (lf 936825693675814920) (lf 122610245099679) (lf 122610245099679)) (node (lf 3293461) (lf 7674593220167616217120) (lf 3293461) (lf 3293461))) (node (node (lf 2080595991) (lf 131951596797976) (lf 2080595991) (lf 2080595991)) (node (lf 15302557900) (lf 9150422830154240180278) (lf 15302557900) (lf 15302557900)) (node (lf 131407277777063) (lf 999895880608120840) (lf 131407277777063) (lf 131407277777063)) (node (lf 3375437) (lf 855785096081817648) (lf 3375437) (lf 3375437)))) (node (node (node (lf 22541666164741) (lf 3473791) (lf 22541666164741) (lf 22541666164741)) (node (lf 127005875298467) (lf 1053944574500093992) (lf 127005875298467) (lf 127005875298467)) (node (lf 131956429430988) (lf 139652204838996) (lf 131956429430988) (lf 131956429430988)) (node (lf 16175145169) (lf 8191264172823892541452) (lf 16175145169) (lf 16175145169))) (node (node (lf 5570207763) (lf 12214919222) (lf 5570207763) (lf 5570207763)) (node (lf 132503030849709) (lf 7896044227642150830124) (lf 132503030849709) (lf 132503030849709)) (node (lf 16711950549) (lf 8855419052257054507084) (lf 16711950549) (lf 16711950549)) (node (lf 17114587327) (lf 7305649325995941199894) (lf 17114587327) (lf 17114587327))) (node (node (lf 101715631349911) (lf 1053965467167572064) (lf 101715631349911) (lf 101715631349911)) (node (lf 483373) (lf 16643981364) (lf 483373) (lf 483373)) (node (lf 15101321377) (lf 127553281097736) (lf 15101321377) (lf 15101321377)) (node (lf 3211553) (lf 7674755349754201849888) (lf 3211553) (lf 3211553))) (node (node (lf 8191210140627843104918) (lf 9150566928849641881624) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 126458200121478) (lf 9371864823832450269238) (lf 126458200121478) (lf 126458200121478)) (node (lf 9076870067985174806694) (lf 999907975236206600) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3539285) (lf 999903583229689918) (lf 3539285) (lf 3539285)))) (node (node (node (lf 81000833945388945089052676) (lf 83571943997464) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12550774947) (lf 1053954470104891432) (lf 12550774947) (lf 12550774947)) (node (lf 14295916739) (lf 125359358771296) (lf 14295916739) (lf 14295916739)) (node (lf 1859763) (lf 828750302298767380) (lf 1859763) (lf 1859763))) (node (node (lf 29139004497941) (lf 14227767303) (lf 29139004497941) (lf 29139004497941)) (node (lf 837769598262853778) (lf 918828887084433452) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1558297154224209946) (lf 9372062999808240975958) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3227907) (lf 8191210135125922136086) (lf 3227907) (lf 3227907))) (node (node (lf 120407060603027) (lf 702645109585575960) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015911309471) (lf 1035944469373550644) (lf 105015911309471) (lf 105015911309471)) (node (lf 15772475619) (lf 101165404733448) (lf 15772475619) (lf 15772475619)) (node (lf 3309873) (lf 1071957877390688292) (lf 3309873) (lf 3309873))) (node (node (lf 725166411895472272) (lf 1144000075715117084) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 129206375243971) (lf 126456320278586) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407411962059) (lf 6124985642184786214924) (lf 131407411962059) (lf 131407411962059)) (node (lf 3408225) (lf 130857454469230) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 155659) (lf 3285391) (lf 155659) (lf 155659)) (node (lf 29139809902627) (lf 128653330300956) (lf 29139809902627) (lf 29139809902627)) (node (lf 5436465223) (lf 14227767368) (lf 5436465223) (lf 5436465223)) (node (lf 110621361578709332299202606) (lf 7453205258689818394636) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1302673) (lf 3489988615) (lf 1302673) (lf 1302673)) (node (lf 96768634421388) (lf 1080990361923141672) (lf 96768634421388) (lf 96768634421388)) (node (lf 52232641372183) (lf 139654620758136) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114783927) (lf 891813891221798932) (lf 17114783927) (lf 17114783927))) (node (node (lf 47832447000599) (lf 117653516124167) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802102669479) (lf 9371954890327439704108) (lf 135802102669479) (lf 135802102669479)) (node (lf 69825364451415) (lf 9372063010803357253738) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260685) (lf 7674737332057157451802) (lf 3260685) (lf 3260685))) (node (node (lf 86322065875085) (lf 1026904284635496472) (lf 86322065875085) (lf 86322065875085)) (node (lf 13624729795) (lf 1144037459110920244) (lf 13624729795) (lf 13624729795)) (node (lf 65428391780423) (lf 792724797103849480) (lf 65428391780423) (lf 65428391780423)) (node (lf 3260743) (lf 7305766428382346068006) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2483101701) (lf 3424633) (lf 2483101701) (lf 2483101701)) (node (lf 30239321546787) (lf 112155286732840) (lf 30239321546787) (lf 30239321546787)) (node (lf 62128917192777) (lf 128656551526476) (lf 62128917192777) (lf 62128917192777)) (node (lf 1974385) (lf 8191147079233580695564) (lf 1974385) (lf 1974385))) (node (node (lf 5436219409) (lf 11543085063) (lf 5436219409) (lf 5436219409)) (node (lf 16040452263) (lf 1053936877918650412) (lf 16040452263) (lf 16040452263)) (node (lf 118211661586583) (lf 1053968763756265544) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712016057) (lf 8781587009179482718228) (lf 16712016057) (lf 16712016057))) (node (node (lf 7896026205551422750854) (lf 1035945571099918422) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 136351858475160) (lf 1026922976333217844) (lf 136351858475160) (lf 136351858475160)) (node (lf 1008928926708973726) (lf 675621309442588680) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3277079) (lf 7674638256163890004000) (lf 3277079) (lf 3277079))) (node (node (lf 6375596055) (lf 981868287690866712) (lf 6375596055) (lf 6375596055)) (node (lf 47834058006599) (lf 117659958689846) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407143526599) (lf 108863999754248) (lf 131407143526599) (lf 131407143526599)) (node (lf 3490125) (lf 127555698294832) (lf 3490125) (lf 3490125)))) (node (node (node (lf 40134926016521) (lf 9060024331) (lf 40134926016521) (lf 40134926016521)) (node (lf 1035927981061849222) (lf 14227767336) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 131956429430928) (lf 126458199326806) (lf 131956429430928) (lf 131956429430928)) (node (lf 1085498367650955440) (lf 8781587004781436207116) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10134659219) (lf 963870384875814966) (lf 10134659219) (lf 10134659219)) (node (lf 1080961229026328720) (lf 11543314476) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 136354475983060) (lf 9150666036628746534988) (lf 136354475983060) (lf 136354475983060)) (node (lf 140203773386943) (lf 7674593214670058078230) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10805780629) (lf 1144037459110920203) (lf 10805780629) (lf 10805780629)) (node (lf 368669) (lf 123151745351732) (lf 368669) (lf 368669)) (node (lf 1843409) (lf 738672804676943880) (lf 1843409) (lf 1843409)) (node (lf 3178789) (lf 7305658340891777351716) (lf 3178789) (lf 3178789))) (node (node (lf 53328528744465) (lf 9371972893730832941080) (lf 53328528744465) (lf 53328528744465)) (node (lf 180324806475784) (lf 9371909859828724056118) (lf 180324806475784) (lf 180324806475784)) (node (lf 136905372803301) (lf 999910174259494920) (lf 136905372803301) (lf 136905372803301)) (node (lf 3359067) (lf 936857586492899398) (lf 3359067) (lf 3359067)))) (node (node (node (lf 95118293082253) (lf 981868290710913048) (lf 95118293082253) (lf 95118293082253)) (node (lf 15772016803) (lf 1035944469373550632) (lf 15772016803) (lf 15772016803)) (node (lf 14430134419) (lf 136354475212896) (lf 14430134419) (lf 14430134419)) (node (lf 8523817079) (lf 6493992585651732906004) (lf 8523817079) (lf 8523817079))) (node (node (lf 46732801187861) (lf 14630469639) (lf 46732801187861) (lf 46732801187861)) (node (lf 1499191) (lf 1116987273641525292) (lf 1499191) (lf 1499191)) (node (lf 122610245001371) (lf 8855491117547673960538) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326211) (lf 7674755344256643710998) (lf 3326211) (lf 3326211))) (node (node (lf 120409073901723) (lf 774702701744554008) (lf 120409073901723) (lf 120409073901723)) (node (lf 140200551833775) (lf 1144030862041055284) (lf 140200551833775) (lf 140200551833775)) (node (lf 15772442787) (lf 127553683800072) (lf 15772442787) (lf 15772442787)) (node (lf 3506485) (lf 8191246171619522560036) (lf 3506485) (lf 3506485))) (node (node (lf 1008894837821472912) (lf 1026906483658752028) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 128656552321218) (lf 139650460008506) (lf 128656552321218) (lf 128656552321218)) (node (lf 130857656139978) (lf 7305577262904345001996) (lf 130857656139978) (lf 130857656139978)) (node (lf 3514795) (lf 8191291221909447508030) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548883) (lf 3408241) (lf 548883) (lf 548883)) (node (lf 29139809902597) (lf 954848888547246108) (lf 29139809902597) (lf 29139809902597)) (node (lf 6375989323) (lf 15301640264) (lf 6375989323) (lf 6375989323)) (node (lf 132507192090799) (lf 6493992581253686394892) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1433759) (lf 327691) (lf 1433759) (lf 1433759)) (node (lf 7449485359) (lf 1144042956669141032) (lf 7449485359) (lf 7449485359)) (node (lf 12618104422856248672278) (lf 1144026463994478664) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9372063017957162926262) (lf 127555698065428) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 84023517546408279781031942) (lf 136348502523976) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 100617327796375) (lf 9371999926323713490988) (lf 100617327796375) (lf 100617327796375)) (node (lf 105785658228184424664121374) (lf 693631310173929480) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3244303) (lf 6493992592248802672672) (lf 3244303) (lf 3244303))) (node (node (lf 87971467575436) (lf 10201137176) (lf 87971467575436) (lf 87971467575436)) (node (lf 15235375299) (lf 1080992560946430004) (lf 15235375299) (lf 15235375299)) (node (lf 13208400242012121219110) (lf 909818389160312840) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3424585) (lf 8191246172719034187814) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1105927) (lf 3539321) (lf 1105927) (lf 1105927)) (node (lf 30239724199971) (lf 126450682724392) (lf 30239724199971) (lf 30239724199971)) (node (lf 101553310987325458780586000) (lf 117661971955796) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1657386792661942320) (lf 936849886958714892) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 11879587985) (lf 1008900883591462956) (lf 11879587985) (lf 11879587985)) (node (lf 62125695688745) (lf 8043600165833586163756) (lf 62125695688745) (lf 62125695688745)) (node (lf 135804116066455) (lf 1144042956669141064) (lf 135804116066455) (lf 135804116066455)) (node (lf 69826438225983) (lf 7010456384819777716246) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 18143619768329) (lf 1144031962157006934) (lf 18143619768329) (lf 18143619768329)) (node (lf 1531963) (lf 14227767348) (lf 1531963) (lf 1531963)) (node (lf 1843297) (lf 747678904554258440) (lf 1843297) (lf 1843297)) (node (lf 3490073) (lf 936849888300892192) (lf 3490073) (lf 3490073))) (node (node (lf 12819112095) (lf 8265060162915189489688) (lf 12819112095) (lf 12819112095)) (node (lf 98530627489893313900199942) (lf 126456051843126) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135805726941351) (lf 15570763784) (lf 135805726941351) (lf 135805726941351)) (node (lf 3260753) (lf 7674737344151785357360) (lf 3260753) (lf 3260753)))) (node (node (node (lf 79791760605864921497911300) (lf 123154362793995) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 22542605918217) (lf 15301640232) (lf 22542605918217) (lf 22542605918217)) (node (lf 5704933443) (lf 139652339056726) (lf 5704933443) (lf 5704933443)) (node (lf 811091) (lf 7674521155976508391444) (lf 811091) (lf 811091))) (node (node (lf 10403111059) (lf 12482723847) (lf 10403111059) (lf 10403111059)) (node (lf 1466419) (lf 119858310889516) (lf 1466419) (lf 1466419)) (node (lf 136354475983000) (lf 8634103163766457532500) (lf 136354475983000) (lf 136354475983000)) (node (lf 2089185) (lf 855785094336987158) (lf 2089185) (lf 2089185))) (node (node (lf 1269787) (lf 1080990363466727526) (lf 1269787) (lf 1269787)) (node (lf 69823216705591) (lf 981896874993221684) (lf 69823216705591) (lf 69823216705591)) (node (lf 1859683) (lf 891795194289242120) (lf 1859683) (lf 1859683)) (node (lf 3227943) (lf 7305703376888051138596) (lf 3227943) (lf 3227943))) (node (node (lf 10625756950164884619280) (lf 85765396955164) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 58829040083011) (lf 8855473083357955145782) (lf 58829040083011) (lf 58829040083011)) (node (lf 136355549880550) (lf 127557308121096) (lf 136355549880550) (lf 136355549880550)) (node (lf 3490139) (lf 936859785516154954) (lf 3490139) (lf 3490139)))) (node (node (node (lf 94568470151309) (lf 1080947482513244184) (lf 94568470151309) (lf 94568470151309)) (node (lf 128654538801314) (lf 1035945568885194792) (lf 128654538801314) (lf 128654538801314)) (node (lf 1744981) (lf 131956697071716) (lf 1744981) (lf 1744981)) (node (lf 8523800679) (lf 6494001592850987663380) (lf 8523800679) (lf 8523800679))) (node (node (lf 86321931657363) (lf 15301640199) (lf 86321931657363) (lf 86321931657363)) (node (lf 34638307581975) (lf 8855355984270085161004) (lf 34638307581975) (lf 34638307581975)) (node (lf 122060489179290) (lf 8634112177562782056544) (lf 122060489179290) (lf 122060489179290)) (node (lf 3514795) (lf 6051252716781923729434) (lf 3514795) (lf 3514795))) (node (node (lf 981886983952629915) (lf 10200875032) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1144019321196298398) (lf 1080981565829988404) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 195719848542244) (lf 792721498568917000) (lf 195719848542244) (lf 195719848542244)) (node (lf 3391803) (lf 1071984265669754916) (lf 3391803) (lf 3391803))) (node (node (lf 3422871587) (lf 8264961085922410414108) (lf 3422871587) (lf 3422871587)) (node (lf 1679437) (lf 8043699252721969889338) (lf 1679437) (lf 1679437)) (node (lf 62129856929871) (lf 1044916486805815308) (lf 62129856929871) (lf 62129856929871)) (node (lf 3457381) (lf 8191291226307494019142) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1335431) (lf 3506545) (lf 1335431) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 8855392004271011168284) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7449862223) (lf 16643981384) (lf 7449862223) (lf 7449862223)) (node (lf 131407411994799) (lf 828753600296828940) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 2214731789) (lf 116557292929064) (lf 2214731789) (lf 2214731789)) (node (lf 1450159) (lf 11543150636) (lf 1450159) (lf 1450159)) (node (lf 14967038151) (lf 1035945568885194824) (lf 14967038151) (lf 14967038151)) (node (lf 25233924214) (lf 7674737328758622568468) (lf 25233924214) (lf 25233924214))) (node (node (lf 118209782161559) (lf 1080976069815566412) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653869361651925158) (lf 963870381587218484) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 140202833862875) (lf 792710503452475400) (lf 140202833862875) (lf 140202833862875)) (node (lf 3178773) (lf 7674584212968361459744) (lf 3178773) (lf 3178773))) (node (node (lf 2214846491) (lf 119856968712216) (lf 2214846491) (lf 2214846491)) (node (lf 15369674957) (lf 1144050653250650164) (lf 15369674957) (lf 15369674957)) (node (lf 128108608643271) (lf 1071947978161569800) (lf 128108608643271) (lf 128108608643271)) (node (lf 3195211) (lf 8191291208715307974694) (lf 3195211) (lf 3195211)))) (node (node (node (lf 581639) (lf 3359103) (lf 581639) (lf 581639)) (node (lf 88859811084653856798556166) (lf 12482723880) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 132506252353741) (lf 126458065109076) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192074417) (lf 7674701295563557027852) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1204243) (lf 9060286516) (lf 1204243) (lf 1204243)) (node (lf 11215841098488869093392) (lf 102266124582956) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14430150809) (lf 8412670172889455689804) (lf 14430150809) (lf 14430150809)) (node (lf 1720444884026638398) (lf 7305631311597431685142) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1261025489527668744) (lf 1117012563415990362) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 12819325083) (lf 15301640244) (lf 12819325083) (lf 12819325083)) (node (lf 1585320401457250336) (lf 891794094777597960) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3244315) (lf 7305766425083811184672) (lf 3244315) (lf 3244315))) (node (node (lf 14966579355) (lf 8855392002071987912728) (lf 14966579355) (lf 14966579355)) (node (lf 98531217821735768159698950) (lf 139650191573046) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076870068535266394278) (lf 999903577189629960) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3391829) (lf 1044949474571059248) (lf 3391829) (lf 3391829)))) (node (node (node (lf 614411) (lf 83565568262155) (lf 614411) (lf 614411)) (node (lf 1333091880732491784) (lf 17046683688) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 5839151123) (lf 128657491050586) (lf 5839151123) (lf 5839151123)) (node (lf 2023651) (lf 7305604288900155785236) (lf 2023651) (lf 2023651))) (node (node (lf 14161240211) (lf 1105992) (lf 14161240211) (lf 14161240211)) (node (lf 12282388643) (lf 128654404042796) (lf 12282388643) (lf 12282388643)) (node (lf 52232909905947) (lf 9150593984532266614870) (lf 52232909905947) (lf 52232909905947)) (node (lf 139654621692128) (lf 127555698081814) (lf 139654621692128) (lf 139654621692128))) (node (node (lf 87421711769747) (lf 1117024658043895920) (lf 87421711769747) (lf 87421711769747)) (node (lf 11732696719070832476190) (lf 963886874261880884) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 15504023779) (lf 127553415331848) (lf 15504023779) (lf 15504023779)) (node (lf 3375401) (lf 891813892295540772) (lf 3375401) (lf 3375401))) (node (node (lf 88521223381137) (lf 1008892084880736284) (lf 88521223381137) (lf 88521223381137)) (node (lf 99739700883462732043010058) (lf 117660227125306) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1630363545429098570) (lf 5534689831825006821388) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3277151) (lf 127557308973136) (lf 3277151) (lf 3277151)))) (node (node (node (lf 385041) (lf 10469212167) (lf 385041) (lf 385041)) (node (lf 1417261) (lf 1144034160575987752) (lf 1417261) (lf 1417261)) (node (lf 186922681647124) (lf 131956831289446) (lf 186922681647124) (lf 186922681647124)) (node (lf 7986798647) (lf 1044926382947483668) (lf 7986798647) (lf 7986798647))) (node (node (lf 85772108734610) (lf 15704342535) (lf 85772108734610) (lf 85772108734610)) (node (lf 11437512784544503578646) (lf 8855401020266358947884) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332690034775) (lf 9150639026026098540640) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211529) (lf 7305658335394219212826) (lf 3211529) (lf 3211529))) (node (node (lf 18143888236565) (lf 1116976278524985368) (lf 18143888236565) (lf 18143888236565)) (node (lf 1597507) (lf 1053962166686400564) (lf 1597507) (lf 1597507)) (node (lf 15638241507) (lf 909815090625380360) (lf 15638241507) (lf 15638241507)) (node (lf 3244351) (lf 1044931881713664038) (lf 3244351) (lf 3244351))) (node (node (lf 12013838499) (lf 10469572636) (lf 12013838499) (lf 12013838499)) (node (lf 182524098199564) (lf 8855392020763685584954) (lf 182524098199564) (lf 182524098199564)) (node (lf 69826572574799) (lf 7674521151578461880332) (lf 69826572574799) (lf 69826572574799)) (node (lf 3424615) (lf 8191291228506517274698) (lf 3424615) (lf 3424615)))))) (node (node (node (node (node (lf 155653) (lf 3457387) (lf 1071984269562069086) (lf 155653)) (node (lf 1466531) (lf 123155772080156) (lf 1466531) (lf 1466531)) (node (lf 14027432077) (lf 8855419042361449857082) (lf 14027432077) (lf 14027432077)) (node (lf 69826438291503) (lf 6125039685380314759180) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 647215) (lf 1008892087498440732) (lf 647215) (lf 647215)) (node (lf 11879686285) (lf 1117015860944044072) (lf 11879686285) (lf 11879686285)) (node (lf 1745045) (lf 139653681234026) (lf 1745045) (lf 1745045)) (node (lf 16712130743) (lf 7674638249566820237332) (lf 16712130743) (lf 16712130743))) (node (node (lf 30238247673875) (lf 17046757502) (lf 30238247673875) (lf 30238247673875)) (node (lf 105015777091751) (lf 8412724198492798189612) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332690001951) (lf 9150666050922397696102) (lf 53332690001951) (lf 53332690001951)) (node (lf 3178765) (lf 999900282681540634) (lf 3178765) (lf 3178765))) (node (node (lf 2214830101) (lf 8855211858086892765208) (lf 2214830101) (lf 2214830101)) (node (lf 1663171) (lf 1053965465221333044) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 101166075904008) (lf 1892455) (lf 1892455)) (node (lf 3162439) (lf 999900283486847014) (lf 3162439) (lf 3162439)))) (node (node (node (lf 106663500726406) (lf 3252619) (lf 106663500726406) (lf 106663500726406)) (node (lf 125355869642914) (lf 1008900880973791272) (lf 125355869642914) (lf 125355869642914)) (node (lf 62127843418185) (lf 123158993305676) (lf 62127843418185) (lf 62127843418185)) (node (lf 1144046262788374702) (lf 828759097855049740) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 5435957257) (lf 131950455947304) (lf 5435957257) (lf 5435957257)) (node (lf 1564847) (lf 981879282806980652) (lf 1564847) (lf 1564847)) (node (lf 16577650839) (lf 1144034160575987784) (lf 16577650839) (lf 16577650839)) (node (lf 16712130793) (lf 1044946174157078548) (lf 16712130793) (lf 16712130793))) (node (node (lf 7895918115861830975622) (lf 1117009264881107028) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 136901614297241) (lf 1116992771199516724) (lf 136901614297241) (lf 136901614297241)) (node (lf 140202699612319) (lf 999876089398525960) (lf 140202699612319) (lf 140202699612319)) (node (lf 3162391) (lf 1044926383752790048) (lf 3162391) (lf 3162391))) (node (node (lf 4228112411) (lf 136349643374616) (lf 4228112411) (lf 4228112411)) (node (lf 1630279) (lf 12214403126) (lf 1630279) (lf 1630279)) (node (lf 135805324288199) (lf 127555160375304) (lf 135805324288199) (lf 135805324288199)) (node (lf 3391821) (lf 891813893100847152) (lf 3391821) (lf 3391821)))) (node (node (node (lf 40133852209157) (lf 3506559) (lf 40133852209157) (lf 40133852209157)) (node (lf 127005875364007) (lf 1080966172666970152) (lf 127005875364007) (lf 127005875364007)) (node (lf 123159329734800) (lf 119861129461846) (lf 123159329734800) (lf 123159329734800)) (node (lf 16175145137) (lf 8781559983183671934988) (lf 16175145137) (lf 16175145137))) (node (node (lf 1812127763) (lf 12214255627) (lf 1812127763) (lf 1812127763)) (node (lf 132503030833297) (lf 8264979109117012951084) (lf 132503030833297) (lf 132503030833297)) (node (lf 15101239449) (lf 8486511192379956658252) (lf 15101239449) (lf 15101239449)) (node (lf 140204310388959) (lf 7674584207470803320854) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10805780631) (lf 1080987064931844192) (lf 10805780631) (lf 10805780631)) (node (lf 483357) (lf 17046683700) (lf 483357) (lf 483357)) (node (lf 15101321425) (lf 1071938082556772360) (lf 15101321425) (lf 15101321425)) (node (lf 3244321) (lf 8191291205416773091360) (lf 3244321) (lf 3244321))) (node (node (lf 1318945) (lf 8412724187497681911832) (lf 1318945) (lf 1318945)) (node (lf 1035945575395639430) (lf 8855392018564662329398) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 132506789404901) (lf 127556636950536) (lf 132506789404901) (lf 132506789404901)) (node (lf 3359063) (lf 127556101013566) (lf 3359063) (lf 3359063)))) (node (node (node (lf 81000834017446539126980612) (lf 918817895927611416) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15772000419) (lf 1080976068271767592) (lf 15772000419) (lf 15772000419)) (node (lf 14295916691) (lf 126458870415456) (lf 14295916691) (lf 14295916691)) (node (lf 1728691) (lf 7305631310497920057364) (lf 1728691) (lf 1728691))) (node (node (lf 46731190542357) (lf 14228185172) (lf 46731190542357) (lf 46731190542357)) (node (lf 3557187621) (lf 981879282807144492) (lf 3557187621) (lf 3557187621)) (node (lf 1558295504352788506) (lf 8412724223781565628506) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260675) (lf 7674737329858134196246) (lf 3260675) (lf 3260675))) (node (node (lf 120409073885339) (lf 8043483061248158040088) (lf 120409073885339) (lf 120409073885339)) (node (lf 140200551866551) (lf 1053958868151468084) (lf 140200551866551) (lf 140200551866551)) (node (lf 15504007363) (lf 891797393312530440) (lf 15504007363) (lf 15504007363)) (node (lf 3391797) (lf 7305766427282834440228) (lf 3391797) (lf 3391797))) (node (node (lf 8264866511433774596240) (lf 94568469331996) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 129207314784459) (lf 128655343566906) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040943843) (lf 6493920523659648335884) (lf 16040943843) (lf 16040943843)) (node (lf 3440993) (lf 7453376422963449479230) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 286731) (lf 3309935) (lf 286731) (lf 286731)) (node (lf 55528357404707) (lf 131951865233436) (lf 55528357404707) (lf 55528357404707)) (node (lf 6376005711) (lf 14362001480) (lf 6376005711) (lf 6376005711)) (node (lf 110621361574202983892762670) (lf 7674566187574735667212) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1433745) (lf 100059182333963) (lf 1433745) (lf 1433745)) (node (lf 1433647) (lf 1144040757645852712) (lf 1433647) (lf 1433647)) (node (lf 65427317907479) (lf 981896874993221704) (lf 65427317907479) (lf 65427317907479)) (node (lf 16577781975) (lf 909828289731313684) (lf 16577781975) (lf 16577781975))) (node (node (lf 84022336846697872777953286) (lf 117656804573256) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 135802102669463) (lf 9371972904725949218860) (lf 135802102669463) (lf 135802102669463)) (node (lf 69825364451407) (lf 9372063014101892137072) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326221) (lf 8191246166121964421146) (lf 3326221) (lf 3326221))) (node (node (lf 88521223348365) (lf 1080947480969248792) (lf 88521223348365) (lf 88521223348365)) (node (lf 14161600707) (lf 1144039658134208564) (lf 14161600707) (lf 14161600707)) (node (lf 61029808136231) (lf 101166210138120) (lf 61029808136231) (lf 61029808136231)) (node (lf 3293511) (lf 1044939578295173158) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1409392645) (lf 3449251) (lf 1409392645) (lf 1409392645)) (node (lf 56627600613411) (lf 116553870114856) (lf 56627600613411) (lf 56627600613411)) (node (lf 53331750363153) (lf 131955086458956) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129856716849) (lf 1044931879968833548) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10805715085) (lf 11543830572) (lf 10805715085) (lf 10805715085)) (node (lf 16040583343) (lf 1144008871808237612) (lf 16040583343) (lf 16040583343)) (node (lf 135804653068487) (lf 1080990361923141704) (lf 135804653068487) (lf 135804653068487)) (node (lf 2039993) (lf 1044957169273520148) (lf 2039993) (lf 2039993))) (node (node (lf 1253401) (lf 1053959969609433174) (lf 1253401) (lf 1253401)) (node (lf 136351858475160) (lf 1053944574500094004) (lf 136351858475160) (lf 136351858475160)) (node (lf 1144037465621479582) (lf 693635708220506120) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3293463) (lf 1044931881311010848) (lf 3293463) (lf 3293463))) (node (node (lf 6375858207) (lf 1008889885857742872) (lf 6375858207) (lf 6375858207)) (node (lf 56630151028807) (lf 119858981978166) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407143526567) (lf 111063023042568) (lf 131407143526567) (lf 131407143526567)) (node (lf 3178833) (lf 1071957878195994672) (lf 3178833) (lf 3178833)))) (node (node (node (lf 40134926082057) (lf 1105931) (lf 40134926082057) (lf 40134926082057)) (node (lf 1035927981531652230) (lf 14362001448) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1728595) (lf 128657222615126) (lf 1728595) (lf 1728595)) (node (lf 974947) (lf 1044957168736649228) (lf 974947) (lf 974947))) (node (node (lf 10403094675) (lf 1008906381149601846) (lf 10403094675) (lf 10403094675)) (node (lf 1080961229026328720) (lf 112161729380396) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 123159665344664) (lf 9372062994310682837068) (lf 123159665344664) (lf 123159665344664)) (node (lf 1148553160883421374) (lf 1044926383081701398) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 12416393365) (lf 1035953267681312868) (lf 12416393365) (lf 12416393365)) (node (lf 1423169371576303644) (lf 131948912115764) (lf 1423169371576303644) (lf 1423169371576303644)) (node (lf 15101206689) (lf 747680004065902600) (lf 15101206689) (lf 15101206689)) (node (lf 3195173) (lf 7674593222366639472676) (lf 3195173) (lf 3195173))) (node (node (lf 10625473221738958618640) (lf 9150620972045170425880) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1477224663142154248) (lf 8855419040162426601526) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 1117024664621465828) (lf 127556905418760) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3391835) (lf 999907981276201030) (lf 3391835) (lf 3391835)))) (node (node (node (lf 112710479126669) (lf 1008889888475185176) (lf 112710479126669) (lf 112710479126669)) (node (lf 15772115119) (lf 1053958868151468072) (lf 15772115119) (lf 15772115119)) (node (lf 14698569923) (lf 139653010145376) (lf 14698569923) (lf 14698569923)) (node (lf 8121147495) (lf 828752501322055700) (lf 8121147495) (lf 8121147495))) (node (node (lf 83417800140907063963435012) (lf 14630469643) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 34638307680295) (lf 1144008871808401452) (lf 34638307680295) (lf 34638307680295)) (node (lf 120410684874907) (lf 9150639022727563657306) (lf 120410684874907) (lf 120410684874907)) (node (lf 3350935) (lf 8191291199919214952470) (lf 3350935) (lf 3350935))) (node (node (lf 120409073868947) (lf 83566373699608) (lf 120409073868947) (lf 120409073868947)) (node (lf 140200551833759) (lf 981902372551442484) (lf 140200551833759) (lf 140200551833759)) (node (lf 8634112179769926238370) (lf 1071941381091704840) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3522869) (lf 1044943976207532068) (lf 3522869) (lf 3522869))) (node (node (lf 1008894837687255184) (lf 1053928081825628188) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 128657491853515) (lf 1116994970222919738) (lf 128657491853515) (lf 128657491853515)) (node (lf 1957999) (lf 7453151215494289850380) (lf 1957999) (lf 1957999)) (node (lf 3375461) (lf 8191264204709729747014) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 548899) (lf 3441009) (lf 548899) (lf 548899)) (node (lf 55528894308389) (lf 1116978477548503068) (lf 55528894308389) (lf 55528894308389)) (node (lf 7449731147) (lf 15435874376) (lf 7449731147) (lf 7449731147)) (node (lf 140203907735783) (lf 828752500785184780) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 95668115996806) (lf 9060286504) (lf 95668115996806) (lf 95668115996806)) (node (lf 4228243495) (lf 1144046255204073512) (lf 4228243495) (lf 4228243495)) (node (lf 14967038163) (lf 1144030862041055304) (lf 14967038163) (lf 14967038163)) (node (lf 2039929) (lf 1071957876316946452) (lf 2039929) (lf 2039929))) (node (node (lf 100615582834835) (lf 139646433034247) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015642742935) (lf 9372026947921477763116) (lf 105015642742935) (lf 105015642742935)) (node (lf 105785658228184424395685918) (lf 720652908340805640) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3260687) (lf 828752502127362080) (lf 3260687) (lf 3260687))) (node (node (lf 86321998758028) (lf 112160387203096) (lf 86321998758028) (lf 86321998758028)) (node (lf 14295867587) (lf 1117021358502264884) (lf 14295867587) (lf 14295867587)) (node (lf 13208400238163494748198) (lf 936839987327189000) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3457353) (lf 1044943976341749798) (lf 3457353) (lf 3457353)))) (node (node (node (lf 73735) (lf 3187075) (lf 73735) (lf 73735)) (node (lf 56628540137507) (lf 131948911951912) (lf 56628540137507) (lf 56628540137507)) (node (lf 101553901283135817486237712) (lf 119860995244116) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 202317723467824) (lf 127555697999884) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 14027071633) (lf 425991) (lf 14027071633) (lf 14027071633)) (node (lf 62125695672361) (lf 8264961094718503436332) (lf 62125695672361) (lf 62125695672361)) (node (lf 9076798001593970114710) (lf 1117024657037197384) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1720444884563640414) (lf 7305604289999667413014) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 18143619751945) (lf 1144031961552699403) (lf 18143619751945) (lf 18143619751945)) (node (lf 1414164371814629402) (lf 14362001460) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332689952801) (lf 792714901499052040) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522841) (lf 999900283084193824) (lf 3522841) (lf 3522841))) (node (node (lf 14966595743) (lf 8855355973274968883224) (lf 14966595743) (lf 14966595743)) (node (lf 98531217785703672605851654) (lf 128655075131446) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143297191) (lf 130854232637448) (lf 131407143297191) (lf 131407143297191)) (node (lf 3293521) (lf 8191246178216592326704) (lf 3293521) (lf 3293521)))) (node (node (node (lf 79791760605869320014209030) (lf 131950455947275) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 26940786663433) (lf 15704342568) (lf 26940786663433) (lf 26940786663433)) (node (lf 5704933395) (lf 123159932829786) (lf 5704933395) (lf 5704933395)) (node (lf 811059) (lf 8191029990041315360788) (lf 811059) (lf 811059))) (node (node (lf 12013723795) (lf 12483354682) (lf 12013723795) (lf 12013723795)) (node (lf 3691421747) (lf 123156845821996) (lf 3691421747) (lf 3691421747)) (node (lf 136354475966616) (lf 8855419057754612645974) (lf 136354475966616) (lf 136354475966616)) (node (lf 2040049) (lf 891813891356016662) (lf 2040049) (lf 2040049))) (node (node (lf 85231410240267290920763402) (lf 1117019160485757030) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823216672815) (lf 1008918473160097844) (lf 69823216672815) (lf 69823216672815)) (node (lf 6913040483) (lf 909809593067159560) (lf 6913040483) (lf 6913040483)) (node (lf 3260711) (lf 7674638258362913259556) (lf 3260711) (lf 3260711))) (node (node (lf 10625756950164750401552) (lf 10469310492) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 58829979623499) (lf 12482838586) (lf 58829979623499) (lf 58829979623499)) (node (lf 136355549880548) (lf 127558247759880) (lf 136355549880548) (lf 136355549880548)) (node (lf 3162463) (lf 127556906319946) (lf 3162463) (lf 3162463)))) (node (node (node (lf 112160656195725) (lf 1116976279532273688) (lf 112160656195725) (lf 112160656195725)) (node (lf 128655344124076) (lf 1053959967663112232) (lf 128655344124076) (lf 128655344124076)) (node (lf 22817710162) (lf 136354743648356) (lf 22817710162) (lf 22817710162)) (node (lf 8523800663) (lf 828753600833699860) (lf 8523800663) (lf 8523800663))) (node (node (lf 117108257235091) (lf 15301640203) (lf 117108257235091) (lf 117108257235091)) (node (lf 65425170161703) (lf 9150503889449974857772) (lf 65425170161703) (lf 65425170161703)) (node (lf 120410617757850) (lf 8855473106447699329120) (lf 120410617757850) (lf 120410617757850)) (node (lf 3547567) (lf 7305631313796454940698) (lf 3547567) (lf 3547567))) (node (node (lf 981886983818403986) (lf 954846689523728408) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1144019321196232862) (lf 1117010363385823284) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 195719848542244) (lf 101165807435784) (lf 195719848542244) (lf 195719848542244)) (node (lf 3178813) (lf 828759099599880230) (lf 3178813) (lf 3178813))) (node (node (lf 6644097059) (lf 8486322014807327686684) (lf 6644097059) (lf 6644097059)) (node (lf 44535388921869) (lf 7896161328929044070458) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856929839) (lf 8781316788803793485836) (lf 62129856929839) (lf 62129856929839)) (node (lf 3506533) (lf 1044949476047454278) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1597575) (lf 3359091) (lf 1597575) (lf 1597575)) (node (lf 125905692565667) (lf 8486511165991677591580) (lf 125905692565667) (lf 125905692565667)) (node (lf 1712209) (lf 17046683720) (lf 1712209) (lf 1712209)) (node (lf 140203773485231) (lf 7305658327697637818380) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3288473613) (lf 117656804573224) (lf 3288473613) (lf 3288473613)) (node (lf 11879702695) (lf 94562832252972) (lf 11879702695) (lf 11879702695)) (node (lf 16577716439) (lf 1144031961552699464) (lf 16577716439) (lf 16577716439)) (node (lf 3080313) (lf 8191246162823429537812) (lf 3080313) (lf 3080313))) (node (node (lf 100615985488019) (lf 1144026463994478603) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653869361651925142) (lf 1008906378532012084) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123710025195679) (lf 101164465094664) (lf 123710025195679) (lf 123710025195679)) (node (lf 3195157) (lf 6494001599448057430048) (lf 3195157) (lf 3195157))) (node (node (lf 2214846487) (lf 123155503644696) (lf 2214846487) (lf 2214846487)) (node (lf 14228750530) (lf 102266795671606) (lf 14228750530) (lf 14228750530)) (node (lf 128108608643239) (lf 101166881308680) (lf 128108608643239) (lf 128108608643239)) (node (lf 3244363) (lf 1044949473899970598) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1237127) (lf 3383707) (lf 1237127) (lf 1237127)) (node (lf 88859811120682653817520134) (lf 918836583665713192) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 123709085556881) (lf 128657088397396) (lf 123709085556881) (lf 123709085556881)) (node (lf 16175194321) (lf 7674737324360576057356) (lf 16175194321) (lf 16175194321))) (node (node (lf 1543675923) (lf 123154362794036) (lf 1543675923) (lf 1543675923)) (node (lf 91882494582086001678942224) (lf 837764093523214380) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 16711950551) (lf 8412679180088710447180) (lf 16711950551) (lf 16711950551)) (node (lf 17114783967) (lf 7674566193072293806102) (lf 17114783967) (lf 17114783967))) (node (node (lf 88520954929301) (lf 1144034160575987723) (lf 88520954929301) (lf 88520954929301)) (node (lf 12550824091) (lf 15435874356) (lf 12550824091) (lf 12550824091)) (node (lf 193520556703776) (lf 909808493555515400) (lf 193520556703776) (lf 193520556703776)) (node (lf 3277083) (lf 1044939577892519968) (lf 3277083) (lf 3277083))) (node (node (lf 12819095703) (lf 8265105198911463276568) (lf 12819095703) (lf 12819095703)) (node (lf 127008023044291) (lf 1080963973643829302) (lf 127008023044291) (lf 127008023044291)) (node (lf 8781695141208057757862) (lf 127556100014088) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3424597) (lf 891817192172601406) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1155085) (lf 10200743943) (lf 1155085) (lf 1155085)) (node (lf 11745468579) (lf 136347495497768) (lf 11745468579) (lf 11745468579)) (node (lf 6107586579) (lf 131956025983066) (lf 6107586579) (lf 6107586579)) (node (lf 2023635) (lf 6051252713483388846100) (lf 2023635) (lf 2023635))) (node (node (lf 7748434236364146507923) (lf 589835) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388627) (lf 131952938975276) (lf 12282388627) (lf 12282388627)) (node (lf 52232909840411) (lf 8634103164865969160278) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162371) (lf 1071957876451164182) (lf 3162371) (lf 3162371))) (node (node (lf 102815008792731) (lf 1144046255808168048) (lf 102815008792731) (lf 102815008792731)) (node (lf 11732696719070564040734) (lf 981901273039798324) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15772459235) (lf 1071939182068416520) (lf 15772459235) (lf 15772459235)) (node (lf 3457321) (lf 936849888569327652) (lf 3457321) (lf 3457321))) (node (node (lf 123705863938201) (lf 1035913683047612444) (lf 123705863938201) (lf 123705863938201)) (node (lf 99740291179273090748661770) (lf 119859250413626) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 199018987479138) (lf 5682263784414951669772) (lf 199018987479138) (lf 199018987479138)) (node (lf 3318163) (lf 1071971072872398928) (lf 3318163) (lf 3318163)))) (node (node (node (lf 253963) (lf 10470088732) (lf 253963) (lf 253963)) (node (lf 3288703013) (lf 1026943867054456872) (lf 3288703013) (lf 3288703013)) (node (lf 22817710100) (lf 136354877866086) (lf 22817710100) (lf 22817710100)) (node (lf 7986667575) (lf 8781397857995132813332) (lf 7986667575) (lf 7986667575))) (node (node (lf 954848893111279762) (lf 15704342539) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 11437512780695877238806) (lf 9371909854331165917228) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69825498701915) (lf 9150666047623862812768) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227913) (lf 7305703371390492999706) (lf 3227913) (lf 3227913))) (node (node (lf 18143888236557) (lf 1143997876691861528) (lf 18143888236557) (lf 18143888236557)) (node (lf 5033746499) (lf 1080983764853276724) (lf 5033746499) (lf 5033746499)) (node (lf 128108474425509) (lf 936836688792256520) (lf 128108474425509) (lf 128108474425509)) (node (lf 3277119) (lf 855785095410728998) (lf 3277119) (lf 3277119))) (node (node (lf 15235063971) (lf 112160655638556) (lf 15235063971) (lf 15235063971)) (node (lf 182524299550732) (lf 9371900854828492554298) (lf 182524299550732) (lf 182524299550732)) (node (lf 69826572574767) (lf 1044917586317459468) (lf 69826572574767) (lf 69826572574767)) (node (lf 3457383) (lf 1044949476315889738) (lf 3457383) (lf 3457383)))))) (node (node (node (node (node (lf 286725) (lf 3506539) (lf 286725) (lf 286725)) (node (lf 1859747) (lf 125354795368476) (lf 1859747) (lf 1859747)) (node (lf 114362968260748) (lf 9372026955618059157562) (lf 114362968260748) (lf 114362968260748)) (node (lf 110620845065368920025317422) (lf 6493974566855176880140) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 81605370723245044590002182) (lf 1035913685262712860) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11611185293) (lf 1144039658134208552) (lf 11611185293) (lf 11611185293)) (node (lf 1761367) (lf 136355548954736) (lf 1761367) (lf 1761367)) (node (lf 17114783975) (lf 1044931880505704468) (lf 17114783975) (lf 17114783975))) (node (node (lf 30238650343447) (lf 17046683659) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015777091735) (lf 8855446056262632734764) (lf 105015777091735) (lf 105015777091735)) (node (lf 69825498701903) (lf 9372063008604333998182) (lf 69825498701903) (lf 69825498701903)) (node (lf 3195149) (lf 8191210137324945391642) (lf 3195149) (lf 3195149))) (node (node (lf 88521223397525) (lf 10200973336) (lf 88521223397525) (lf 88521223397525)) (node (lf 1728707) (lf 1080987063388209204) (lf 1728707) (lf 1728707)) (node (lf 61029808365639) (lf 891802890870751240) (lf 61029808365639) (lf 61029808365639)) (node (lf 3211591) (lf 127555698212902) (lf 3211591) (lf 3211591)))) (node (node (node (lf 872488965) (lf 3375481) (lf 872488965) (lf 872488965)) (node (lf 15302230181) (lf 1144008871808172072) (lf 15302230181) (lf 15302230181)) (node (lf 62128917192781) (lf 125358016593996) (lf 62128917192781) (lf 62128917192781)) (node (lf 1144046262788341934) (lf 7305703363693911605260) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 3288604689) (lf 136348502523944) (lf 3288604689) (lf 3288604689)) (node (lf 1958063) (lf 1008900880973856812) (lf 1958063) (lf 1958063)) (node (lf 122609976631495) (lf 1117015860944044104) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712130745) (lf 8191291198819703324692) (lf 16712130745) (lf 16712130745))) (node (node (lf 7896026202252887867526) (lf 1144030862041055243) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416630936) (lf 12482723892) (lf 12416630936) (lf 12416630936)) (node (lf 140202699579551) (lf 127552744161288) (lf 140202699579551) (lf 140202699579551)) (node (lf 3211543) (lf 828759099197227040) (lf 3211543) (lf 3211543))) (node (node (lf 6375596059) (lf 139648178307096) (lf 6375596059) (lf 6375596059)) (node (lf 47833655337027) (lf 112162400469046) (lf 47833655337027) (lf 47833655337027)) (node (lf 135805324288167) (lf 1071953475719790600) (lf 135805324288167) (lf 135805324288167)) (node (lf 3440973) (lf 936849889374634032) (lf 3440973) (lf 3440973)))) (node (node (node (lf 22541666230281) (lf 83571943604235) (lf 22541666230281) (lf 22541666230281)) (node (lf 819750800901554310) (lf 589864) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 131955422757008) (lf 123159664394326) (lf 131955422757008) (lf 131955422757008)) (node (lf 132506789224625) (lf 8191291194421656813580) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3422740499) (lf 100064618414134) (lf 3422740499) (lf 3422740499)) (node (lf 97318457409680) (lf 8412553061706957799468) (lf 97318457409680) (lf 97318457409680)) (node (lf 16711852185) (lf 9150593979034708475980) (lf 16711852185) (lf 16711852185)) (node (lf 140204310388927) (lf 828753600967917590) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 12416393367) (lf 1117015861950873696) (lf 12416393367) (lf 12416393367)) (node (lf 434221) (lf 112155286896692) (lf 434221) (lf 434221)) (node (lf 123710025113761) (lf 693636807732150280) (lf 123710025113761) (lf 123710025113761)) (node (lf 3277089) (lf 1044949473497317408) (lf 3277089) (lf 3277089))) (node (node (lf 53328528793625) (lf 8855446045267516456984) (lf 53328528793625) (lf 53328528793625)) (node (lf 44535120453641) (lf 8265105215404137693238) (lf 44535120453641) (lf 44535120453641)) (node (lf 136904835916005) (lf 1071965570347876360) (lf 136904835916005) (lf 136904835916005)) (node (lf 3424599) (lf 1071961177267748926) (lf 3424599) (lf 3424599)))) (node (node (node (lf 81000834017453136398098442) (lf 954846692946640920) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 15772115117) (lf 1117004865827602472) (lf 15772115117) (lf 15772115117)) (node (lf 14698602707) (lf 128657893703776) (lf 14698602707) (lf 14698602707)) (node (lf 135255098540210) (lf 1044923084412551188) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 46732801155093) (lf 14227767307) (lf 46732801155093) (lf 46732801155093)) (node (lf 3557072917) (lf 1008900880974020652) (lf 3557072917) (lf 3557072917)) (node (lf 122610245066955) (lf 8855446081551400173658) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293443) (lf 8191246163922941165590) (lf 3293443) (lf 3293443))) (node (node (lf 102815008776339) (lf 8412417942723020161048) (lf 102815008776339) (lf 102815008776339)) (node (lf 140200551866543) (lf 1080980466318344244) (lf 140200551866543) (lf 140200551866543)) (node (lf 15504007331) (lf 936833390257324040) (lf 15504007331) (lf 15504007331)) (node (lf 3424565) (lf 7453376408669798318116) (lf 3424565) (lf 3424565))) (node (node (lf 1008894837821505688) (lf 10469408796) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 129207314768067) (lf 131953878499386) (lf 129207314768067) (lf 129207314768067)) (node (lf 16040943819) (lf 828743704692031500) (lf 16040943819) (lf 16040943819)) (node (lf 3473761) (lf 7674737351848366751806) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 548875) (lf 3342703) (lf 548875) (lf 548875)) (node (lf 29140078370853) (lf 136349911810076) (lf 29140078370853) (lf 29140078370853)) (node (lf 7449747535) (lf 14630469704) (lf 7449747535) (lf 7449747535)) (node (lf 132507192090855) (lf 8191075021639542636556) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1302663) (lf 327687) (lf 1302663) (lf 1302663)) (node (lf 3288719399) (lf 1080992560946429992) (lf 3288719399) (lf 3288719399)) (node (lf 65426780905495) (lf 1008918473160097864) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577781943) (lf 936849887495585812) (lf 16577781943) (lf 16577781943))) (node (node (lf 84023517438318590189256710) (lf 119855827861576) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015642841255) (lf 9371981911925203976236) (lf 105015642841255) (lf 105015642841255)) (node (lf 69825364451359) (lf 666609712007053320) (lf 69825364451359) (lf 69825364451359)) (node (lf 3162383) (lf 1044943975536443418) (lf 3162383) (lf 3162383))) (node (node (lf 720662262378037388) (lf 100065759117336) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15235342531) (lf 1080990361923141684) (lf 15235342531) (lf 15235342531)) (node (lf 65427854647335) (lf 855775192826560520) (lf 65427854647335) (lf 65427854647335)) (node (lf 3342663) (lf 7453376409769309945894) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483134469) (lf 3473785) (lf 2483134469) (lf 2483134469)) (node (lf 30239724216359) (lf 119852807651368) (lf 30239724216359) (lf 30239724216359)) (node (lf 62127843385361) (lf 136353133035596) (lf 62127843385361) (lf 62127843385361)) (node (lf 202317723713616) (lf 855785093665898508) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 11879456909) (lf 11543085067) (lf 11879456909) (lf 11879456909)) (node (lf 1450033) (lf 100067101294636) (lf 1450033) (lf 1450033)) (node (lf 122609976533143) (lf 1144040757645852744) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712016057) (lf 1071984264596013076) (lf 16712016057) (lf 16712016057))) (node (node (lf 18143619768341) (lf 1080981567373705302) (lf 18143619768341) (lf 18143619768341)) (node (lf 136351858475160) (lf 589876) (lf 136351858475160) (lf 136351858475160)) (node (lf 1144037465621446814) (lf 720657306387382280) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3326231) (lf 855785095008075808) (lf 3326231) (lf 3326231))) (node (node (lf 10805829787) (lf 1080947480969412632) (lf 10805829787) (lf 10805829787)) (node (lf 56630687899719) (lf 123157516910646) (lf 56630687899719) (lf 56630687899719)) (node (lf 127008828350631) (lf 114361557975048) (lf 127008828350631) (lf 127008828350631)) (node (lf 3211601) (lf 7305766433879904206896) (lf 3211601) (lf 3211601)))) (node (node (node (lf 79790579942186610048679940) (lf 112159246352395) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8486322024707295297670) (lf 14630469672) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5839167571) (lf 131955757547606) (lf 5839167571) (lf 5839167571)) (node (lf 974931) (lf 828744804740546580) (lf 974931) (lf 974931))) (node (node (lf 12013707411) (lf 1035927978913873974) (lf 12013707411) (lf 12013707411)) (node (lf 131953275027600) (lf 116559775957036) (lf 131953275027600) (lf 131953275027600)) (node (lf 1117015867253227672) (lf 8486484175180238897236) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 2089209) (lf 7305703369191469744150) (lf 2089209) (lf 2089209))) (node (node (lf 12416458905) (lf 1117018060974129252) (lf 12416458905) (lf 12416458905)) (node (lf 1564735) (lf 136347495497780) (lf 1564735) (lf 1564735)) (node (lf 1843361) (lf 792716001010696200) (lf 1843361) (lf 1843361)) (node (lf 3309861) (lf 1044926384021225508) (lf 3309861) (lf 3309861))) (node (node (lf 87046200935750735069642768) (lf 9150638986443679940632) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 180325276262408) (lf 8855446061760190873654) (lf 180325276262408) (lf 180325276262408)) (node (lf 131957033582820) (lf 1071967769371164680) (lf 131957033582820) (lf 131957033582820)) (node (lf 3440987) (lf 127556637884486) (lf 3440987) (lf 3440987)))) (node (node (node (lf 112711552868493) (lf 1026904286984699928) (lf 112711552868493) (lf 112711552868493)) (node (lf 15772115107) (lf 1117009263874179112) (lf 15772115107) (lf 15772115107)) (node (lf 14698569875) (lf 126459138850916) (lf 14698569875) (lf 14698569875)) (node (lf 8121147479) (lf 7305649324896429572116) (lf 8121147479) (lf 8121147479))) (node (node (lf 83418980732527781374738436) (lf 15033491552) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 34638307680279) (lf 8043699245025388494892) (lf 34638307680279) (lf 34638307680279)) (node (lf 122060489244874) (lf 9372026973210245202010) (lf 122060489244874) (lf 122060489244874)) (node (lf 3449251) (lf 1044949472826228758) (lf 3449251) (lf 3449251))) (node (node (lf 837756402579759250) (lf 819738698689347608) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 860289795624386718) (lf 1008923970718318644) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1876069) (lf 738678302235164680) (lf 1876069) (lf 1876069)) (node (lf 3359031) (lf 8191291207615796346916) (lf 3359031) (lf 3359031))) (node (node (lf 1335331) (lf 1080949679992504348) (lf 1335331) (lf 1335331)) (node (lf 1053962173263995074) (lf 7822338323837052616762) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 62129856929895) (lf 7674512144379207122956) (lf 62129856929895) (lf 62129856929895)) (node (lf 3391845) (lf 1044946177512521798) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457393) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528894341157) (lf 7896161312436369653788) (lf 55528894341157) (lf 55528894341157)) (node (lf 6375989319) (lf 15704342600) (lf 6375989319) (lf 6375989319)) (node (lf 132507192058031) (lf 7305649320498383061004) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1187857) (lf 112155286634503) (lf 1187857) (lf 1187857)) (node (lf 7449468967) (lf 1144050653250650152) (lf 7449468967) (lf 7449468967)) (node (lf 14430134471) (lf 981902372551442504) (lf 14430134471) (lf 14430134471)) (node (lf 25233924214) (lf 7305766418486741418004) (lf 25233924214) (lf 25233924214))) (node (node (lf 118207768879251) (lf 963882479503720524) (lf 118207768879251) (lf 118207768879251)) (node (lf 135802505322647) (lf 12214255668) (lf 135802505322647) (lf 135802505322647)) (node (lf 105785658223678075989245982) (lf 738667307118723080) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3293455) (lf 7010501426313609642016) (lf 3293455) (lf 3293455))) (node (node (lf 87971467526284) (lf 116558433779736) (lf 87971467526284) (lf 87971467526284)) (node (lf 15369609411) (lf 1144042956669141044) (lf 15369609411) (lf 15369609411)) (node (lf 13208400242012120989734) (lf 999890383049900040) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3490121) (lf 7674755353052736733222) (lf 3490121) (lf 3490121)))) (node (node (node (lf 188423) (lf 3219847) (lf 188423) (lf 188423)) (node (lf 56628540203047) (lf 139646432870440) (lf 56628540203047) (lf 56628540203047)) (node (lf 101553901350691461298487312) (lf 123159530176596) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16175194345) (lf 7305766414088694906892) (lf 16175194345) (lf 16175194345))) (node (node (lf 14027202705) (lf 1105972) (lf 14027202705) (lf 14027202705)) (node (lf 62125695672337) (lf 8633895976193365557292) (lf 62125695672337) (lf 62125695672337)) (node (lf 15101255893) (lf 1144046255204073544) (lf 15101255893) (lf 15101255893)) (node (lf 1720444884563640382) (lf 8191048005539336503318) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1261021641035644936) (lf 1008926172358901850) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12819325107) (lf 14630469684) (lf 12819325107) (lf 12819325107)) (node (lf 193520556818512) (lf 101165002031112) (lf 193520556818512) (lf 193520556818512)) (node (lf 3162395) (lf 127555698163744) (lf 3162395) (lf 3162395))) (node (node (lf 10671579287) (lf 9150503878454858579992) (lf 10671579287) (lf 10671579287)) (node (lf 98531217821732469624815622) (lf 131953610063926) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 135805189808295) (lf 891817184522125320) (lf 135805189808295) (lf 135805189808295)) (node (lf 3342673) (lf 1044943977012838448) (lf 3342673) (lf 3342673)))) (node (node (node (lf 106507) (lf 702645113813434392) (lf 106507) (lf 106507)) (node (lf 26940786647049) (lf 16107044904) (lf 26940786647049) (lf 26940786647049)) (node (lf 6107619411) (lf 125358956118106) (lf 6107619411) (lf 6107619411)) (node (lf 679987) (lf 1044917586854330388) (lf 679987) (lf 679987))) (node (node (lf 14161207443) (lf 12482723851) (lf 14161207443) (lf 14161207443)) (node (lf 3959873587) (lf 125355869110316) (lf 3959873587) (lf 3959873587)) (node (lf 1794139) (lf 9150566962934502342742) (lf 1794139) (lf 1794139)) (node (lf 2040033) (lf 936849887629803542) (lf 2040033) (lf 2040033))) (node (node (lf 85232590831888008332066826) (lf 1117021359509012586) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823216672799) (lf 1080976068271767604) (lf 69823216672799) (lf 69823216672799)) (node (lf 7181475939) (lf 936831191234035720) (lf 7181475939) (lf 7181475939)) (node (lf 3309863) (lf 1044931881579446308) (lf 3309863) (lf 3309863))) (node (node (lf 88521357631641) (lf 954848888546983964) (lf 88521357631641) (lf 88521357631641)) (node (lf 58829979639883) (lf 112162668904506) (lf 58829979639883) (lf 58829979639883)) (node (lf 1925227) (lf 1071978764487606280) (lf 1925227) (lf 1925227)) (node (lf 3211615) (lf 1071967774337515594) (lf 3211615) (lf 3211615)))) (node (node (node (lf 112161729937549) (lf 1143997877296545816) (lf 112161729937549) (lf 112161729937549)) (node (lf 128655344107682) (lf 1117010363385823272) (lf 128655344107682) (lf 128655344107682)) (node (lf 186922681647124) (lf 139653278580836) (lf 186922681647124) (lf 186922681647124)) (node (lf 8523800631) (lf 7305658332095684329492) (lf 8523800631) (lf 8523800631))) (node (node (lf 117108525670547) (lf 15436144742) (lf 117108525670547) (lf 117108525670547)) (node (lf 65424633159703) (lf 9371864818334892130348) (lf 65424633159703) (lf 65424633159703)) (node (lf 999919527894007962) (lf 9371981940512506298464) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3383707) (lf 1044923084815204378) (lf 3383707) (lf 3383707))) (node (node (lf 981886983952621714) (lf 1026904284635398168) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1144019320927797406) (lf 1144031961552699444) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 195719848542244) (lf 855771894291628040) (lf 195719848542244) (lf 195719848542244)) (node (lf 3309885) (lf 7305703377987562766374) (lf 3309885) (lf 3309885))) (node (node (lf 11208532131) (lf 102265050841116) (lf 11208532131) (lf 11208532131)) (node (lf 182524299550794) (lf 8043735281518988918842) (lf 182524299550794) (lf 182524299550794)) (node (lf 69826572574823) (lf 828744804203675660) (lf 69826572574823) (lf 69826572574823)) (node (lf 3359079) (lf 1044957172628963398) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1335443) (lf 3391859) (lf 1335443) (lf 1335443)) (node (lf 11544076450) (lf 11543085096) (lf 11544076450) (lf 11544076450)) (node (lf 53331750412361) (lf 116561923440716) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203773452463) (lf 7453232280287582666764) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5435957261) (lf 123154362794024) (lf 5435957261) (lf 5435957261)) (node (lf 12819243183) (lf 918828887084269612) (lf 12819243183) (lf 12819243183)) (node (lf 14967038103) (lf 1008926169741606984) (lf 14967038103) (lf 14967038103)) (node (lf 16712130793) (lf 1044943975133790228) (lf 16712130793) (lf 16712130793))) (node (node (lf 118209782145171) (lf 1008922873824018516) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076626847213796245654) (lf 1035927976698888244) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123710025162911) (lf 891789696731021320) (lf 123710025162911) (lf 123710025162911)) (node (lf 3227925) (lf 828753601639006240) (lf 3227925) (lf 3227925))) (node (node (lf 4228128799) (lf 125354526933016) (lf 4228128799) (lf 4228128799)) (node (lf 15302492354) (lf 7527109351664846848054) (lf 15302492354) (lf 15302492354)) (node (lf 135805726957799) (lf 891809487940616200) (lf 135805726957799) (lf 135805726957799)) (node (lf 3293515) (lf 1044957170481479718) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1368199) (lf 3408255) (lf 1368199) (lf 1368199)) (node (lf 88859811120685952419553286) (lf 1008908577555300392) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 132505178579089) (lf 131955623329876) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175194289) (lf 8191246158425383026700) (lf 16175194289) (lf 16175194289))) (node (node (lf 1812111379) (lf 136348502523956) (lf 1812111379) (lf 1812111379)) (node (lf 11216124826914795126800) (lf 7527109346167288709164) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 15101255833) (lf 9150548943038434689100) (lf 15101255833) (lf 15101255833)) (node (lf 17114718431) (lf 1044923084546768918) (lf 17114718431) (lf 17114718431))) (node (node (lf 101715094462613) (lf 1026943869403299936) (lf 101715094462613) (lf 101715094462613)) (node (lf 104466155454618) (lf 15704342580) (lf 104466155454618) (lf 104466155454618)) (node (lf 15101321425) (lf 936830091722391560) (lf 15101321425) (lf 15101321425)) (node (lf 3326235) (lf 8191246169420499304480) (lf 3326235) (lf 3326235))) (node (node (lf 14966579351) (lf 8412679151501408124952) (lf 14966579351) (lf 14966579351)) (node (lf 117661100425350) (lf 8265060179407863906358) (lf 117661100425350) (lf 117661100425350)) (node (lf 9076843046387410583718) (lf 909835981346619400) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3473749) (lf 909831590682116158) (lf 3473749) (lf 3473749)))) (node (node (node (lf 42334217805837) (lf 10201653272) (lf 42334217805837) (lf 42334217805837)) (node (lf 12550791341) (lf 139646433034280) (lf 12550791341) (lf 12550791341)) (node (lf 14430150867) (lf 136354072559706) (lf 14430150867) (lf 14430150867)) (node (lf 2023603) (lf 6125039689778361270292) (lf 2023603) (lf 2023603))) (node (node (lf 1220629) (lf 13690830855) (lf 1220629) (lf 1220629)) (node (lf 12550824099) (lf 136350985551916) (lf 12550824099) (lf 12550824099)) (node (lf 1558297154224275530) (lf 9371981935014948159574) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3187075) (lf 7305766419586253045782) (lf 3187075) (lf 3187075))) (node (node (lf 120407194837147) (lf 1144046255204073483) (lf 120407194837147) (lf 120407194837147)) (node (lf 96114251522628260181950494) (lf 1008922871206674484) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15369789635) (lf 720660604922314760) (lf 15369789635) (lf 15369789635)) (node (lf 3178801) (lf 999900283352629284) (lf 3178801) (lf 3178801))) (node (node (lf 123705863938193) (lf 1053928081825529884) (lf 123705863938193) (lf 123705863938193)) (node (lf 99740291233317385788735498) (lf 123157785346106) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 199018987479114) (lf 5903624713299868942348) (lf 199018987479114) (lf 199018987479114)) (node (lf 3342687) (lf 127558248497246) (lf 3342687) (lf 3342687)))) (node (node (node (lf 385035) (lf 10469212171) (lf 385035) (lf 385035)) (node (lf 26941055082509) (lf 1035951066443415592) (lf 26941055082509) (lf 26941055082509)) (node (lf 1745107) (lf 139653412798566) (lf 1745107) (lf 1745107)) (node (lf 17114800375) (lf 828759098391920660) (lf 17114800375) (lf 17114800375))) (node (node (lf 116558434312338) (lf 16107233392) (lf 116558434312338) (lf 116558434312338)) (node (lf 105015777091763) (lf 8265123224305089069100) (lf 105015777091763) (lf 105015777091763)) (node (lf 53332690034719) (lf 9372026976508780085344) (lf 53332690034719) (lf 53332690034719)) (node (lf 3260681) (lf 855785094605422618) (lf 3260681) (lf 3260681))) (node (node (lf 2214830107) (lf 774702702281457688) (lf 2214830107) (lf 2214830107)) (node (lf 5570617411) (lf 1117012562409111604) (lf 5570617411) (lf 5570617411)) (node (lf 15369789605) (lf 999887084514967560) (lf 15369789605) (lf 15369789605)) (node (lf 3309887) (lf 891813892429758502) (lf 3309887) (lf 3309887))) (node (node (lf 1368227) (lf 116558702215196) (lf 1368227) (lf 1368227)) (node (lf 14027432139) (lf 8265105217603160948794) (lf 14027432139) (lf 14027432139)) (node (lf 69826438324327) (lf 7305604284502109274124) (lf 69826438324327) (lf 69826438324327)) (node (lf 3359083) (lf 1044957173300052048) (lf 3359083) (lf 3359083)))))) (node (node (node (node (node (lf 548869) (lf 3211631) (lf 548869) (lf 548869)) (node (lf 1351717) (lf 126454307012636) (lf 1351717) (lf 1351717)) (node (lf 5436465227) (lf 13690830920) (lf 5436465227) (lf 5436465227)) (node (lf 110621361578709332567638062) (lf 7305631306099873546252) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1187975) (lf 1116978478555529244) (lf 1187975) (lf 1187975)) (node (lf 97318390243469) (lf 1053968763756265512) (lf 97318390243469) (lf 97318390243469)) (node (lf 47834326425623) (lf 139654083887216) (lf 47834326425623) (lf 47834326425623)) (node (lf 17114783959) (lf 855785094202769428) (lf 17114783959) (lf 17114783959))) (node (node (lf 47830836387863) (lf 116557292929096) (lf 47830836387863) (lf 47830836387863)) (node (lf 101717107859607) (lf 9150593961442522431532) (lf 101717107859607) (lf 101717107859607)) (node (lf 69825498701855) (lf 9150666053121420951658) (lf 69825498701855) (lf 69825498701855)) (node (lf 3244301) (lf 7453376403172240179226) (lf 3244301) (lf 3244301))) (node (node (lf 88521223397517) (lf 83567715975192) (lf 88521223397517) (lf 88521223397517)) (node (lf 1859779) (lf 1117015860944044084) (lf 1859779) (lf 1859779)) (node (lf 56631493189671) (lf 127554354970632) (lf 56631493189671) (lf 56631493189671)) (node (lf 3227975) (lf 1071957877524906022) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1409359877) (lf 3408249) (lf 1409359877) (lf 1409359877)) (node (lf 1368103) (lf 426024) (lf 1368103) (lf 1368103)) (node (lf 53331750395921) (lf 126457528238156) (lf 53331750395921) (lf 53331750395921)) (node (lf 1144045712696983726) (lf 7674638245168773726220) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 5436088337) (lf 139646432772103) (lf 5436088337) (lf 5436088337)) (node (lf 12819226791) (lf 1026915279751774252) (lf 12819226791) (lf 12819226791)) (node (lf 122609976631447) (lf 1144037459110920264) (lf 122609976631447) (lf 122609976631447)) (node (lf 2040041) (lf 1044949472692011028) (lf 2040041) (lf 2040041))) (node (node (lf 7896026205551489900678) (lf 1008923973335646294) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 16644513974) (lf 954865381221548084) (lf 16644513974) (lf 16644513974)) (node (lf 1144037465621479638) (lf 1071933684510195720) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3227927) (lf 7305703374689027883040) (lf 3227927) (lf 3227927))) (node (node (lf 4228112407) (lf 918817891968155672) (lf 4228112407) (lf 4228112407)) (node (lf 56629748359235) (lf 116560447045686) (lf 56629748359235) (lf 56629748359235)) (node (lf 128108608413863) (lf 104465953177608) (lf 128108608413863) (lf 128108608413863)) (node (lf 3457357) (lf 999900284157935664) (lf 3457357) (lf 3457357)))) (node (node (node (lf 40133852274697) (lf 85770966892555) (lf 40133852274697) (lf 40133852274697)) (node (lf 1035923583015338118) (lf 13690830888) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1080987069898653840) (lf 125358687682646) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 16174948529) (lf 1044949472155140108) (lf 16174948529) (lf 16174948529))) (node (node (lf 5570224147) (lf 954863185621057590) (lf 5570224147) (lf 5570224147)) (node (lf 131953275027628) (lf 8486340038001930223660) (lf 131953275027628) (lf 131953275027628)) (node (lf 16711950489) (lf 8855473095452583051340) (lf 16711950489) (lf 16711950489)) (node (lf 140204310257855) (lf 7305658333195195957270) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 101715631349909) (lf 1144037459715145824) (lf 101715631349909) (lf 101715631349909)) (node (lf 434205) (lf 116553870278708) (lf 434205) (lf 434205)) (node (lf 15101321377) (lf 720658405899026440) (lf 15101321377) (lf 15101321377)) (node (lf 3326241) (lf 828753601907441700) (lf 3326241) (lf 3326241))) (node (node (lf 53328528777241) (lf 9371954879332323426328) (lf 53328528777241) (lf 53328528777241)) (node (lf 180325276262470) (lf 8855401025763917086774) (lf 180325276262470) (lf 180325276262470)) (node (lf 136905372803303) (lf 936859778536783880) (lf 136905372803303) (lf 136905372803303)) (node (lf 3490135) (lf 909835988728627270) (lf 3490135) (lf 3490135)))) (node (node (node (lf 81000834017453136196747268) (lf 963853892201398296) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12550791331) (lf 1144026463994478632) (lf 12550791331) (lf 12550791331)) (node (lf 14430134467) (lf 131956428636256) (lf 14430134467) (lf 14430134467)) (node (lf 2023543) (lf 6125057704176870785044) (lf 2023543) (lf 2023543))) (node (node (lf 46731190509573) (lf 14362402902) (lf 46731190509573) (lf 46731190509573)) (node (lf 1387137825643986964) (lf 1080958476085690412) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610245066907) (lf 9150593986731289870426) (lf 122610245066907) (lf 122610245066907)) (node (lf 3318163) (lf 1044943975268007958) (lf 3318163) (lf 3318163))) (node (node (lf 120407194820755) (lf 8855139800492854706200) (lf 120407194820755) (lf 120407194820755)) (node (lf 140200551866527) (lf 1117009263874179124) (lf 140200551866527) (lf 140200551866527)) (node (lf 15772442819) (lf 999883785980035080) (lf 15772442819) (lf 15772442819)) (node (lf 3473717) (lf 7674737337554715590692) (lf 3473717) (lf 3473717))) (node (node (lf 1008894837821505680) (lf 85766739230748) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 119860459299010) (lf 136351925076026) (lf 119860459299010) (lf 119860459299010)) (node (lf 15772442827) (lf 7010429357724455305228) (lf 15772442827) (lf 15772442827)) (node (lf 3490145) (lf 1044943977952362558) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 286739) (lf 3375473) (lf 286739) (lf 286739)) (node (lf 55528357437477) (lf 139648446742556) (lf 55528357437477) (lf 55528357437477)) (node (lf 5302214727) (lf 15033172040) (lf 5302214727) (lf 5302214727)) (node (lf 140203907735787) (lf 1044923083875680268) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1433735) (lf 1105960) (lf 1433735) (lf 1433735)) (node (lf 4228259887) (lf 1117021358502264872) (lf 4228259887) (lf 4228259887)) (node (lf 12618104422856248672326) (lf 1117004865827602504) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16577650871) (lf 999900282278887444) (lf 16577650871) (lf 16577650871))) (node (node (lf 84023517546408279848181766) (lf 123154362794056) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 105015642841239) (lf 9150638997438796218412) (lf 105015642841239) (lf 105015642841239)) (node (lf 105784551419033653416149022) (lf 675616911396012040) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3211535) (lf 6125057710773940551712) (lf 3211535) (lf 3211535))) (node (node (lf 87971467575444) (lf 102264782405656) (lf 87971467575444) (lf 87971467575444)) (node (lf 14161633475) (lf 1117019159478976564) (lf 14161633475) (lf 14161633475)) (node (lf 13208400242012121219142) (lf 891803990382395400) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3408201) (lf 7674737338654227218470) (lf 3408201) (lf 3408201)))) (node (node (node (lf 2483200005) (lf 3506553) (lf 2483200005) (lf 2483200005)) (node (lf 56628540153895) (lf 123151745187880) (lf 56628540153895) (lf 56628540153895)) (node (lf 62128917192721) (lf 139651667968076) (lf 62128917192721) (lf 62128917192721)) (node (lf 202317723713584) (lf 891813890684928012) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 14026940557) (lf 94567060275244) (lf 14026940557) (lf 14026940557)) (node (lf 26941189365801) (lf 819749695013699628) (lf 26941189365801) (lf 26941189365801)) (node (lf 135804653068439) (lf 1080992560946430024) (lf 135804653068439) (lf 135804653068439)) (node (lf 2089087) (lf 828747003898052630) (lf 2089087) (lf 2089087))) (node (node (lf 13745439023113) (lf 1117010364392734806) (lf 13745439023113) (lf 13745439023113)) (node (lf 16644513944) (lf 13690830900) (lf 16644513944) (lf 16644513944)) (node (lf 1144036915530088606) (lf 738671705165299720) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3424537) (lf 891813892027105312) (lf 3424537) (lf 3424537))) (node (node (lf 10805829783) (lf 1143997876692123672) (lf 10805829783) (lf 10805829783)) (node (lf 56630687883331) (lf 125356540198966) (lf 56630687883331) (lf 56630687883331)) (node (lf 135805726941383) (lf 122058139484168) (lf 135805726941383) (lf 135805726941383)) (node (lf 3244369) (lf 7453376415266868084784) (lf 3244369) (lf 3244369)))) (node (node (node (lf 79791760533807327459983364) (lf 117656804573195) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26940786663461) (lf 15033172008) (lf 26940786663461) (lf 26940786663461)) (node (lf 6107603027) (lf 136353804124246) (lf 6107603027) (lf 6107603027)) (node (lf 974899) (lf 7305586274501646270484) (lf 974899) (lf 974899))) (node (node (lf 14161191059) (lf 1144014369970962486) (lf 14161191059) (lf 14161191059)) (node (lf 131953275011216) (lf 117659287601196) (lf 131953275011216) (lf 131953275011216)) (node (lf 136353804877976) (lf 8634058127770183745620) (lf 136353804877976) (lf 136353804877976)) (node (lf 2089201) (lf 7674638250666331865110) (lf 2089201) (lf 2089201))) (node (node (lf 828750302635278484) (lf 1144039658134208523) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 34638576148527) (lf 954875276826345524) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101206689) (lf 101165136265224) (lf 15101206689) (lf 15101206689)) (node (lf 3162407) (lf 828759099465662500) (lf 3162407) (lf 3162407))) (node (node (lf 10625756950164884652048) (lf 774704900767809564) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1663051) (lf 9371954895824997842998) (lf 1663051) (lf 1663051)) (node (lf 136355080093924) (lf 999913472794427400) (lf 136355080093924) (lf 136355080093924)) (node (lf 3473755) (lf 1071965575314260038) (lf 3473755) (lf 3473755)))) (node (node (node (lf 112711552966797) (lf 1035911486239457304) (lf 112711552966797) (lf 112711552966797)) (node (lf 102266259734690) (lf 1144030862041055272) (lf 102266259734690) (lf 102266259734690)) (node (lf 8043744303020015894674) (lf 128658162139236) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121147447) (lf 7674584206371291693076) (lf 8121147447) (lf 8121147447))) (node (node (lf 83418980840616371656237060) (lf 15033171979) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 30239992635415) (lf 8265060173910305767468) (lf 30239992635415) (lf 30239992635415)) (node (lf 122060489244826) (lf 9372063002007264231514) (lf 122060489244826) (lf 122060489244826)) (node (lf 3482023) (lf 1071984264730230806) (lf 3482023) (lf 3482023))) (node (node (lf 981871590655615122) (lf 837753097467265048) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1144019321196298414) (lf 1053959967663112244) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 23891583074) (lf 747685501624123400) (lf 23891583074) (lf 23891583074)) (node (lf 3522871) (lf 1044949473765752868) (lf 3522871) (lf 3522871))) (node (node (lf 2617548835) (lf 100066027552796) (lf 2617548835) (lf 2617548835)) (node (lf 128657491845314) (lf 7896125300132025040954) (lf 128657491845314) (lf 128657491845314)) (node (lf 69826572574827) (lf 8191020978444014092300) (lf 69826572574827) (lf 69826572574827)) (node (lf 3424613) (lf 8781560015069509140550) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 1204359) (lf 1204359)) (node (lf 55528357404677) (lf 8412670146501176623132) (lf 55528357404677) (lf 55528357404677)) (node (lf 7449731143) (lf 16107044936) (lf 7449731143) (lf 7449731143)) (node (lf 140203773485287) (lf 7674584201973245181964) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1140957193) (lf 116553870016519) (lf 1140957193) (lf 1140957193)) (node (lf 7449600047) (lf 819749693805723692) (lf 7449600047) (lf 7449600047)) (node (lf 14430134423) (lf 1008923970718318664) (lf 14430134423) (lf 14430134423)) (node (lf 25233924214) (lf 7453376399873705295892) (lf 25233924214) (lf 25233924214))) (node (node (lf 100615985504407) (lf 1008918475777507404) (lf 100615985504407) (lf 100615985504407)) (node (lf 7010591510958326464662) (lf 918834384642424884) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123710025195735) (lf 747674506507681800) (lf 123710025195735) (lf 123710025195735)) (node (lf 3326223) (lf 7305649331493499338784) (lf 3326223) (lf 3326223))) (node (node (lf 1302559) (lf 117657945423896) (lf 1302559) (lf 1302559)) (node (lf 15369674947) (lf 1144046255204073524) (lf 15369674947) (lf 15369674947)) (node (lf 131407277777123) (lf 127554489204744) (lf 131407277777123) (lf 131407277777123)) (node (lf 3162443) (lf 1044946175365038118) (lf 3162443) (lf 3162443)))) (node (node (node (lf 319495) (lf 3416479) (lf 319495) (lf 319495)) (node (lf 88858040197222780681601030) (lf 12214255656) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 101553901350691461298454544) (lf 125358553464916) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132507192074449) (lf 7453340366678639755276) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 936845490254913676) (lf 425995) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 62125695639569) (lf 8855256905078282829868) (lf 62125695639569) (lf 62125695639569)) (node (lf 16711868629) (lf 1144050653250650184) (lf 16711868629) (lf 16711868629)) (node (lf 1720444884563509310) (lf 828750302432985110) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1261025489527685128) (lf 1080983766396960858) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 105015911276699) (lf 15033172020) (lf 105015911276699) (lf 105015911276699)) (node (lf 193520556818464) (lf 855765297221763080) (lf 193520556818464) (lf 193520556818464)) (node (lf 3195163) (lf 1071957877122252832) (lf 3195163) (lf 3195163))) (node (node (lf 12819095707) (lf 8412670144302153367576) (lf 12819095707) (lf 12819095707)) (node (lf 98531217821735768226848774) (lf 136351656640566) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9076870068535266394310) (lf 936853181466918920) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3375445) (lf 7674755358550294872112) (lf 3375445) (lf 3375445)))) (node (node (node (lf 221195) (lf 83571943735320) (lf 221195) (lf 221195)) (node (lf 1333091880732508168) (lf 16643981352) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 5839151171) (lf 126458467762266) (lf 5839151171) (lf 5839151171)) (node (lf 1666396739890462770) (lf 828747003763834900) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 12013756563) (lf 589831) (lf 12013756563) (lf 12013756563)) (node (lf 12550856883) (lf 126455380754476) (lf 12550856883) (lf 12550856883)) (node (lf 52232909905995) (lf 8855446079352376918102) (lf 52232909905995) (lf 52232909905995)) (node (lf 1974497) (lf 999900282413105174) (lf 1974497) (lf 1974497))) (node (node (lf 85232590957989897410068490) (lf 1144042956669141003) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11732412989545260630046) (lf 1117004865827602484) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 7181492323) (lf 999881586956746760) (lf 7181492323) (lf 7181492323)) (node (lf 3326247) (lf 855785095276511268) (lf 3326247) (lf 3326247))) (node (node (lf 123705863954589) (lf 963856087935942684) (lf 123705863954589) (lf 123705863954589)) (node (lf 58829979607107) (lf 116560715481146) (lf 58829979607107) (lf 58829979607107)) (node (lf 61030076801099) (lf 130857453862920) (lf 61030076801099) (lf 61030076801099)) (node (lf 3244383) (lf 999913478834339920) (lf 3244383) (lf 3244383)))) (node (node (node (lf 253969) (lf 85764591550471) (lf 253969) (lf 253969)) (node (lf 128655344124066) (lf 1117012562409111592) (lf 128655344124066) (lf 128655344124066)) (node (lf 186922681647124) (lf 128658296356966) (lf 186922681647124) (lf 186922681647124)) (node (lf 7986798679) (lf 7674593213570546450452) (lf 7986798679) (lf 7986798679))) (node (node (lf 117108525703317) (lf 15435874315) (lf 117108525703317) (lf 117108525703317)) (node (lf 11437512784544503578662) (lf 8265096202707324796972) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1826911) (lf 8855491120846208843872) (lf 1826911) (lf 1826911)) (node (lf 3178761) (lf 828753601236353050) (lf 3178761) (lf 3178761))) (node (node (lf 1286173) (lf 1035911484024356888) (lf 1286173) (lf 1286173)) (node (lf 9371806279240076607646) (lf 1008926169741606964) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 23891583012) (lf 891800691847462920) (lf 23891583012) (lf 23891583012)) (node (lf 3162431) (lf 7674638259462424887334) (lf 3162431) (lf 3162431))) (node (node (lf 1351843) (lf 8633913981795782049820) (lf 1351843) (lf 1351843)) (node (lf 1495239061920104460) (lf 8265096210403906191418) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 62129856897071) (lf 7305586270103599759372) (lf 62129856897071) (lf 62129856897071)) (node (lf 3408231) (lf 1071984267951456326) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 1597587) (lf 3424627) (lf 1597587) (lf 1597587)) (node (lf 125355869642914) (lf 94562832187432) (lf 125355869642914) (lf 125355869642914)) (node (lf 62127843434569) (lf 117661435084876) (lf 62127843434569) (lf 62127843434569)) (node (lf 1144046262788374758) (lf 7674593209172499939340) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 2214731785) (lf 126452897726504) (lf 2214731785) (lf 2214731785)) (node (lf 16040468655) (lf 954857684640104492) (lf 16040468655) (lf 16040468655)) (node (lf 16577650887) (lf 1035947767908483144) (lf 16577650887) (lf 16577650887)) (node (lf 2040055) (lf 8781541973183208931348) (lf 2040055) (lf 2040055))) (node (node (lf 118209782210711) (lf 1035944471588290644) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653869361651826838) (lf 1053942375476805684) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 140202699612375) (lf 909804095508938760) (lf 140202699612375) (lf 140202699612375)) (node (lf 3277077) (lf 7305658338692754096160) (lf 3277077) (lf 3277077))) (node (node (lf 6375612447) (lf 128653061865496) (lf 6375612447) (lf 6375612447)) (node (lf 15302557890) (lf 8264979114614571089974) (lf 15302557890) (lf 15302557890)) (node (lf 131407277777095) (lf 936845484885409800) (lf 131407277777095) (lf 131407277777095)) (node (lf 3342667) (lf 1071984265803972646) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1630343) (lf 3441023) (lf 1630343) (lf 1630343)) (node (lf 88859811120685952352403462) (lf 1035930175722176552) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 132506252353681) (lf 136353669906516) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507191877809) (lf 1044943974596919308) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3422724115) (lf 12214255623) (lf 3422724115) (lf 3422724115)) (node (lf 11216124826914795094032) (lf 7822257251347178405932) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 16711868569) (lf 8265123241897275113548) (lf 16711868569) (lf 16711868569)) (node (lf 17114718399) (lf 828752501456273430) (lf 17114718399) (lf 17114718399))) (node (node (lf 10268893333) (lf 1035951068658057312) (lf 10268893333) (lf 10268893333)) (node (lf 483381) (lf 16107044916) (lf 483381) (lf 483381)) (node (lf 1843423) (lf 999880487445102600) (lf 1843423) (lf 1843423)) (node (lf 3178785) (lf 1044943975939096608) (lf 3178785) (lf 3178785))) (node (node (lf 14966841503) (lf 9371909843336049639448) (lf 14966841503) (lf 14966841503)) (node (lf 126457193447558) (lf 8855355989767643299894) (lf 126457193447558) (lf 126457193447558)) (node (lf 9076870068535266164902) (lf 936857579513495560) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490133) (lf 936853188446388286) (lf 3490133) (lf 3490133)))) (node (node (node (lf 80999653353768227677749252) (lf 10200743947) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15772016813) (lf 1008918473160097832) (lf 15772016813) (lf 15772016813)) (node (lf 14698586323) (lf 139652607492186) (lf 14698586323) (lf 14698586323)) (node (lf 1859795) (lf 6493974571253223391252) (lf 1859795) (lf 1859795))) (node (node (lf 29138736029715) (lf 13690830859) (lf 29138736029715) (lf 29138736029715)) (node (lf 12550824083) (lf 139649520484396) (lf 12550824083) (lf 12550824083)) (node (lf 1558297154224275482) (lf 9372026971011221946454) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195139) (lf 7674701301061115166742) (lf 3195139) (lf 3195139))) (node (node (lf 102814874558611) (lf 85772107743256) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015911309487) (lf 1026937269984591924) (lf 105015911309487) (lf 105015911309487)) (node (lf 15369789603) (lf 747682203089190920) (lf 15369789603) (lf 15369789603)) (node (lf 3244337) (lf 127555698196516) (lf 3244337) (lf 3244337))) (node (node (lf 123705863905425) (lf 1080949679992406044) (lf 123705863905425) (lf 123705863905425)) (node (lf 120410282221763) (lf 125356808634426) (lf 120410282221763) (lf 120410282221763)) (node (lf 199018786078794) (lf 6051198665889813790732) (lf 199018786078794) (lf 199018786078794)) (node (lf 3375457) (lf 1071978769453793374) (lf 3375457) (lf 3375457)))) (node (node (node (lf 385055) (lf 954848891969896476) (lf 385055) (lf 385055)) (node (lf 3288702989) (lf 1053965465221333032) (lf 3288702989) (lf 3288702989)) (node (lf 14295916693) (lf 131957099724906) (lf 14295916693) (lf 14295916693)) (node (lf 16712130791) (lf 7305703368091958116372) (lf 16712130791) (lf 16712130791))) (node (node (lf 116558702747794) (lf 16107044875) (lf 116558702747794) (lf 116558702747794)) (node (lf 101717107957927) (lf 8634058105779951190060) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332690001999) (lf 9372063005305799114848) (lf 53332690001999) (lf 53332690001999)) (node (lf 3293449) (lf 891813891624452122) (lf 3293449) (lf 3293449))) (node (node (lf 15944730714125) (lf 94568200896536) (lf 15944730714125) (lf 15944730714125)) (node (lf 6644359235) (lf 1144034160575987764) (lf 6644359235) (lf 6644359235)) (node (lf 15638241445) (lf 127554086502408) (lf 15638241445) (lf 15638241445)) (node (lf 3350935) (lf 909828290939273254) (lf 3350935) (lf 3350935))) (node (node (lf 12013854883) (lf 117658213859356) (lf 12013854883) (lf 12013854883)) (node (lf 114912724082829) (lf 9371909862027747311674) (lf 114912724082829) (lf 114912724082829)) (node (lf 61030076833839) (lf 7453178237092054122508) (lf 61030076833839) (lf 61030076833839)) (node (lf 3391851) (lf 8781650092559614853200) (lf 3391851) (lf 3391851)))))))
set_option maxRecDepth 524288 in
private def p41221 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49601d8124824700ec09143c1807e0f028bfc389207d093601e824ca2fb00ec0d78141024145ee889804ca2f309e410e517780ae02f40bc8152a2eb159c011517388061112870c0a121c145c62a2903aa16315fc1ce4085810a14cc858516f8c6e45b62a58448a2d715040f243c3807e0f0a8b4c52b0a5a459e23284f28efb1f6c3be479f8efe1e7a39ac8330e694286850823ea1f7015404d827d005a017a3aac01521f61d528b2c0bb025a042a8b1c1b922694586109901ca2bf06bc049515d8226036a8adc2a50c4d45661a089f4810b02a420580848e271c4c0425135816a024a393d0cb00c51c7e404871e8e2300cc04280330e22208c39391350215455e1e291558c5610ca8a9c7830ded454601980590dd644fa8a7c03d0b4e0f023fbc81d0fed1c3e04287990e1d440e88181d0a19f433c042514d816a43428a5c7850f3320d43cc50d18532024a549c2c301252a3604290d102192a265448a8d0bfa2a4a8a4c03d0536024a8a2c1a300ae45128a3c2f12159451606182f121c9450e0128062a27f101c019837b227d4506019913f878a0eca89dd13b010944f63d58432a2771c4437d80508e2f1c5c0425139890604fc2695137806604c4086513585d20912816c53320591c363868084a267428411c481d906e207432b51318c8a0b32897c03304a200a4026475f8df61d7a896c403088544ae098809f04a60a3485651298a6610da893c08901221ac430490d78c520b32856c03321ae1f6c3aa8237001e001485650d780661bfc39590d6a19f433c11e477b90121dea892c6450591448e04290b1a1620742890d0d30e7142e600a808521721b7a88fc03b037a1274091511d83ee08823c6c77f0f19446e31c82cca197432c0425119850a445e0fb821ca22b1c3c042502d810a10dc816870ca22743a40e55111828e0cba887c033012e017c027910d8df61c1a885c45509f2137a84ac03d2129442614e8372a20f113c23950f3a1e62f8a882c33f17c51dc641b8770a207434c3a151018f6a1dfc38550ff815a0a1c16249f7867e27da87ec66909f61bca373c6e70f6943ee3ed86e4a1f30a6c122475b902e1d6a87bc6ad065543d622790928de31bc43df50958536425282fd05f0a6d43ce19f8b3ca1e320f43e5c8370f9543be29b905f0d3120a641588288e2b1c5404247b9906e1ee2876c6730a021ada875c1b706ed20e641d883921151d464118750a1d31d0c37dc8230df5438601b825321c1439e09881caa1cb00d404290d10221438e059854b03d14386013804c8e0b20d43825099a1320aea86fd0130fd5433e8678750a1971c3441987028e9f026c13e82ba8dd71e34373c0850dd61c5a36ec74f0eaa1b7437386f70f16432a86ec7110109432e86580508f0f208c3c350db8eaa1f6c3c550d986f612241dc50d7809a000c08542bd857a021286ad0d1010943368668084a1a7208c39350d18e4e433e4118710a19b1c4c822810a857b1c5415e87618dce1d82865c00707651c8e4198722a19300d4014809f0262431e0269097810a425c37b473b90121cea854d0a90e9d43160d0810aa1870a9c18e50c190661d3a39bc8350e6d42fe0fb82768f0720cc3c150bd82aa42ee0428737217320d438750b78e7e073285ac0a52167072c04290b1a12e1cfa857c08905891ca639488090ea542b6085804d21571c8c854c8330ded429e3a0871b906a1c6a852c6e70ea9428e41e87ff906e1ffa850c755010a1b9c38a509f854609ca84ec0d102e9426e15c9099810a1d7484bc8330e1942560fa8244a02b120c07e4815807a0a9c0fa82468ddf1bbc40a46ed8dda20a434d476f804208721b8c66920290dbe1b8809106dd1bce214906284031bcc3b741ff83fe0804332509388ea42463df86990de31bc441746f58dea20e2847c119063942363358694a11719a435b4763906e1d8a37ac6f5104a1a62844c677075a123a843c6690d3142160fd8022a10719d435b476d90761db2840c5350f7220dc3f0507d83b241f283fc1c320fb03dc0c7507b88aa137a83cc44f08e9207e40f86568f7720ac3dd47318de21cc283bc7b70f9320ec3e45075891e1edc3e1c83b0f8541ce19e82dd04e11d964158764a0e301ac0ee8190a0df08141528270a0db19ec835c109092141a6151826ea0cf0a8413850658d6618b441c883b101d418e34a90618a6a417e414882b0fc541762268472a0b7007c1cd5059867a07dc82bc2a304e1415625684a501b5414e1c483e6a0a30e241f7504f8276032407c504d8daa1b5c2e9504b85761d3c419875ca0930a3c15e83590eba1dde4198776877b00fc1df868b0779411e3c4904590121ca2821c03f077e41062cc85a30cc907ee0fc81fb0cc940fe01f83bca07b1ab40a684d2a07706cc29450398292134a3e9c8330fa540de09d80c901f507ae043808d03cd07960f5808903c940d62a28448a0670b34818c09103cd40be05882cca05b20cc3d5502b889240a6044852aa04f06cc0f050238706408a812c03f07020efa811c3fd07cd40860fe826ea03f0f4c2ee501d8d2e15c480dc8270fdb20dc3f6501987a6138a80bc6690b8217ac80ac6970d6a2094809c83b107140463368698a01f03640b7500d8cde1a62805c46108c6008a126c1fd05420932804c4f9200f115426e500588424012662c42308523312802c3ad078d) (q (ReplayFast.packedGroup 6 0x394e72984991c9d43560cd90d5021d4aa60db833905460db2953c33920d14a9629a87e10fc61ee441484750c9a1a52951c7d110861f3c3fe85ef0bb2192c35952a1896a0e6a167c0ad00e90b1e167808b058d4a7e0378194a53b404c359529b838614da94cc44d08e94a4e2269292a52f14048768537252b1f9c4215293a1da11d43dd883ea5231194277528f819605b2946c5ef0d694a2e1518374a5130e241df52878ade4a163d18800a5071004940c383073549fe27d8536a4fb1ee43f6856f0ca211ca93dc44d24f31ee4239527780de49d60b18192a4e717ac35952718f2e1f82937c11924db1a3c259526b8d1e0c6a92fd25f0bb949a62808536a4cf0e141cd526589ee422a2eec5ef0bb9498e2ad85e8a4c30f8c276525f8fea1e8292ec7b90a02496e3f08534a4b3058c27752578abe008a92ac4fb09c1494e4178698a4a30a8c1b9524f904e1a62926c55f0aba008a925c45f09d92a4e1608a92a49307740eb8092a48f052c0c752458ab61602921c7a70f9d49060fb8270a47f016402a9238a47b0164917523b9052200291cc42507ed48de363833ca46b442c919c7cd246320a434c522f8aaa177a271c44f09c543ae151833921d548b634386caa45700dc3c58787214a48a686e800b0471473602c84130e193c1605580929dc30e0481f47f78fee164275ac1cb239a017a758ceb103423b82758ceb51d6206a47824eb5834e068c0d58eb4a3ab02cc8ea4ee1834a068c77052278e0a1e12912c3b32447454c028500f835a129480784e703ba14a2910c1b3243f02cc049521d8e461c0a90dc18100bd48662b085e8a42f0a3c38a877d06ad48568a9804ea4270a7c31f86208a331464049801702dd484623284eca41f06d4068816ca01f139c80751a581164694906c5610c45482e33281fb00461574111517b833a45ea904c1a705e2042a903c4650a2e13b2902c16d02e2036427647558eaa08e2901c1af03d147ee0c591faa40300940bd8060a2eb15a48ba51ff8b5216bc332438d871a0e2c33251fd8f1a0ec28fdc54f03c947e68c0839aa3ef1fbc3e684dca3eb113c26e51f389f20732857c091215d47c60d781e0a3df07bc89790a9a15208da075c34501d544c605a9130a3db190c1664fd5881a10247ea8fc723d7167c1df51e988161c328f3c381094240fa8f2c29d0589478e8868060a3c318a430251df8c8e0b3285bc723216d467e0dd829d233d477614f82c4a2bf00ec8af51db87e201828ecc6d70599475e26a8156a3ab15140f351d38c8a11228e3c1bf238d4746091801f207d473e0e68061239b1c143a051cba3020e7a8e4c315061e19928e3c2ab0125471638e8706a38715842de50e9a1d207328e0c6c9234946fe0108220a37b052c19751bb83f60882371c10d208a1b8a8dcc641015645b28dbc4f30a5d46d637b90e0a3670e041cd51b1844646be010839ca35b1c3438b86f70f1a01448d5c007076146a62448110a34f1c3485b513d8e1a44f28d2c2ab0c49468e0bb80fea24304348908154a3431f64303519f860a0db28cec2e906d9466e24e8126a33309e403a51978662054a8cac1fb0445464e37d8050a3230324090518f85561afc1b9518d8f5610c28c5c6c905560dd28c4c57f073d461e3e38656a30b02bc2018074a3070e041cf5181870e0e14332516584f201c28abc1a50e19454602690ab218945163548326a2870aac35f8374a2831f9c29a51378166110a899c4a1078144ae09890c4a2531ab42e85127867e03aa18fc68f06310c5e18b865d063d1c4601e8710810b02a4042510f8832449a393c0550e4d436601b9132a19f00dc86750c98152455a819c40f22a11b7601c86dc9077066c86448378712410a41ac40b225120ce14782be90570a4c8a2482388224362410c055221d207e05890329037066c8b24817807e44d2406c19b226d202e0cd912a901310248a0480380aa450a028c03300a10136019804c809f00cc02740538066014a0a9c05702a508de01b823680c70154031406780aa019a0aac05702a9055e02b8156876b00e41da43b380720eca02fc05500bd0f6e02c83da876300e41d843b980720ee21dbc039076d08ee01b823a847f00dc11f4239806e08e211ec0370479044601a8110821b00d4086410f806a043a085c03502150f6602c83d880c30154030406580aa01923fcc42507e90f7602c83dc8fdf20ac40f47e990561fe23e2c82b0f891e4641587908e5f20ac39747a390561fba3cbc8370f451b8641186e08e3b208c38e470d90661c3236dc8330db51e0641987968ed71e043b547338f021cca3f3c7e90fcd1f463f487d08f8f1fa43e347bf8fd21efa3d4c7e90f511e563f487948ffb205c40147fb902e1fea3d3c8170f4d1e4e40b87928fe3205c3f8477390761dca3fac83b0ff91f7641d87f48eff1dfc40647db8efe1f723dac77f0f691ba63ed86e88fb31f6c405474d8fb61d323bac8090fb11d1640487448dbf20d436f474b906a1d2a32bc8210cad1dce40d865686971dcc1a546e98eea0d2a00ac6e900291b9637280148dc71b8c00a46e18dc2005236fc6df00291b6e36d8014a2f7027c019917aa18b030c01a90c4a2ef06648bb50f9807a43e281ac0b32069091601e8244849300f41244247807a091a125c03d04950efe01f83be824300ec09041278076049a094c03b0251) (ReplayFast.packedGroup 6 0x6c9d68f7d073e172445182cd27394eb60478087007a006c1e28d8b073e1724451857f059a4eb29cbc8ed085223f2467c8c527b2233c25b808d010e04ac0f4801701fa23649ed8d7f27ba04b46a048cf919e2362912c013000a4892467c08d010e4f6409581e9118a00fc01e803b27aa233c29693db11ce4f7408488c1272e16f42df86610d920c829eec03b1ab14f6e01f803b078a3b9c0988f3ea72f00fc44788e711ea012c1d68dc2a53b24fc94e9396a7b3231446c93d5011a1b34369852d097e4f429ebc5530add400e01d90028207041408190b8a44f489c03053d5807e3fd46e9c3c51ba54f4e1e28fcaa7a321ac214887091471724449842911454f3e89786f7046a1c329e6c03f007a363c7a482551ee94f2e01e8d931e9609547bb475f8ebe0aea9e4c0872791233e0468681119d227e01f803b1aa235246ad8d4d0b16093c44f53c98b9211229d3c3ad113d4a76465893f045e2272467c67d0a59231646788c4a0073e748018d35007648360968d4ea00700ec6b98f9d9f3a04c40998e4c9f3b39840978eb68e5308fc39481109b73005c07e48cf8d56233a494c1311e65240e04386410891233e095808d010e1b4c0f48449120d232601d8d5705e236e2463cf9d1fea162c80148c58d4e1b3401f803d10ba131425f89290d4a0c8c9d388c5118e23d42df88c90bd624c44938675278d232633d803f007a16fc2f58903278e23b2463c03f007a232c46488cf119a19cc2df85350bd64a743ef48c58b06231c11788c4925312fc26286cd2792483449488c5119924a6366920d011a12fc29693cb11ea236433c83ad12514836047803f007a19fc2de85bf0da64832494c08d0a5a00f44988927125214d43ef90130d66162c7ce53cb807e3f2a9e4c08f011a00f401d83170d060c7416b8372a283450435b53c78d6645068a08842a78b093c6d153c382c6063a9e0c03b026204cc72a53bf826204cc72853bd807e00f430985bea7771ee423d53b985020b129dbc33f11a54ed601e803b06c60b5c19053b3807a37447cd82511edd4ec60258d72a75f00fc01d8ed31b5204c4797486190de21841d68866a75b360c1278d9aa75700f46c58f7304aa3d1a9d2c25304a23d3a483c03b1daa36b40988f30918f231c49f891f274a24a2463c8e7272e243c48388c70a694e5e01f803d075a3e4a463c44d0fc61f1484488d8918b231446588c9272e231a9d4c03f007a4e8a9d3c89d113622649d2c53524f61f829d1c5590b794e8601f8da9273f09447ac539d807e36a41298fa2a737006411053998cee461c8445397889a422429a87c30fbd4cfe043933ea72b039494c53938dfa1e241e283b1000e013a9c8c28d21b11b7636e8238a71f035c066818ea71b09dc9c5c2d706794e260f79387852a08e28c9c43123261eba9c2c5a7260d4e0e79582531e454e06045937f8d92189a9bec40126f70e0c1f35379816215040f35377817a05fc0aa53758522026c86e537383fe09129b8c3db0c0a1f643ce536f89b6055a9b6c03503521c521c8c3910cc94dae04393698706008a09dc13b02454a3e0c4928ea6cf069c08851218342030c0bc812d22412d7e0c88195019605d250bc5e113d30e441f449b78ffa1f3a4b2c9e9136e25940728a16936f038407489b693d326244f480e316bd4d9601e8092a6c7209c9b0c7ed0add4d7e22e87c18d1e19922bac47b0f7a1f043f8876b0aea194c173535d8aaa15ba9adc1190d1e4d6623284ed251212ca9abc1b1257d1da627d87690ca219349aac5d921461aca3b4c4fb25464d323b3c21305ce1d9c3b487f10f7e15c43288474a6a719442ba5351902218ca943c5ef0aaa4a1c2ec534f81ea06529a6c4fb09b94d2e2f685570bb14d263d18812a68f0374173534189f24d029a2c3d31fa14d0e211862ca683042476b533f8c6e112299ec2e10cc94cee80986b4a673195c99bc7bf08e54cd63438528a66703740c9533188264cbe30487d90e294cb61a88370a6570f4c2ec532987a61372993c3d30bbd4c9622f84f2a647009402653218b2e199298fc6ef0c590be6337931e8403080417c531f85f24c7634c8201840220c298dc82f20194c6627d84dea62f0094027910d10054c562f78fdea6271fbc41f5311854207f412350aba156042a987c29b260d4c363258651091d4c2e1019309840a1992983c1f5048d4c16207837b0772452c1ee5303870a11741cd53018a8214b297fc0b5088d4bf601b81ef0db54bee209837b0b160ee297cc58b076d4bde0618a8ca5eb4a441f752f380b2104438652f1852606ac86e52ef8136029468952ed836e0ce40b652eb8baa09c2974c6710d694b9e05892e58362024a971c0b125c306cc04952df85320a0496ec1f704dd4b6e719802b1d2120e641c8824a5b3155480e52d7a0361a5a96ac46524b14b4e2aa8574a5a318bc967c6ef10594b363dd8800a42b48541d850f1a1e2137a965c0b3015637b2911c409078a488c1db4e7b851a0a4473d52c985d2053419252c7804a0fcc03052c5878a0eda961c1a10186054a8edd10d00bd475604b802523aa1514221817723b54b06051840715194afe1518092a57b02ec0618ddaa577035c0ba52b98dbe1be2546c03515194ade2bf8220a56b158c959c68d0cc94ac604586c90c450afe31582bea55f1284956c1b501a204a2955c4990781))) (q (ReplayFast.packedGroup 6 0x644318e531d723b94760849b0926094489786650dee1cd44378edd05fa0b84198833722ee3aca437c031033a0a4c436c8490e19218e0a6856d090a00fc018886310da09e4437912f1ed23c5c736849b092602ec332880d0e4a1c1440188711c2a3d8c941860700b23d92438c2fd064d21be01f80310dee1be4391874b021a043c0048003001e02ec3868e6d045a0862436c08f010e00fc43686f7225e39b487082c51ea121b601f80190e46043408780bb01860bc472c92a71d29218e0a6803f002e006403f81a70342066c79c8f171de63cf4128849b092647bc33282e9066e0b822c9c451084210a4451887310c61a6c413882d104a1fb43fd90130b2621b41cc84d290a7170c34593a88b2721c42c9886f10a617ac3098875119319a435945938cd6154c2c9857310cb094442b4853807e00f434585c1109b15442b7470f87c617a235bc8a3029621cc34d88270f72037423d848310c9181e178829321a9114e214842108a200fc6e086b7007a363c01d8d51083a10ac04680310036114c095814b029a34e46bb80bb03361c3c24285290a5a1354357884d219a437488a871705de0bc43cc877f1b6a1b246e286070c1217542ab82332732115c37083d9005636f468e840107d1213601e803f1b1e0a541498dc50d9236d2387c03f007635440cd80bb007a363c047808d151a0a541498dc51b6a1b24295837309aa0ce48908d628d6f00fc046805900ae214c6de8d6309d2356a229c03f08a20234043845303d235da229c03f08a2370c228803f007635440cd88a309a21214269803d1b1e10742158453090634e405d812d275a0a541468dc50c723672229c8a3007e1144269803b1aa24f4409684831a71114620e842b0852228c1e2870f12b21a6c4138825105e1ee480987e7109a2324490905d08f611cc29b864d08a6114422789370d6e04b448c88708d6f24b4429803d007600c46ab8d4b0a3e256c35b86b3033a0a4c2c586eb07712466095819b021a1cb43c683b90b061742464c84d08521c3c210891911460e642e9484d914610a438789590d3620bc3f388270f720f1420e842b27aa36c49ee88d31a8202ec46493e5007a0f146cb93dd10a6023401f812b09720534496852d1afe0eb40cd8951109a1a142df82931a89232620e84210852228c26984c9124204ac24284731192113c49b470f878a107421088a3011a1c3c9ea8db127c212146a984d3025623246adc6cf0a55354e1e288a311a635049ea93e1090a4f74046808709721b3c0f4852b1afe04b44644d458d9236ea464c3c51146234c6a093dd27aa023404388c9109635fa469c14b119b120c26948c98336135405d9121021a35a439284e90f324fb46e5489f8d0a4ef2426c6af007a365c01890cd0e2e0bc43bf8dbb0c121b246eb470f878a1074210842b0852228c046803b00621b3c31a86431ace227c466870f0a5a36bc6ab8da109a2132423e812b029605342768d3f1afa02ec0cd884d1192375414890cc9193023c04682e906ea2322426c055109a1004691470f8856108420e83c50c6a190c21486cf1ace227c38788cd89aa0234043803d007600c46c58d951a9636646c484e90522364402c837b07b21e7c38b819b1ade212e0a681e88e1f119424284d50076212c274870f1ab6234c6a9484b811e023401f803b1baa12cc2c5868f0d160dd446488cc8e1f121426a88a30036212c25c839f0b8635140cd870f0b1623d2387c0311b4a3734146805906f61c3c1ec4d459a8a162c6d9814d1b0135164a9905f0d35212e26a88a3011a021c26981e90906212c6c08d7911a70dec97d885da2960f62425c85d033600c40e3812d109621ec6a18d3302c60a5415e834111a5227e214842b083a0f1436786350c86359c451808d27de14b48b4848509aa0234043803b0062227c24184b903d24fc46b5829527e6351c6948d45017a05e402b819921794fce9f893f31aba34ac0cd80bb025a4eb29f9c08f011a00c402b80c3034220ac97b911521ca1cdc174815506ea071c6ba4d6b8076356c6b58d43224236029f8c03d0076352c6af8d31224235ba44fc03d0076006c1cf84d32506170c2bf812b11ea227c6a58d5f1b32362402b81a105224bda44fc89f0b1636946938d6b051a01549f453ef89de4a4423e84c89acf228c047808d007a00ec018801b003214ac6d78d951aae375414a858b27de359c02b81a1222a1c5c39b878d0efe18142ea83ef1b924bec24284d104ee052c0a683311a7e45dc6be53ef807a02342958d951baa0a5401d8d57114600c400b816f27de1344095814b029a065469f8d7d26fa02ec0cd8dc900b2433417490eb11914fbe01e8d951baa162c01f803b27de23249f884b30d1e1a2c46653f1807e00f401d865b0cbe198c2e0832111994fbe00b808d067205d29f6c37b07b14fae2c58608a7d3068497b5127889e11cc3db87c909be05e48939176a7cf434c0874d119a22344c0bf8d5c9a2306040bc8d10a7cb4f440968536a7c70234043812b03d2400a9f0c08d27bf1b3c29653db80c247168e280eca7b3015402c884d1a3610046d553ad951a213c25c8844919f0a541468db30c72366a451c08d010e231446786ad11b223b445184b7098a07a49d6848320064f442e38860a75b1314356803f007a3df49d793d110ae17249cd93a09147023c043803f007a) (q (ReplayFast.packedGroup 6 0x17422c3c8510b0e24fa431c08d010e029c43148cd807634a404680870336218e0f48d2c8b0f373401e8d31007634a401882ef1c2a350c168932083e734fc4668863007a34c401d8d291a6a00c42a08d2d033614f469e8d410812029c3568587075a121c24681f31b9a253402a805900ae343469d8d2b09d24df26e6c03d1a62023c0438295051a350c88d8d32929b066c38a90a51b9907ce69a86ad007a34c40f781f303e234bc3f588250afe15cc34a894c9b9b08fc2c6c2e9065907c60f981f10ee5161e01e8d31007634a4018884f125e0bbc6e6829305e2437487287870022031406383b90b1a161c6fe4dcd9b9a350a70ad0dd0f0e0ee4008837f06fa439417a8dfc85df162c14a90dd0f0e0ee4008837f06fa439417a82ef1bfb1a543b98824919b34d44668dd5829a34b2466cd3f0a7e23326e6cd3706e21b2449848cd807634a40cd803d1a6234fc29c808d007e00c44518851124e14b4294894509920eb4243848d0752117c49f8685119a34f46a080a70d2a209c3f68dcb0cca170416886c9103a34dc0f9829305e242826e5c5510af215bc49e48cd8d5e00ec694819b007a34c404380310892110c314861307fa100c6a18d3b1a1a0a5404c93308a730234043803f007a00ec018853105fa233445185391a7a34e469a8d291a7e112422183f10dd60534696819b1b9614a426a83fd080634ec6868059081e0dec6a083d90132191499f879f1a6639ec38b4dcb825634f429884851a82256e01d8d290336021c224803d1a6200fc69c80310c8a4cfc6998d431cf6029420b858b12320ee40068011151924663c48787208a4374004810c8dd7021c2218449007a34c401d8d29007e34e401884d1090a35a469683fd0806066c69d8d0d00b2103c04c8d410c8a4cfc6998d431cf61bac97d45398a62228c466803f0a7246f46d44539923214e4451832e92330bf446680871b5a1cbe22486411b6114e645182fd119a14e4043803d029636b46c58d83089236c499f8db30b1624642e1939a8a73233417e88a312b614e43f188290e5e04e46dd814b029235ca6ddc69b10e5256e466808712b6112431d8dba9b8b15642c04dbd807a234c6c54dbb92b6021c22486471296359a6d0d3c51b2d359e01e803b1b16353c6d98d9b03de066c20b858b049e029442493908f2b1e54417495b85fa252c6d6491f851a00c488a871527221b7c852858d0b0e031406382370ee6040c412869510e5233648f88a3237a23324a9c293228d252e45188d2923324644a9491f85fa228c043803d12b6359c7538e791d56112422183fd0c520fc4751840f06f6217431d8ead052a162c9b889530bae4a9434d891f104e0e643f6856f129535ae01893c10336431a42ec37b081e02342c1889f0a5a14ac24284d510ba0ee26b3c95b0b7f00fc74e45bb8b7e19642dd495b85fa240c6b3895b273639ba4adc03d1cee0944451895a9ad30234043884a9acf00f473b88a30afe39bc128895b914a2466830869a919b0bf404388cd1d1a11243208e90919b24640a488a31199246645189190256233248cc8a312b62464466495b9146120c264491985fa00f401d801b002e006424284b912323f5c7c08ed51e623f6424d8493013e066c1cf8d5b0af23d6c332912f0dee1c8c406810f01860ba41788f0105c20cdc7df4919810e112448c895b0c8a355c6adc01b2311355e9d293aa92b700f47c282530c8e3ea248cc2fd11462294952889890df00fc01e8f7d273a19147e645938c823f3217ec8a3007e00f401d801b002e0064215845105fa36a47be8ed31f963f342c98e890906134c2649039073e04ac242849b09263cbc2bc857f033619947ac912f0dee1c8c406810f01860ba41788eff05c20cdc7dd459385fa00fc2288da91f9600ec769803d1efa1074210842b0852228c04680dd025e009c05d886f0dee1be437f87230e0a1c6c3b092091f762464717895b0b26053c9bc818702ee3bfc07681a108e2043424284c88b27114401f82fd1b5200ec769812f1146164c268495b807600fc76980bb1b52009c09780dd007a3df404380311f464e7414682bb04f201d4038840102ee3f1c076805908e21c3426981a1029e061c77f4919807e36a4013801900c2200c0bf8279254e3bfa437c03f1b5200ec769812f1f9a00f47be912f1eb2114e2bf939a85fb114401f803b05fa256c77242fd85fa10a42288919011a00fc2298e9b10de14b26a9c57f050e087a437c6cf11f9114e17e88a308561084228845310de1324238814d02560234043803f002e009c05d895b1e7a11f46a28e3d1aa605dc0bc80731e161004276816e9aa700f401f8f91004e023c076871f0dfa44bc8708f6921fe3eca6a2c18127b5256e17e808d0a5a1b3c9cb495192a23bcc0bf8e0692a306040bc8dfc926f1a6c490c6f120b924660a5886e90e31c8c085486f85fa218e45184d085fb228c46982fd0256114c228808d010e00ec43181e90d6d218e09981311ca51ade01f803b1d7204bc73142fd88a6114420e84210856006c35b859309720e7c242803f007a00ec00c82fd1f263b9c74e814d01763cfc4068725208a1c1437e912f21c23dac7da821d04f20a1c4018e3e85fb1214451808f010e00fc01e803b0afe053417e8ec71e3e39d401380bb101a411437e804d23da4f3217ec14d0afe15e401f803b002e) (ReplayFast.packedGroup 6 0xfc01d8e4f1a7204c445281a90816028c01880550e2e1ed404284351cfe18a44ad493189aa00fc69c8e9d114a1ab401d8e4f0352102c0518031029a24c438b87db0a1e121449cc54d09a124d60f782369263021c01f805500b2015c6f48e971cb2061c466c40100e5229601e803f1cea0a3414a8e7f1d3e18e44ad4875807e015402c8de926fa3a5a434c8cd0b25218e2fa858e8dd71bc434d46bf807e00ec32f86590965181e2a4803f0b2607cc27b80870076112422183fd119a393c74b81a90822181c23e84ed0d561afc25c86eb124e24d428486cf128d1bae0f984f70b2600fc01d80870886233472781a907fa3a5c2088607089211f427686ab0d7e12e420d86eb12721a6c3ca83c68dd713ec27c86cf12611afe01f803b1c9e34e427b8d6909a2398c25981310d0e21a443584fb10e9181e01f8087088623342018de900aa00fc01d8e4f007a39d469c8087089200c4355864709a6132473f812b090a394a2c9c087007e181c35f85490b26112235fc6070d7e1bac69a8549010e11246d88d5b12824cfc3228d831ace35ca375c1f3082a181c00d86bf0736100c1fe8087007a00ec01886eb114a3f4c76c8f851c6601640d48489012e15242248db91f52218c7294db9807a3e1401d8ed900360e6c1fe8fd3006218fc7f08db9052a4bec0958918914b181c00d86bf073e356c2a4808708924f243228d57113215cc45246eb8c0e006c35f839b08060ff41f881f3010e00f401d80311c9a39cc7458de51d2206a42448025012e356c73582510a7239f432284490a96053c8018867240e1bac434894b89b6395a35fc60703e600fc01d84831d12393420a81a909123a4435f8e61120f152c48146bf807a39cc01d8e4d1a6a021c01881c30262053c42288671ca612d48e98e7c8c0f00fc30384831a6a3a241e28e8c8c0f07cc01e803b0062252c20a86071d1a36b476a8f81035212247ec8d5b12823d6c4838f310052094404f804d0dee1e0c391810f101a002400893cf0771181e0f9894b082a006c1cd83f1007a00ec00b83c51b6234d46c58d4f27b225040d484891ae6029c29986bf0d4e1b4407e8031025612f4303892f1c7a24c235fc9411ae600ec6a784890352006c1cd83f127b2105401d8d4f007a362c01886a709a6251409582ef0c0e36cc1b88da70d7e251a4a5c1f3007e3a247e489411e5e14cc4a54941829225024a5c03f1b524ebc4a58f2e9d4b198c32e84b29d371bc42394e9584a2226a73dc08f011a1b441ba4e538142094c146870d151a1bdc001804c9c7b0bbc1b84e15811e021c8ef4dd58a6612244934dbd84a247ba69fc27d100644340264d37855a094c9e648399072421a695c27d213114e614681ef04fa1c9c03183ab0e0e1d4411c4457849e4e420f9c53903e6115c4668dae92b7023c04382cc88af14fc22b494d82c64e2a432c689276914e622b81f30a7214fc432494b813e00fc01e803b002e0f147698fcd1efa066c6ad8f59225e1bf43a291a3039924f679883c51e5d2196432893d1283120c6dc493d8296052479948cd89062332432c03f002e21947e5891d8906052c07e486590c60f142a48864919b052c6dc4865813e00f401d80171fae3bac7cc8ffd0906052c0cd8d5b01f63db40bb90e9225d218e00b885d82564052309cf43078a3cf222bc5391146251422b893f0cd61a5441387b903e6120c23d891c88af115c29c88a3128a21440f98087007e00f401d80310036184c42e88d3090636f46d78d4f099240e4269839f090a1a2c6b9812b0b8615e422489430b8236b421685eb0812181c6d383710d92251a42ec6131146234c6d846139146021c00d83c50c26252c7ec848308921324429839e8c270f144518087007a006c4698483073e356c2e18449113a3e041288f5a8b0f00fc01e8827105a1fb43c98dcb079a170433286130c2e0b444a18941103a108c2aa8917073224f22b9c5730d35115e29c81f30906228c01f803d11a63df47e68d5b274222720f9c539007e00f400d81f31cea34e474e885d08ae0e742bf886288af21740f9803f1a7214e44a6853903e600fc69c85871d323a7474486ad10ba251442880a3007a39d4018812b10ca12e41cc892708ae24f2432c03f1a723a7401e8e751ab6218e4318e6c90bb07cc01f853f1d3515ce9dd882688af19b434a8827104a1fb43e1930d091e15cc22b8459005207bc95c912e8b7f00fc69c8e9d007a39d400d839b073a130c2bf88651cd9161e01f81f31d3614f429c81f30b7e00fc69c803d1cea021c224864512b639fa0f9c539010e00f40f983c50b0e3a9c73c8eab0a7a112422183f107fa3a8c42e893f0b1618ec756458783e614e42c389031199256e129889c919b0f14466494d90d6012c44e48cd919a114c73748cd807a39dc431c2511139161e0f983c50b0d1bae0468087002e05bc0ca864122e5161e29f85491d4907ce0f986d5114507ce6a085391a7e07cc2c384bd128a21440958485007a34c401d8d291a6a023c0468031003637343758d3d081212e481e839f0926126c69685790cca066c053860721aa4bdc1778d3705d234ac6a186c9066e0dda375c12b090a256c6ea4587890a124c24d853f007a34c401d8d291a6a00c442889450dd634f46a08409119a218c1778d430b0e160c4a68d33007a34c444e85cf049e15fc697494d8c72)))) (q (q (ReplayFast.packedGroup 6 0x494a4a0c92d110524be8ce8fe4923f247c0cd803b007e067c7728543007600fc04384490c823b9a48fc3c9010a021c2a484430892247c49783f1007e19043238133004e38fc7da886112634434870492f810e112422183ff007e1904323863b1fee0a54099809f007e00c47f68fb5239a46d248fc087089200fc01e86411f2521ce69b803f279a09447a84823811e021c16243c9807e02146d483c90f2a35dc43988230a6200fc01d8d51033602ec096810d21a61d0c39687db011a005c05381cd02ee05e46b1816f09aa14fc6e0840b0a1d21ce01f803b1aa202146d483c90f2a35dc0cd80bb025a043486987430e4a21cc6df80a7125a07340bb8181123e3472496c53305f9247e053803f007635440cd80bb025a04343958761208a00f46c78087006201c448f82830852107c6ce8851051a1c4a439c03f1aee021c221892d005621ca496c3f10e0a00fc4308872923f021c0388279007a00fc6c7891d050636146ce824f051a029415d48618302218248ec087050a01c2439c4031a3921a60158861813201823cac54d1ad113063478320879300fc1e4808500763544260812d10c1130643483c9090a2474260879510e5247636a84ce90d3021401f8da9079221a40a68dbf1aee029c01d8d51033614c405d803d1b1e00c448f81cd0e86434c40d920905d2247248fc1830109247673d8db490eb06048e748698a920f22245c0991a890f2604383c90892190401f8dc2879300fc6d48869029a35dc00d8dbf10ea14cc1e486ad0d4a1314191839f27524a721e4c03f1b7e36a4434803b1aa205346bb88750a66122c1e4894490eb228c17e89450f2b19b41e4c6950f2a0f22434c4850d561342430c54d1aed213e9768d60904715246df4733807e00f434585bc8b7f4b3c316459385e2202a2c6c13121d2013229cc27d00c50bbe416869a83e7143c3ed872c82731524224408583e6021c01d801b010a04e41cd848305de14e41e28e551d4e122422192a10986152c43381311cc914e600d839b09063502177c01b02720e6c241839d010a164c0f98087007615fc17784c30972053422185391a5234b46ea8d3c8a7300f401d83c51ca239dc73784891d290bbe2c986ad003604e41cd8483073a07cc0428415010e00f401d80310a7216341e285bf088a394473b81a90912213c4978867125a1a6c023882d05de4c7a2dfc5c310c2012c9d3889a8b1b164c356853909a2006c09c839b090602140f9803b1a52122436b8915010e111449684231a7914e600d81390b261ab41cd847d03e613dc01f803b09661a3c19541398b26005c48e8138885b00ec0cf81a91a8d08ce01e8d93014e35ba09cc139085a08cc2a48ea6846707cc0428593027210b439984890a62105435682331a7a16fc1e684030872152c3c98d0d1a5a20b404c869b12b224bc2c684b51ab634ba119c5930d5a07cc0428139085a1ccc24481a9082a00f445285391046100c2008e771d063a8402c837b0465208e01e80311bda37846f183fd0a9637ac6ee80590262394a29cc41507e21ccc0d486ad114a21a41fe84390a96025c0128055091206a420a803d0062174c2e8857f0b06208c43a804b0262397429c8e5a90eb00f40188e531cce095444d84bd10ad208e01e80311ce2397c7408e690262208c8a9912e90d321a4741473380761524728442d827202140f9803b085a122472889031ca910b609c81f3010a10542c9803d007610b439986ad1206394473b81a910ea37b42008ea106f62294741805904670a3412980a10062394c86e812b00861e1c48f83b9001e08cc87248a58c86256a43ac90307e2009404b88691d0600f473b808f010e00c44ad82c50c7209e475482950e4d21a604b8025007a39dc018801904a60a3429c87271cde09e42bf821e8e6710b41f88415010e00f401d8ea71cf239541fe840308923a8c6f8805906f6009404b873325f63ab431f8e8504a60a346b58d691cc91cce04b808f00321e143cc870507b6200c373c5d504f209c2216c415007634f469485bf07fa100c0d48d3b1a1a35040438449007a34c4018933f0c8a350c69992fb0f0e4dd209cc1f3010a10542c9803b078a34a46a0848902720e6421685310a6640f4696442d8b7e15fc69783991b9a00ec69481a907e200c42168607014e34b42a6903c8c0f1b9c21a442d885a16322dfc05500b234342008d3a8b1b18a401e8d3103de373401d8d29035200c438b87db0a26163486c824f12b634ca2c6c6af0c52023c2c185f50c4a350a09cc085078a164c6a086ad03e600ec694848907e2105400d839f0b1a16fc6a08dcd0d5a00ec69481a9006204e469680a7086a1eac3e992f30e1a143c69d805509aa4df46864139838605346b484b510ce24bc09c873310621a6a2c6c593010a0f140f9808d010e14c4299884b1a5902162c981f3011a021c01f860710d23a6404285310a66212c7314085807e34e474e88a50d5a00ec72781a90816028c01e8e750062006c042887521ba1c5c37d87510f6a16341ce83f1086a16fe31485d28b1b15fc736825103de44bc11b812b0b19021601f8d391d3a2294205803b1c9e00f473a801b1262398c0988085073a16fc2bf88511cda094441d4085807e00ec7278d39026222940d480a3007a39d427b803107e202146f484011d2e13b4979845f0dee356c8978e6c810b) (q (ReplayFast.packedGroup 6 0x211c8699209103604346d382e9091236bc42787130e8a07340bb817906ea14646b0484f807a362c1168856908f00ec6a7819b007a362c01880170e8643740e6829302ee05e44278da68e5f107404388470e5d1b8601580550176066c43080990e0e1c0c86986e10e1a08c4085484790da0fc4042841d0e9a346c015803b1a9e02ec2a58d73108e066c43084850e0e434c086486d810e006c221839b096a152c423c03b083a353c1e4808501ba053c43384890a7a36ba3a6c0870e43100c439441d8792021c1e2841d012e027c3908fd91c663cd4201854b08851c8620e809f0142025c1e483c5114a3e9471191b91e491b9e043801b073a01d442a856d04f21c843a68218883b0f241e2803d083a1b9c7c08fd9225e114c7ad46e7810a009c20e804d0dce1e542298d568f2b023c89846e7883a021401e8f8521c23ea48978f5f011e021c9dc441d87920f140428027011e021c00c86f70df21e04382841d1fb21e542a5844307e20ff42018fd31c66103c1bd83db0dce018a20ec6f70e461be41e483c5010a00ec3ca886d1daa02ec462841d0a8221bc7eb441d810a0f241e2803b1daa02ec38d8705004e006c423839b08e21074076484787e210044238e30918b02141e483c500763b5405d803d1f021be438d86f7004e006c7e8805906f64bf47ad8d5b0afe11c41ce80ed02ee2474202486d920e1e56436808501ba00ec0a788450dee1c8c37c83c9078a009c01e80311e623b547c0881b033602ec08683a507521e5436f486d810a037401d814f0df21c141e483c5004e021c2a4844310d60fc420188cd10da13dc46290611b75233675b88611be921b604280dd0076053c42286f70e460f2405d886d1e6621be0d48489021921b604280bb0dee1c8c37c8027079200f4018880d1036066c1d2848907521b7c7c1879584621c321e4c03f0f2a0f247e6484780c210760bb81ea879310742a683c90f2a00fc0428027083a00ec769812f10de3f24051803d1efa00c44668fcb0352102c4528fa3108e0a34870886d0ded23363ca803f07920214013841d00763b4c097886f1f9213dc17e88ec90df00ec01f8ed3011a021c018854b2372110c224933f1c5e0ff443786451f9e015404b8fc7009a3e8c14884130dee1be43868705035247547e54855810e006c039839b02ee2152443c64120691e563ca841c8f8f09f402f46b78a9635a220ec03f083a1adc3e38f2690e7152422147c7914a3cfa35bc085007e00ec20e8eb9017600f478f80dd07921adc00b90e10dee1c8c9048f390f8e05dc43992ed12a121ce04283c9083a00fc3e3817701ba1adc01e8f1f21c21bfc3b0828d04a60284043807104f20ae23e3c03f00763ae405d80dd0d6e00f478f90e10dee1c8c9048f390df21d2c38d8705004e03b4238803d007e3c7c12980a1010e006c00c8f3f1ab60e6c1cf8f1707e215b40f780610432381c13c8071254e063a20ec085079200fc01e803b013e04cc48f841d0f8e21cc0cd8ec71dc63b3444090e10dfa1d140e9487387920214099803f007a00ec4398f8f1dc63ec48708253051a2124466487387920214099809f004e00fc01e803b110207343a186fb0e3a0134439892d21c23b1c4438f92925b00fc01d8fb51d9a221e6ad80bb10ab11c40764847807e00f49ce8f7c8f8f211c44083c90f8e10740428133013e009c06e808f010e006c42a80bb033607343a182c50e3a4a7c076847107352206298892c90ab00fc01d88a51dcd211e48f803f114a3fca3e3c41d123e0f24042803f0076211c3e388551dc63c2444092c3066200ec01f8ee3007a3e3c099808f011a00c444386f7119a1c8c149892f1035221e01f803d1f1e027c89792df1ecd22060cd8133013e21fe39a873f039521561e48085026621544a084c3097a131c43f8881126e221a41dce9b0d291f1e42383c9010a04cc04f8031107634a468e89410a621f1c0cf840b234d34a601f803d114a3e4a68ec01705264bb401f88a51fcd20ee00b8847007e00f47c78d1d052620ea68ec03b007e3b8c01e8f8f0266027c00c88cd225e3d9c4acc281043923360cd80bb0266027c01380310dee1be437e87230e1a1c6c3a2880d01da073424284710a6213fc45184c8883b247c1e480850266027c043803f007605dc0c08179083a3b8c71d8f09033601c41418017007600fc771803d1f1e3ec46948253228e20ee9768fe4883b02140c08177079204cc04f803f010e00f401d8959083a3b1c6fb8ee700e209e44528ecd1a52438412986ff0ec20ae220ec01702ee023404283c912b205b40c0803f010e00f420e8e1b1f2601cc45284011eea3e3402c8407123a0ce44398f491f120a3c41d441d833602140bb8017079225640c08133013e00fc20e8e3f114a38946948253228e4bb471a441d8792021404380710506066c00b808d02da04cc04f803f1a522334696841d1a3a101c7f648cd810e233220ecd29011a005c0cd816d0266027c01f8d2d1a3a102c20e840d080e107c7f58fef0a7e18d44a14d2d80b23ebc19c8253228e3f8a694c03f002e0a3414992ed1f5934760cd8133013e009c018870d0dee013448e887292b305e40bb8133013e00fc043803d007600c44a88ef91d663c34039819b08023c1c4528059080e3bec870828d212d1f1e42a84c3097a131c43f8881110e1134336848f0f8e) (ReplayFast.packedGroup 6 0x18a431c8607052a349a42bc055114a3492229c40110aa08a40f5814d007a114c02a8d211a26345c68c88811a4a21442618d5b1a2a093c424445388020fc442a822903d605341e4808501ba023400b88571af635c468984091afe02a422981a9034235f46ae84e9032a05ba229c02b007a35bc14680310e4e09f42298d6c90af10041f88855045207ac0a6812b010a02ec1e4808d007a00c400b819b10ae348468b8d190812029c440828d108e1cbc24481cd1a4605dc688886789d205ba42bc19b045204ac04280bb079200f4018802b0302026443488750e0a22041d48d93051a367a42ac3fd1045213e29686cf0891211e0cd80a51519211601e8da3051a365a1d4c725075244523a0c2e925510b2e05d8a8d0e1a121438c82ca8e5f1d0c39f90d30e1a0ea61d4810c8c27026475a43a7811e021c164422984521d343098229010a009c0f5814d025600f41d38f231c06114c41180971e1e0fc43ca8f1b04aa34fa1d3c2291c2a184c11481eb029a0f2404283a7012e028470243a790460ff41f8814d025602ec04383a721c21bdc391886f0e5e1d0470686290a7a1122411c0870036110c261839a8e5f438437c8705004e1cbc03143a7804e02ec0188e051e560e9c2298f108e83009c05d90e104a60a3437b86ff0ec20aec3978e0f1c12114c02c837b25fa3802397c2790176438437b872324121be438280270062005c00c83a700c205dc0bf872f08a63bd49538f3a8e5f3c549768ef08c2708a41e480850256184c2a4874d010e110c1f8844900621cbc04f80270e821c9482287050dfa218489786471c56114c7084741810e110c1f8844900621cbc05d808d10de203424283a507521b849ef8e4b0c8a38a2309c229079202140958549013e009c05d8087007a110c1f8861307fa240c7108f970e3b21846a2840f06f61c1c381871d21a61cd43c0886f224e0f62373c05500b23872309c08722590b2e42780ec84530f241e28085004e07ac0a6812b007a0b2c309809f04521b9c7cd8741009a229422993ca8e830f1401e80270176023437b86f90e461e0438d886f101a21547cc8485074a0ea41f884010a523e5426a83d88dcf027c1e280310e5e208c3738845225e1d02422c6e700621cbc1e2802701761bdc37c87230e36203442a83a5080222947db8f5300b24bf2373c09f078a009c05d803127663dbc02681ef0dee1be43738723080220347fd83a500b21b7a411c0310e5e0f142298fb9050e208a397c19b013e02ec8708253051a1bdc37d8723218220341d683a9245108a61e288450452114c7234229878a00f411484531f3508a60c08055013e009c01880190e5e013411487250e0a45e402f42298336027c01380bb103620341168229074a0ea485c4845813e0f1401380bb007a00c442388451f360e9c7b74847813e0f14046803d1c3e385c128912f0dee1c8c860886f101a48247228485075a38e429693890d923922422c6ad013e0f1401380bb03022114423804d0dee1be4391871b101a03b4242884f88e21322423c8a52795211604f83c5004e02ec01883a70e5e43843a0c8a51ea51cbe0c0819b013e444a1d3c055074d184e1e28027017600f40188f211e8a184c7058055012e114c78c83a783de0e9c89783a52571184e30984531e31184e01e8f21004e00c412881ef0dce10044528f411e5201641bd92b921c10e9e0f7825100aa025c89786f70e46430497e810d074e01fc11c45198d3610762278e9a8597130c29883c5029a04ac165841d078a021c00d839b07e222947a2851902ee0604723828300e114660cd809f004e023c2c681cd27661d0487f870510c2391a20ec027010e00f400d8f291f723ddc04f819b073e356c2b68f5304a244bc0f7858d0df205dc0c0874b1c4e459410c42cb89860f1416582ad007a094c7cd8d5b27950b2e095814d01760284013804d0dee1c8c43783c5007a0b2c29f8f98859721bc1e292090a7e0b2a17ac46f0cc90b2e01f86131fd2202c1748e7a83d707ac04280dd200615349f141eb8792021401d8019083a353c05d872f1b5a10246d882f5035212244238d9b03d600ac0178d1b1aa6360a0f5c1eb07e2213c20e80850076353c05d872f1b5a0f2420482f5035212244238d9b108a1c9438d87050a3236c401e8d8b011e021c01888571ab6360c0f786df06f636ac2008d1b013a018c5468279119e0b2a42bc03b1a9e02ec046808708e203b40bb81e7096a130c43341eb883a021401d8d4f01762114392871b0a3236c4046808700360e6c1ce84710afe360c01780ed02ee07ac26181e0909f2114392871b083a021401d8d4f0176015400093d91a360fc442a48478076353c01e8d8b00360a340548a8d275a4f64228c3f107350bd628c841d07921cbc6d68db1007a362c01f803b1b5e150422888a3128a0bd44658317069a20e44a386c90d8e36cc18e858b0cc2170449f42f5914625146d7803b1a9e00f46c5803f05e20bd46d388390d2a251c41386c90d8e1fb46d9858b127e372c2e048458a3210741e4872f1b5a36c4042803b1a9e02ec01e8d8b007e48246d3886f1b5e150422888a3128a20e44a386c90d8e36cc2c5893f0b8219846e5831d0fe2232c41682f50d29146620e872f1b5a0f2420480850076353c05d803d1b160374047808d010e00c40a78d73108a066c053888110d6))) (q (ReplayFast.packedGroup 6 0x35341d483a70306220a1d4d3dd007600f46a5801b073a15fc6a4824f11390e9e00a803b007a352c0f583c9005e0b2c6aa93dd0d5a22946a6828d1102251420483f100de22c41d38943056622721d3c851014e070c01886290d9e181c4a3842d05fb067441c42cb8076021c22481d38c823562038c1810f8d00be2a4803b002a0b2c6aa81eb07924f743568085065e4f74298803b0036053426184bd1a8e0e7c1cd8d5b0ada0fc46a4802f114a3532017c03b007a352c0f7812b051a093c17e803b007a352c12781ef005e029c04387030e7e1d2443082191a1e09e4038817703a50bf68608239075a226a165c3c9002a00ec0f5808501ba023c01e801b0032009c1e28eed1d921ab42a68ebb277e027c16584c3073e0e6c6ad856d07e23b0c12881ef225e1bdc37c87810e0a1d2c43082191bf209e49418ee9081e0dec97583da85970cbc0f54233830e01ca118c6f50d6508b60f7845684531ab42e9401583d6005403ec6ab065d00561e4808503d608a422982cb0812106c0a6803d002a08cc6b78d911b2e220402c807d114a362203ec03d029a35bc0cd812b0176005c03e810d151a434c14787431b1a07340bb817925da357a03ec03d029a35bc095808d090a12246ca807d051e0a446c68d9901cf1b2429f852c802b02141e481eb0452114c165814d025602ec01882fd098600546bc8d7f074e01641bd8d5b114a0eb46b68d71005e07bc127828d0ea9005617e8085079207ac1148453059614c409580bb0916122400a80e700b214fc6e440e7814e01f60cd80bb00620ea200ac3c9010a02ec09581eb0452114c16582fd098e006c261839b091612341d280a7033614c4018807d051a0a54370872d0e8e206c0e6822d0462005407388988dc30f2405383f10a6210243da84350b0e248c317927b1021161e96886948917029c0cd853109150bf61e4808503d608a422982cb029a04ac05d82fd090a12e41d3819b014e2204245d1030219121e3a181d0874f006c1cd83f1081202ec04780311af235fc02c837b1ab622946b68d71005e07bc054828d002a2a343c6879f0352069c97d83b907b635f46ba8d810b0617549bf42fd879202140f5822908a60b2c204814d025602ec1d38d791afe016424382fd085606a42448a8d051a22946b8448783d6053411483c91afe1ab4264847d011a249c4a283ad091212342438695127e35f429686850b0d0e9e04283c903d608a422982cb011a006c4408927075a12242468487127e228c26483a707e2108c1ce89430b864f5444f852c874f0f2404281eb0452114c165888108fa24fc428812b017600c41d3848b1146251434a8293051a0a5442288391b4a251c2ce8586874f02141e481eb0452114c1658881122e029c0cd8409029a04ac06e81831282073494f8747074e1ed431484348917029c0cd83a98e5e0742165c14d0256006c165839f073a130c25c83f109161b8438e8dc71af60ea40528856875302ec42b819b06f6103c02c808d00620a3442383a909121e6438c8dce8e3b04ac0a682cb00360e7c26184b909161b841ce83f101760234018874d1a3e344c02c840f06f638540cd8d19014a0a3442383a909121e64691871990d60f62370c03d1b261d3468b448b80360e741f8839f08e202ec01e802b0dc2122c6b746e18056016c00d839d07e2023404380310dc235ec6bc8449081e18a438c871d1ae24bbc43681a90342069c6be8d5d1aea14b446286af0d92201c9f58d808e3b1e546bf4719851a0a546b8863f1b010b2e0a6812b017600f4018801b10aa0154015871d1b8e364c6bd840f06f6066c0c080990dc20fc41cd84710986131407682cb0e321c8c36d823110351c7642a814d0256208c1f883991c2a00ac05d803d119635bc6c880990e39232e015805b00621b846b88d7925de0a34207886d035206840d38d7d1aba35d429e88a309921214462878525f6360499f8d7e918b005c382887580c205dc976486d80621b84015805b00aa02ec00b90cd07520bc43828d7500c205dc9768d108dc300ac02a80bb03360264370886090ab053409580bb011a00f401888550e9a208c68f8d131a2e0fc402c840f06f6066c70a8d19014a0a3442383a9090a12243cc8d2307b214f4435c4d50a5121560a68d7b10aa215e6cf88a51ba121560cd8dc7081e016401e8d93025602ec01880a5051a211c866848509120ba41788dcf1b6e39ec04686c10a59114e11481eb029a04ac04280bb07920374043803d00362154229839b073a0f9c1f48471098612e44358d931af6066c4368d9f10ae0a340528d2100e6063c2748dcf082a12249d6486d88a6006c1ce83e90736130c25c886b0ab62154114808f10da348445290ff0b0121ae1e4886b122e245424482fc90d700fc01e886a90db006c229839d07d20e6c25c84c308e20f9c42a822903d6053409583c9010a00fc01e885710da21ae2108423124e250c1d6893f0b8621a630685ba90af00ac26a80bb1af6066c0c080ed0e321c8c39a886f02aa373c2748d6488a7215411481eb029a04ac04280bb079200f401883f10802114c42b886b10da364c6bd819b0302026443486e18e0e1c1486983a9021a020c1d286e090db0214015822903d60534095809d114a35fc0cd888110e921ae11481eb029a0f2401e80311a42344c68b8409014e22040cd8d2512b6) (q (ReplayFast.packedGroup 6 0x371e0ea80929b87076407e4dc18c961a52657ccaf08e536ee1b18dba90871f4442186b29b7f155c3358dfc9b771a243654db98d0a15642e04db78d0a1702102c20503ee16026c4cb5b1b122d8a6cecd9d168136d66c68d4d9a9a20fa6d2c1b501a205ba6d1c65508e9367e05984489b3b0d1c5064d779aee2cfa6c4cd8916d1283e5078b429b330d340a8833c9b2f17142ac8d7a9b2b0b4419e4d938ffe3646408862c9b1f10a43164d8d8ce217d43594d8996ca1da45ae4d858aaa22126c0c2070aed35f605a82cc9af719fc2db4a0994122cf26bcc347140135de1a38a0a941f0d1c5074cab8bde17f46554d758bde17f46794d71889e4d326b7cb3516622cdc5a08b4319f3113c67c934c9adb008c16f8d6b88d219926b4c4b3022a134a6b3c44f09c641dc2394d6588d204749364d5f81d203944af4cf98cd248ca675cceb19f1051e0a38d5387060fba675c4fb19d527de1a389ee92ab02a489e492b8aaa458247ec14f09a11f7e3e487de91cf1f24271414793ee0f7c0378147125605844aa88e707be01bc0a3892b02ba13ac471829911fa434413b80b1253e03749858667067e2f5c5f388f5a12211ea473c3df00de051c49584eb02c2239c47a88e300de0a2414c88fd04ee492494f80dd2616199c6a9847b1661354e3df882f0d2a2d02495c193032213bc236895511c602c486881d501f9239e6a9814707be058427588e700de24ac4aac8f5051124ae36c88fd853209dc34f930a91cf01bc47a88e7051123d60fb8d5a91cf1b3414c82771a6e4c2a471c019011e09da0a3cd5300de0f7c1e7825d02c6098493b92d5032213bc06e80cf0276112c32d865f0cc60cf40d88023007a00fc07e8147063a450c1ba85c10d9a238c49588e711ea4b3494c48f591fa4d2c47a492b92aa355c4954d5387be357c6a94d5d96620cfc5eb4d539aa601bc0c9819109de033c6ae4d63812207a26aecd5b01fa07546ae4d5f87be354c037816102ba356c6aec01903ee2a4c1444d5380de09740b1826124ee4b540c884ef019e04ec32d86631aa60cf436786d726ae06c40f4803d06ea051c18e4d27875a163a4fbcd2713ed34762f7823093ef34744fa8d1d1a2927ae4fb89ea845b162c054822c995f1efc41790868e931d246574d5b84ee023c0114d598bde0dc26abc66d21251bd637a90ec9a3b13bc130846d1a3935567438e930d623a3a6a6c829210d21ee43d8d4c9aa7021c0114d51835a024a6a6c26102d6008a6a5cb371a930d1c5014d47806a43526a2c827210d22e600a88b89a874a142b84d3fa4fa34f6413869a9a7719a480e4d398d3e199269bc6870991349e6938d2c9a670a641664d318c861602697d0bf051134b64fa8d149a53071c4ce4d2784c205ac68ec3df1a39348e5988d21868e27f268fd27d08524d4268ec02310f721ec45a4d1b83fa0a8413b4d19819603fa4fbc34713ed21ee1a3887a93eb0d1c19f89f494130d1c5044b2b854a188a4f5cb2b068627aa68bc5552476177a68ac9e506862c92689c1ad03cd163604f858c9a23028c8c94d0f88264dc2431c67110c532a6051939292a301549ba42bf81520afa4a3c03725e125160519222928710348644941814640ca49fc0b1240514e601685388ed317bc3b44937834a4dba498c41725f124be14e92e6925b06cc9804927816a4492491c02b243520d60538834906702944194821804a2082165c1b90595247e0dc886690c300ac430413b835e04ea48ec1bf2315200e04b8802810b166c04249178bc641ba48ac2a1204123364668074920f0e0c1f4490387d60fa4010838f24b209d2476c58b0db9233e0b184f0919b022c138802107d1232e1528092918b126477048b1884a14d244fc34511591bc69ca86f1202122760b18456913707d4122489985ae0c62442c2130ae1220e919900890331ea440c48818536092a436c01d0441215e386800d0761215633085bc90a318cc967869a908b028436e48238cc60c7240dc133004e45ea403c2a50bca188236ed2250db91f1e0df86c90a551e5628f92908eab0cfc4c2474d8cee19b43398d048e971d2465685ed19611d262fa85ef19511cbe34685590b6d1c761409058874f00941d3471983de0a4c11b46e185021ade2bf848b83ee087a22bc45f09dd114e3329181085b159401142318cd208c21e4c1fd20cd0ea62bf86a70ba50e9e04b91db00990b2e274852a8433159c1f085e883d702c48ec81e883a706ec1ba40858cb2197c0ff829b048d01c602b80c3034242e2018c66b0aa64d8c34b402f8b164e1a00ac03b002a07ac1e4802f006201c46b48d4680e300ec0438071078a00ec6b48eba80e3112435b86411d7900c6017803b002a0f2404280dd007a070c0e98027078a04cc03883f10062065410c8ec91dda37e4452886112623b3a10cc03b010e00fc01e84490c8218ec6fd8ecb1dde16ec0c0858b110900c6038874d07e204cc04f83c50076023401e80311d923bb420088a51dd23b3c02c840f06f60a3487086f70f021c341ec819d033e135476f8eeb0d8214aa038c133013e0f14013803b010e00f400d84431d923bb41ce856d0afe22947618ecf04a207bc89786f90e0a1d2c0388219233237e20e9c085002a00ec1658d0f0302070c01780dd010e06544a08d55089200ec0e942cb802a00ec0178085059635549ee8881114a) (ReplayFast.packedGroup 6 0xfdc366839907ee1b4c2208f21072e3ad42938ee5171a2dfc5b788a308fa3d4c78c86a51fad0fde790839707323ad442986cf16e211743438f1911763d4c43283f7117922ee45d8f5296e30e6479088530d9e3ad45c18b2f16e22dbc7028b9316fa3cc45b94e059c0a3c247c44e0588fa3d0a5cac3d316692e0e5bb8b6d16a62e0c5c38b8516920f4c33684231d11214e42986d896df10942148b4490a73ad41cb839916de11744298b37172a2cb2429ce4510a61a2c0fd8f52972b2cbc2108b9517262e645be8b8f09f63be25cacb950a6a1f8c414908d16752e565a184fb16692de65ca84fb16f12dbe1cc8eb5166e2dbc0a884d1172303dc83e807503252dbe5bf8b2f165a10847028b6b16de0f4c3ef4b7196e22d545bd8b9116963c5e1e984211e2d381659a910b09f238127c6c3d308421f7a1fbcb3f162a19bc59a8695104e20b459e87970dde2cbc21283d30c660fdc13f8a989f131a544138b3d0f962ccc59a900907a62cba7bac5570bda176a784c66f0cda2c623efc5350fbe138276fcb7116f6262c9a08b20971b2dfc5c68f090cfe414476f4f0996aa2dec5c88b4b07a63c225bfcf7516fe13e45ba4b8d96e22d545bd8b91172e2e3427c8ef89eef17bc7ff8f758a0213ec5b545bf884616fa35fc08d0a561afa772cb7716da2d4c5c18b89170a0f4c7724f6f862e1a427b6cd5916853dae786833d1ed306c40c74f67853202b41644f0f8f962cf4597901916693ad67908f0f0d9a0e5c7878eb508ba1a1c78c8f6591b23d4a75aceb509a13d8e7a0833c9d6b3c3c1cc84b91d023a0c3678eb51d9a3d0c0a8844b0d36209c3e583451caa2b4480c8aca9e873d0c7934f5b88ba38927a9cf4100463d460af8eb69e933b340af8ecd1e52056c0914f439d9a056c2944f4185ba0b7c0114f3d80b24b0279dc66f0cda2ea2466d073011623340f481909e731a6c7414f0d831e064c05581e89d6b3c343378eb49e1b2eac5d28ba9176a2ecc2128f309d6b0d1472a8eb51e1a2b42798c3d31e2d3cae14c8270978b19b43378bc49e530b5c1b1868907920c82793c2d71b761a2448bc9170cc93c9607690a703993c8e331865b06c60c6a787cf0f1e43117c0b184f31e3f0e644834f1b8bde232278cc2dd0abe19923b4c3d30ed13c3e7878e769e2f13e47029008994310942108ca09e2b19cc9e34f0f87323a0472a8f0f1cfd3c462ab85fd0bb53c3e27d834515962b241e9842107ea49c429a4f0d87a62b2a785c5ef0c593c262108ff89dd319a42f78ee89e0f19a427d90629df714046214ef987a6396277ad23110253bce28488c89de34b448434eef8bea18b2776d03f0b793bae04881bf20e53b7e2ac85c51dbd3ba62df86989dcf14041184ee588aa142495184dc9dc714243594edf9b2e16f415486229c37115470d4ed381ba070c0c74ecf82a23b3616b836306793b2e73489029d93008c16e845290c70eb44314ec7891e1f163e287cc9d8704842594a23842a084c5114ec18d1a3af62b286649d77142427d8cd890f721ec6a94eb99d6e19741e485c09d6f415c19e4eb58d32209c1a287cb15a62b448048ace9d6715549b04ead884214d2755c34515913aa674b901c9d4f0d1456b4a21842a2882751c2d726bd396e1078a349c9f1a2c3324a7b841a29ea43dc87b028e227472d887b028e2274727487b920e21ec0a34ea189f61f3441f92551b3336648454e9f85ae1a0c3324b6196b62da45ae8b6109f6396274ed061210d3a4e96b935c9cb339648518e928fe74d7499b87f29d33396c7274e97842a084c50e4e4f9c9e279272dc3471cb53a5612285c095ff2bfc1a28b7896232e541a28b10828f051c6a94e938bfa19c43594e89a4621e941fa4e8785a637f2741c34515b93a061a28ad29cff0d145684e7b968639de1a28ade9ceb084c5124e718a021aca737c3ad0d3220b43fd858e9cd7154c335901c963b19ac58e4e51a4ae16020a3ce6b028e4a047348e511cb539b63df905c9cd7051c9408e691ca22792734ce3f02c613bc331833d0546100413881911b8600649ab4e6785ae3996346831c9cc72b741a28b4092c303944b04e5f868a2b5272ec0ad0c91370e03581911b86064a726ce4d1685396e1a289e287230e3c1c8472f8b8639142dd86490e5e425272cc5570bfa176272bc345159939561a28ad89ca3051c1a38e4f86922a62726c5fd1675392e2aa856f2036421a724c66d18a1351693e8d449c8f17f435a4e458ab2170c2c04147828e4a0271fc46d02d613ba71ec05b051138ee21083f49c730b5c95a4e3587120fa2717c6d7099136fe2278dbe9c531a2c2644e278d622412712c6870cc9388e34585c09c37142426e487b90f6354a6adc0f322b934a61098a449a2b34a4502487b88be0f7c277887b11c63454037816102ba386c6ad4e1d9c3a2cb268acd1508be13bc43d89f49a2b117c277887b1a29387e40087a326b9387619f8bd29c3707dc12d8289012602c470bc483253d3856214853a90f70f7c0b1887a91b3005446c4e1184c2008a707c1930322052407e4e0d8d261b625f2c33f17c9382e14c82769c13007c1f74e07836e0dca702c7cb24b5380e00f80fc9c030cfc5ee4dfb867e2f9a6fcc33f17d137de19f8bda9beb15fc1444dd582a206426e7c6cd187d373616982e69b97039487a4dc99d361a6a657c44f195d))))) (q (q (q (ReplayFast.packedGroup 6 0xcf41688b19166a2cf458a8b3f16663ec62aa8b4d08aa4c4a7bbcb7f0da63ddc59e4b198ce619d458c4f77962a2cfc84185ef1dbf20f43ff890288ff099c72f88a308fe0b5c16e86cd0a4e099c7d78edf043e0c9477d8e971eb93bee27d8efa9dbf3ebc36688a30a4e1b4c76f834d20e60a9404584491eee2cf276fc6cd114611fc59e8faf05be0b5c09286d31dbe2cf42938091011211243118f77967e2cb42148f769dbf2dfc2938b1f1dbe0c947e04edf85560c9498a8ede9f5f1b3473d447f88fe1a7c7d64fa58bfa2b5a23fc8a31ed63adc010801d08fe11ba481c5550bb5228e36681631146240c34084651f5a0b7c79084b71f2b12fc07e490382c63e5448148a382c63e9434092d508ca13dc27988a307be3d047d6d3091d6d3e9636682671f2e117c235839e9207058c48184f09f330f7c7a04f9782c649647caceeb0a5925ae107896a9f270d1456d4f91a69218ca7c7c5570cf217b411785909f1b04f40a0818e9f133adc19e8019003a0a8c98583670126117c6e14b6396c63ada7b2c4e3136e17627a9c2671cbd3d0e3f185349e73058c9924f3187a60fd272fce5f16713c3e7558b2c9d97037423d4ec99cfe2cd2734ce5516792e0e5658345165d2c1e75b801d160d2c3e1c683c2960f0084237930a95e7108c1fa46a581fa063a1fbc2a926e5099e352816307ee099c5798b8309ee228c3538e6895e7099c35286cd02c60fdc5798eeb160e2c3a741c42910a12df633692348d4b2df43524e7785662922702c4671c492ba61598a4c8fbf18bc57488108d4b1f7c3524d89856618ba6b8c4670cc9359e159885099eb17bc7784b9982a220c2574c7ff1e211f7e35387df166e1f7c1fb8b3115d21f7c59a87df089e11cc3db87c9168613ec41888a302a239a2574cae90fbe2cba574c7df07ee2ba25c9d25d20b92ba659b8b3516622ba45964b8f884242048834b878a0236325bec6cd04cd2dbe2128421182d1f7e13386cd04ce0fdc5b78b7d02c62bcc27b88a31cd21f7a5bece8104ce0d1473b8e5515a213ec3698adb0bde2b243258d8e8c6310943184b798ede0e6a5b7ce8104ce0fdc2e485c5068a39dc72a8adb15922b5c2f784290ce2419427b84fb15e62b42587cb0f16cf4a2c19e4b0782c60fdc16b8b0696c700747024b61829a491a3eec7dd101d2d5e2f68cf48c97204440787ff20261acc32585da969b17bc33a86b2963f0dd48394b0f8cc6241c2794b07867a0a8c764426787ee1a941338aae96032b243798ada95e7058c76584f0956311947764aaf82c61f7e940926709e51bb615482448d4b099c35283f70dda1f7c5578b57169a2d9c5be8ab317252abe352826707ee1bb43ef8aaf166a2cbc596844f1562441c1e987bf26362c7a574c44f08422ac488383d30f722de492d4aaf8d4a0fdc59847df96362e1c5ae87cd16ed1a96376826702ee1a943ef8345155e2c045878af315d22ace2278b06956310845594aaf868a2abc5768ab115c619bc2108699104e20bc3cb87b90fce0fec23d85350a7600ac072819f0c252abe1a28acb0f9a2aba55ac7b9220d2abe2278aaf156a2c1e21083d3156711cc1fa87a70f791f7e1a28b0715662bf43e6c66f2122441a376c2671ace0fdc3768ecd02a21b3c79884f70f9a2cdc59a844f1e1e1f8429a8b6f167d1f365a78b4716b62d8c7c68b5c8ddb359c16b82670fbe2cdc3768b5717322d345be8b9307a610846b8924307e91bb659a86ed0f9a2d0c59e8b2f07a635c23efc3f7169e2da45a38b5b16c62d741e984fb084236245b08b8f0fbd359e6b38e829e6336ec1528ec89e43063c0c980ab00e9130608c84c0971f05442e18b8e9df3113c80c4ee5884a3c2a764c2711d1300841cd4d6784ce3a2476681510d4a0d1472a8acb15a20f4c6b34b8f971e41642c04eb58ab24aca744c2670d4a39dc1a28e811caa2b2c568883b87a633e2418c44f26311a961fb8e568cab147c96a42678caa099c5a046559d06099e41882670d4a20ec5c78395222e16046e4844b1c4a0b7c32a4e69971e16041ca81f71ea520ee1ca883b0abe3d9241dce63106220ec723d1170b0120ee13386a5072a057c32ac6cf0ba21a1c34d88270f7211cc22588d91d91193e32a864f107520c61fb876b9cae2cc2375c2b31de111de375847685ef0b4c33782f684cf0e5413388310ed62e3c2c090590cc619747344b8f8cc2157c75b476b8d4a0e54133883107ee15e445e876b064e1a3c734844b1c8e2cc474d8b8e9c8f395c74d8f38971f1a6c5a048bd88ca13cc941819320720642418c33d05ba3d923b5c6d90b86099c35283f7069a22f4333868f05460dd40d8818f01ba1dac598847b0f6e1efc809882f0d362e645c78e4717251dae418876b1cae113c2b98a77041a2c0245ec6d90b861a942bc826707ee22f4734c3350cc922f62348dc31179381607e8f6a917b198c75b80190792112c1a68497063a4d5c0c780dd10622cc423b87b70f7e404c417869b17322e3c5918b930cea391a418ce830d36209c3dc84771cad099e1ca826711791dae32a82e70ed620c434c8e8284cf099c0ad81630a552e3624d866484cf1b641fb8147072a1904202806b02b6099c7b24b839cd2233a5b9c3630d122dc61e48898917b08147b242678032099c04948bba07e16ea432c6410809214e09183168d4b13241fbc3f7096e) (q (ReplayFast.packedGroup 6 0x1a2c2dc47c58cf611541e985090f921f1426e48af802a22ba58fc4c3065d2aa60b184f2954709f41d34a978c56181a4dbc3c50db92336045808906e922ae6c18ebf1e8e3d3c7ab85931e251f2628487c88f9b113c2268c428f93115483546f58bda349a28bc51725a915d607285748caf1fb46c8457186c2024a21dc35f06c210ea26bc6730a12115487886b2887701c40b18eb720e2006404942f98876024a16ec9b7203101c67a98b9900e2395459e807185ba3a0403882d705f2135c1a28aad0aaa19bc8b08a1c89af135c54c8b430cd23d4226bcb3505ae2c542aa82d705a219bc80688270ffe207426b857085f31f2455442dd8cae01c416b8e8105ba0be437a8f090aaa0b445838b3308aa37f237aca9715450be617c865785ba3a042aa807105ae39fc1a28b7085f30b74740855500e20b5c1688b310f9a3c24583844f166639b432b42dd80e22aa433181631f2e496427986f501ee0b5c16e85231d0219741688345159e22ac556897f1aea0424466834d05f10b7603886631f2e01c4554866302c6496427986f501ee0f3c2918e8105ba198432e88b51aea233471a86c91d722cec68b908c960317bc21490648f9312e416b82df05ba198c44e816309e619542908b1f011e022c01181e907be01d40c846f583261004483442d8ac610b2105c50909bd01c65cc80711caa082a038c20b1d0201c42aa86691d510f561a28a1c80e339ec0388cd304161bd474087c9068a2ab41a285550cde0f5434c88270ffe135c3678b0089af135c9174cd384161bd47408555068a2dc473d8ecd02a22df45674b71959e11541ea8aac9543113c26fc827104a1f2c8098d9909bd11fe053913c84172cf41058aa109721bd47408cd308fe370c27d8eeb0d1e3534845834d065e2dc2775c8b508ba2c5480688270ffe3c4459d8e5b8d16114a6e1c20b15423a046e187c91cf515c658a866f0ae1370e58a8b118cde3a4a550ce811c9601c2105c20b1d012a5e5508a9709f211548068b7d104a20bc0a887c30fce41b429b907f12f915c63678b3f0de62cb2177c2ef0ae11ede14780a921351bd658886f50d1e1edc22e8fad02c639fc22e868f1f5a058c59a47c989721f223dbc6f51d92334c0b1846525aa0cf475b84f30a42006401083e91b864afa37ace5b0f6e39fc7408163067a0d341a286690dea2b3a72dcf770f6f396c7938b3502c60cf41a68b330f6e2cc2588cf290d5e3d245888d951cfd2c467a48b111e923ca43578eeb1cfd3d2679486af1e922cd46cac1631b2a4b527a4ce5b1e521abc59a8eeb82c62d9c775814709e13ca60388f491f123ca473f4f899e923dde0388b11962239fa7a4c0711e4e2cd4794c89d02c619546ca4f2780e2396e59a8b1182c62c426cac52116cd2c4619e845f113a3e5c3638fac8f933ca47a4845d093a3c9a038ce8100e22c446ca87c91ce936561a28e5b1ce934f651a834514491fbe16986750fdd2aa60b180710cc60b5c16f8f9724b213cc2908b1f011e022c5b18f991e4201d40a4819084cf119c2b18e4e80e301c41338ad504ce01c41a28b388c974404218407180e219543b58e811b2a3e24343864b0d0e2b645688f77089e34f2325caa31552113c3258d3d152d3e261b187cd1eef2b645688aad0aaa113c1ea47cd95461f3454b4d958ed63a040388f771b293b7e2f58ede9b2b0d1432a8b07089e1a1c59e8f891a7b3b340a88d951a793e2659e8655160e113c3438b150c9719bc2aa8695104e20743258d949eef0d147408363162a19bc59e8f51a5b2083c5134edf89ee48b2769c7810e050bbe3f882ee9d0f387c4814e759cea1a6a6cac7cb0ffe137c48187f389ee17ac36543d7815218ac148909887ab19bc743407180e22e6210bc1510d36209c3e58b3322162cd2038c7f30ed63a04367807106c61a247a48f29028a2dc2105ca99167a2ccc513866d041e4b62038c071068a2b3c56c866d1b2a0b9496c4071953222cc59e8b3f1e122ccc59a844d09f2220c96c869507aa0f5c10b820b04f6209c41688250f961ffc37787c309be240c31984910be610bc03847f38ed63a040b18ecd0fe60d145678ad9155a19b422685551d0d1fce59e8b33089a1fca740c47f1cc539d680d92d29b2b1a6441387b9253211d42278c429aeb058c22f8f891f3213ca407d33b101d096602582589a871c4c3ba850e99a700747a84b999d022cda5b1c1e90d4911fe23f8e8116c52d5e6ba8b5719f92d8e23f8b369443084c5104b4d8bde1acc86f92d291471f241a28e5a8f9339d455547b7a52e3b4c949464b82a2365223fc2671cbe1b4c23f8b188c5f3954554447f88fe12fc7d7847f114618bc4bf8ad115b22a642aa84b7159a03945a69079155a1edc16b87c917322d8a317c84311463ebc58384fb0bde192c3174b4d889e11c427d8675169a20f43e5881d10620b440a88b6290870d1459e462f8aaa18bc13d8d43120511fe23f81510da6228c7d7884316333e4c59f48439df62c645678ad110862b6258ccefb160e0d145998b3d108719cc88585ef10852c1e1a28b348d7313ec2808cd288ff3d4c23f88a3160e1b34451847f1f5e2c6436986b9069a0cf41688efb068a2ab45678adb15a22b6433a8fb08d731b34451847f1f5e2c643698f931caa3bec2f78edf0d712c6658c8b0785ae1a0c2628b0696332dfc3698f77069a) (ReplayFast.packedGroup 6 0x24c0ea8159031d32de1cd855d1a612fce63285fd18c5107620e84c3083a03dc45a847d097201bc7a184ed196e3fc45f98d909fe331ac62884f918bd3bf6095818f16c2050c9ab8eb11f423f942058efc9fdf0a8c0dd8372996f3eac65b4f438a4e3ee42964cb78972306c6178c6b084232dc7a1441da6220a0c45a806f1f6601a41cd905b00420e041c2827701220a2c15186d7088637e420e8fc589da3ed627b8faa9c9b08c441c8fb506a239327dacbb30bfa2ec27d5cd99136f08c44db833f1c9b2f8c2fe8be0936f393459e441d82ea14ac7d58d75064e10747d086b108323d5c4db8fba9f573ed42648b61090a3eaa7d0cfdb0d623efa4dbcfa11ef626dc6d34fab9f063f2c4a2c58b128926de2c5824f014226da45acfb324c6097c45a481b9fda3e1c6d98fab1f8a3cdc127881a9fdb1ac47dd8fbf1f423dec6d38f2d014e0a442c5824f136d3fae76b8f831f4e36bc7e085931e653fa60c380d1029d3bf6358822d00ae3bf27f2cf871ec236cc76d8fab1f8a093c0508952845b1ac47ab8fbb1f7e3e841168f7a9fc709541278d8a9f9310841e64cb790521e4434d8cb719c2332c8028d04916b4a0c034937d116a117c049815d09063ddc2774fb982ba07540c74fb39f663ede15282770c6a08127d9c55b0c6a16027a8cdb11f523c9e1298f84822f1a3c23482db0cc9019603286d3022d3c2622a85092111383e79a8db11db23f0c7d485931f09045e032860d0bca097c132855b04f2045c31a863d0c7616041cb8285077e05dc2ea8483032a064c0d68175002e024c0ec832f1e4d349e6938a26822f019436b860d0bd609942ad8f090b02499c142811697eb2fd4634411787360e0482d84c91c1e05d40dc8faf083a045a784c63500c93aa6347908e9bfb01bc2024dfb8cc60c626bac4d324de13225facbff1d5110767da8bff0383070484388270f72441c5d5932d17b5045e6448c7d1882317c20e908c80cb156c03285810d4e045a5f9cefb1c0126fe27c89be89af3dcc9d28d9a822f179408b8bf5022e097c13184d70bca01942ad858117e609942e8859d1aea117c99e4d7587360b848c0411784be1794032855b0b022fcc08b85d120b6167423186650db215349c744d78bca35d426b8bf582c211b427944d79aea097c2f280650ab616045f982630bd609942e884d70b422fd407e8397065e39540114bf581ba1b6490380f707360e1427684f717ea36666fd8b4097eb08c45fa4d7584be1794032855b0b022fcc131811705b6005c2e8905b20163ad25fdc1db0db12fce0378289226210122b9cbd706a22e9a08bc55b00ca135c2c0825f04c617442ce859f0bd6099446c8023072a0e141cb811705120b340448dfd0a563ecc06e80fd24de2fec6ba82311b3215cc19f8bf297f72fd4644411784ca097c131855b00ca16042e8859f0b42167446c84d700460e541cb83850bd601a40c4818b0126045c7d949459eba36bc7c18fcb1fae00a49d2894483832e9c9968bd6822f1b6446c8f5101fa045c6fc8bfb03820d3480b8d7497f714fc36c4bf58d36209c3dc8bfb08f60cfc5b444d780ca097c1318f0900d2179446c809300460e1426b815d09e5135e12f88d909ae2fd436c4faf823e49b25ffcc5d09f631a25fad249031d135e132806504be156c2c085d11f6e16742d0859f0bd61b640a88175036a02340db83210cc63d4426b8df897e72fcc2848bf489af3ebc19f84d697f72ffc82e8bfa9bf337e45a14f0984be0a2416680871e113ede032855b0b02098c2e8859d04ca3eca7dac2311d5231a26bacd7519093ece1708fb1a3023ca27d6c6831da53e5e06680cf0cc93d2606b8d389e13065492486d88d43153436c40659e120a142ad8fad00ca0b6c3418f970cc9019678480651f5a0a142ad86a11e91135e5ed84d717b13ebe59984d716693d2619280f11e9203640c94f49864a03c47a486649f5b3c241428065065e03c47c4c14d032936666cc8b409e4f3f4c793837b1f993b4e16d831880cb3c2400b828504ca4b7c2f2825f02ee175413c86251f12196c2ce85af1fa638cc7d48fcd0136103c1bd80651e4e0fc47694f899e120a147c48f9781b2033c0c94f93836614b27c4c55b050a3c2433280cd1e93035c0c94dc783b2371a784c26504c63c242bf8f49004600f404693a924a219fc346832711813d262ea855b04ca097c2f292df050a3c242bf801b072a0e147698f490b624dcc8c082ff07020de40bb82791e4d3dde0d9818e9ea706440a481929ea314746fe4f4987020de40bb82790b7a19fc34683271e4f3f4c7e68fa91c663f64207809b07e60192769cf270882150c276406587b63b4c0324f2991b2008a793c441088a02246fe418d86420c641978117028204f40ba818c9e13097c3124eeb9f9a36c47ec8e33078a208245ad3b71169230601d8fc31f0a3b6417888c09d732e3c6174ea9985a317461f8b8f18313a061d68ff09cff2cdc5968b35165e2cc427d8b8e9cdb0cfc5ee8bdb17ae33e45f44e55807602341b983169aeb313c6168c191912108c3398d749bfb4924049806916bd370e23684ee8a3b147408f84b29b332d0c1188d91966a14245994d7598ba14248324853865e214a6a6c697210e19b466ec66b19b9349e19f8a38991710a46508c8a9a2f1b342e84cd38bde4192164c299059122e61a288b896e3))) (q (ReplayFast.packedGroup 6 0x21c0448f4112160f9c327490b82c6117c2778b6726be14b200ac015045a0994034827307321b5c221828304ba3ef2449c0f512150056116806904e60e5c36b857f0c864c44130825d002a2514241847d1216224c011490b82be036c0c781431ed5005619784b901ee2d840a881631a620054487891112162df4486494585ae3d041938893802a135c4494273845a1b5c94182731c8a0a1403886b58c1a498a139c22d0dae09cc03892830c9f498c31a8a2484e701bc1cd82730aba0a142c04273845a09942bf864104e508063348201210d09ce31a864300de0e6c1c2838125061b5c9888aa914da460426484850d1e126c193894509ae1ad454a8a6f0c9e09ca536caa926220b4432e82d706760c9c26b8273099229e40c780dd227212cc27b8a6d210e08c441387b908f629a42fe8a6a94f3134c26481c3028612cc27b8a7914db296c5368a8314ee2e3c5324a79a10e08c441787e70a6e29f42fe8a7e8d6b293c27d8a4c84e72a545458a6f14f236fc548422d8dae08b20e0c669210e209480986b5069a0c840e0422d845a170c72282730732120c23e8ac3230a01d40438089015a19243068f1f1e42087400e81f902ea396c729924a958708b4560c2851c891cce3468feb0cc90fe62e1825a84e708b4264868b0ab2170c3998e4504e6087400e81f903ea482c24a85bc84e708b472284c90d1615642e1873300de01a410d839b24ce0e042db85bd0bd6185412280931fe213dc290827317ea3222139c2311882317c60d8eb918d508b636b822c838308c427b81c0845b09cc1168279230a0fe41cc8075015a19245128e80911f009c02743f984e608b413c9283144a0fe40568075058a0e54047829b053a2b0c10e81f909922c3444788aa87f309cc1168279230a19249418a251d0201d41ca88b911560fe413c821d03ea07e494184c915822d8e1b7888f864e223c7e14ac189a613245868ea90556381c5b043f9877e2b02139c6430dae15fc2bc822d04f2016c13983cf25060e0c200807501162d8c193824b09ae22ac13c8e63210e209c3cb834107f12d8e13c8075010e3fac9af827916c635347314b63905a1e4c1a28b37165a2ccc597900516750fe61fc8a3a96133ecc51b4273845a2c2413984c8911f223c57dc34117cd223e72684f70d62070690881c084e733342bf8579045a09e48c28afb00420e6c0358e6304f22bec1018021003a0c9c98884d7111e29642428273242211945c6427386de07042f5926304e602440ba83bf0a562d8c4a28efd0d6210640c58fed1ead2bee13a8afb24c5135e26b8d83274a3d1a666cccd045a2c2613c839900ea022c13c8b0904e533361168279122a355223bc83908ee3fd466684fb1ff5333666785fd19993fd634d88270f7208c47fa8ffb1ffb441c6294ffb96ba0cfc5fb4ff589f611cc6194fef863a3fa606a86649aab355411682791612427a7c6c08b01120dca6aacd5504593b4e34784c1065e3fba6aacb0d1aaa374e1ca8d6991b23faa6aac2d904f201d4045826e915709e473d422d845a22ac056829905892b1e7fa8dd31ff9124e2498ac6961b132426084d295871604728865f0cc21964561832709a603c47f4818f0286036a561ced306420cbc0688f8c95771a3c6b548ab845a461445586490dae2b0c9418401142e4df42c0845f00ea022c04483730156087400e81f903ea07ec3338abb064e1a4425c81211c1d2aee56e935f15761a6257dc61104dd2b0e11688af115646143248a251d0201d41cc8395222e2b0a563c49b03f52b0e32483bf0dae2b062c08e510cbe19645608d6909912b066aa81b902c214aa512c55b1c8d22ae11685790afe28949449283070610049be845f00ea022c04483730156021c560824b115613bc36b8ac291570c9c22f816100464c2c34884a311552b0e2968b0d04dd2b0603a8089010e46147f5935f0dae14b45608e7b15a614045674ac195f62b748438abb905a1e4c55d8abd867e2a6255dcabb158e2b0c560900515793ac675882309fd70b647f54e55807a023c72a4fe589463f8e24b8664915722ac26b8a1c9f4b0cfc5614eb19f4a2b62740c08b0c4d2896584822d04e6022c03a83990dae40942bf827301160a8c152809104ea238c1e484c900ea100c00e8e81242205d424284d302562d844a28a2502923bf473d4a25831e44e475888ab1fca135c20c8fed14493a062958465161b126c9854b098c6a498a57dcb0915d62bec57a8b0d08423a0226bcfe309ad08b6142822c9ca7149c22f8e529fe30e6c1c08d749fd70b6c0114fbd8c4e19227d9c35114713dde15482469ca7149c279815d0a5935568b488b58122189a40dc0371ca508b645a822d1e3e4a0a116c6d7050608b220ecf771e1908b60378fb300d208b412dc4430c9108b645a88e326223fc41cb841d00de3ecc03481770af208b4048825b054607a41df84432016008c24184d1271e3c34197866501a2126c7f588ab1bf23e846aa840b103508b63208df9045a13427d3cf831b5e3e9c76b880b1e6508b613b820311c64c44034935f08ba0dbc196822d26153b6e5f38351176d08b62428483093e126c2518d55128a024c7d0819708163b6c358822d00b23ef276dcfe51b6604bc76d4fef863a3fbc18c4fdf884214ea4a2cf831f9625147ef4ff1883a3d0e36b84d299ab140466a4d318046) (q (ReplayFast.packedGroup 6 0xa0400c414780362af41ca80191c8a086c2ac85c3002a1b5c132872f04ba242c0a38405087a18ec45d803d048a15c456b4147872a170c0a383fd07de0b2c2728649067a3ad448e472f8032099455e801b072a191c39788bd22fe37f255ec01b0b864a0435a80191c8a086c55e86d704b52af6722839b0702170c2ac926704361b5c71c825d048a38a42de472f8c8e18f43974a798116358a4dbc1ad02e9006e00d8f4291a706540c880cb01f91afe75d8cd519cd0e9e7bd82511b4d006e00d86bf136e006400a8a7926221b5c095827902ee15fc4698f851c663ea41d38db094f3005400c801b0c861b5c095827902ee234c3238dfd25123baa4dbc019002a26da35fc6d70992006400a86d7128e1afc10d839504ba4c4455e8a7916ba2d8e46c8ad6957b0c9c6b782d716c522f636b86471bfa051c1f782cb11791afe2c082612622198432c855d157a394435f803b1b2a234c18e49478c8637d200dc01b1c5d096e96f827701160a9412d401b8dae005400c894716e2006c4db821b16f1234e4698f8896f34b7c13b8fb70116096a00dc9b704be4a0496f839b115e498c8b3801b0c7605746e380b701252dc600c8015128e15fc4dbcb710b0208142ad89b696e3190c14449478dae251c26443a784a60e9a5aed0eb06ea06c40c8494796ba2dc400c80150afe0e6c940838116f24c4453c839b070212140958fcd1fa63e147198fa91ea6103c02c809b25520cec7e191f90946126c76c8fdd03520bc49f3894696f304ac13c81770c8e3baa5b8c32705ae1a3c8fc4b63867213025aec019002a32dc1444af78b0215741cd4ad78046057c7b14abd8cc2197c0af80f1022a036a53cc2d71d5129b63478d708e9b1d3466e4a3996ba441c5bb49b785120b0413b48af80ca498a432c1b116cd193e7ce8d73241a34d200cc6d7003109ce8838ad0803339ec00c91171c89006600c83991cc6006432788af04e6492c27b8071136d09ce843882d0f26209c038886504e639a45c18345172922be3278071210e0f3c13988268c9f00641cc864e90a71ac47ab42738f2e214c1398797067e2cbc71d8b2c90a72f545ee8e3b17a5193e2ad8e470032193c46c88af072e00542bf864326224dec24188d9032606540d6816114f249449b48feb1da6214c1348dc6915f0e5c327826d1e82402c449936890cb2b2c5648ad7143a2b4c2109005079a2b3c02584b912fd11de3458d6a845b06c47c681e88033006473141c18a560b2c0c6c1bf0679006673d822d14da01c40c68e450ab22de41ca8d4d1ca6087400c81f508ee22ec2f584c90d16396c2de84a9038111de7228b79043a07d400c8e531a9a0e542ac8d5315622dc20c6ca6d00e23ed40c68e4d031a370c5368071115e08b41c18e5d1ca1063600a84c909a6063429581b91ea506365368071002a08b46a98865204a2d8c6ba8d650d1e112c32f86630b0208740fa818d069a3554999847690cb421c41387b91d622194568494581223c7c7de422d845a39ea432d10709f62bda116ce7f002a21942bf8015045a29b40388e7f128a0e0c03885791c262af451c820d1e6f0d045924a39868228e2709c8af0992384c77ecfeb0f81384e55e83271e9e09fc70949458b8625141e788649cff39ec2e18e7f14da01c477e80711f5613dc7264e7f94da241a6b7c1912222064a536ca25002a39fc53692630c6e1012536ce7f1cf60f8c1e78a6d1add39fe1cd83830c9d2af655e8ab89cdb0cfc5ec4a79864e135c51c8341143929b61a28a78845b08b400a8a6d1c8a170c2ac8395043a07d445d863f080a391410e81f50b86156431e8b0c9563196c5584b719cb61322586c5bb16e245fa536cfa500e229b47d08fa500e22c3479b8e4da4221322586cfa51cda01c473f90af161a02c40f486431c9a3cde27b89b69c9b05347ee8fe10d623f0a586c3831f4a39b411680711cfe3cdc94488d9002a191c0ca81910196008c72881f903ea2c347264fa19f4a08b400a8d5317e7191c202422d9f4a2de44838071215e00546fc9087105e1f9c9338fa1038608b427684f7046214dc5f9422d845a37e27d0c0711bf206440ca80cb1f8a05d279bcfed1f4a01c400a85c30c72191420283830af237e494488d900e239fc7268feb0f8213226e1c1611b851f0623287c09c9b393419388811f423cdc2998bdd17e64cb45d64f37927a3cbc79b8f1d0b16304a7f6c8d91f4a42bc00a8d53229a101245dcb7111753e962ad86431c8d3dae96f8e4496f32de47224f1f8112110a77ec22d1cf53ae60da81229cff3e348f24e6d9d02477272ec1f704e9394e0fc821c9b7f06d406881209aab06dc0ba4d4d803a0872667c3451f49333605d810c97ff0a8c13b4bf5871e0f9a5f4c31d063206ec0914b8f89ae296a5c6c0890a5d2b0e18c814506412b0608c8ea924d622e615382468c4f0aac31348af917222ba0acc159031e06bc06d4945928a39b46b74a7f89124fa253ccacd15a633e45684a6f87ca498a536cadf06822fa24a2cbff1902396463d493d927a35ca047c0230886023c7de46bf8d7e008a488c46d02c2243e1f484f28a431484486c15d09dd09ce19f8b36845b39fc19f8bd717a62f745ed8be315662f5200ac22d0dae09cc1cc80150b862b04038918500ea183472e490b8cba4ea47a0401584e60e5c1cc822d0dae005403880750ab6) (ReplayFast.packedGroup 6 0x8a8eec59d2641476e0348194a3b3117486a4f37a37a3cda8eacbaf06a22f7a8e9c49f092a19928e7c4a5095607fa76dcedb1911439e04f90e6a39b12c433251c39fd649aa8dec345067e2ae23aac755131d46e6098810e99cf339c2d98021078546d620c870ca353025c98b4a3f94620cfc51f51a38342411439d8745021a47cc0aa519da20210ca8c9c32f24d5462e54689191c5700441d84e219ebe3e141288db09a4b38ac7108d24a3134e0c6bf4e8592e2293c0e389d29cf33a146a082531cf1461606b816ca2f7289c74b8a50a2f3131c25f8526a2e70e7c111c02104454596010839ea2c31174727515d884a14ea2dbc65d0cc216da8a9cf2d02623b4242ac65d10a9451e0bd81cca287120c1cf50b98d0a158485c46eb8bde1baa89ec021003e0b8275ec6851d79238e14488e321a144ee3368e92a04313cc81084eca25b10141e79286a24f0984892c02302d63d8a891c1b321c544868868802a23702ec0d4810ca22705dc8784b8189d240ea11dc1ef04a208ea50ac34714292c0e5178b81041e2a9253dd1bf073d288e5118a7b160544468a98e4687ff0ffc0578444a21f004c11c51038dee013287fc06d051143d62018072a1e3027472383f3244d43ae3828060a1c3069c66650df81620a2286dc1f726d143561df84b2a19b0994136821ea19312648bf50bf86320c740dd8fef26be048a83ac3a320e942f693e924e9f2319942e081ff1f2142e630b85b69f230a9c18682448e5f1cbc0114f799f2215da7aac3e3119d06360dc818c9e9b1a1430b85b89b4311945fa4d879e9a36846c34f4d9e9a094c1288f549e9b3d3412a8f78839f14cc0e74d5b88be0b5c0b58d5a919313ec46450af8cda13e48314f258176066c7925075a0ba113483a50a788aa4ca2851c639100d428606580cf09dd427e2fa867120c9425e3069218a12b0a4c11e4dfb8cb637ea5d8cc7d17c20d445d848ed882e23b2849c09700a142461528276a11f3d7c7d4824f1f09422631191c30c493bd677a86329c43094c710505980524162841c029009d42061298752a0ff092c123830903fd0eae01c83ab0e1941f6061810ca0ef030c0aa5073a61609ba838c4e926f541be0db8339240941b626a816ea0d70e1c1ce5067a61641a2830c28f2245417e2cd8664845315fc114505984aa013282bc37b081e0eca81ec025009d40ce06a8128a04306e40b6501d837a049a80dc1c30c9d404600f839c9437103413e83d6805b05ec016806093e33df41788fba93b327c44ec822f143540262ac85c50b01400e0fe8fff854209127fdcf0d1feb06bc0c74eb981a23ae27f8c38907853fb6006801321b13f5620c840d0a691ace20c860a8bf30f8c27945058bf214143594fc5819204927dec1bb024d3ede3dc93948ebf02843af80509f6b13e429b4fab848208724f4c65f13d213ca7d2c5ef0cae4b4a3dbc40b03561eda7d0c3e509d93e762f78557210e209c7c4c7ff0bb53dde054840b21353dae3fe89029b27364c2ec4f438a3e4842775c03b1ec603440114ed38b163f32422c28d108911e617284789d7709ac12e80709d6300cc89d4e7f8b4e409272ec027017a05e404f8e5582aa15c40274e4d8542024a723c40f06f60ec271dc0bd0332055248fc0d1123d38be0d491a89c5317945954e138d9a0caa6fac0a100a11dee32e865b02c648dc92c44918e261dec6fa44598176116424849299dae24a46d74df5867e0d5a6bac3cf0bd135c62f283e89adf13ec5504d6b8cc2196418e4d639b16162c6d44d5589122d72698c63d0511339e2d98f769953102465442bf85220afa5b8c12d16e114e604d853892470264491413b819204ea66ec037279d040e01a810299ab0a5c8874cb7806a43325cac19d242d2e0e2038fd4923300d448c4b798b164bec86d823c96e3066c66647538ea61bf4026800504712d760988ca9078a411440680110006485256bc05727d12af682d80fa928f1fb42bb490b853e4b8a460c08b0c4522ee0488622915f24542e04893823a0c72397cfeb15751ad632d865d01b516c660985fd182915c639b86f887f316c4332425b837e0dca032c4ed09e606e4049401b8d1a16f200ccf411125005600d83990dae096c00c80651c8a086c00d85c3002a0fe42418193032a06b40f4913705861cbc32443f991b2006c00a80f7032a01941fc86151b8d0fe600d8065002a03dc0ca825b03b23dac1fc425b80320194722821b00360e5c2e186d7121615c2047c0f71f11019636b808f0036005403286b51caa0cbc07b825a8d6b006400d8015072e251c45e808f004603d40c9819502c2034412d86b5058244dc1f38649115e456a35ace07048e0c5a12dcf89065d019600c801b002a251c45e808f064e0dbc12488c1003200541cb8947117a008c07a819302c21ad4144825b115e019481186488d6b00641cb8015128e22f401180f5032606540d682c3058234c40f5457191b2224a047c0190ae222f435a82d704ca1b5c00d83971176224c00b8087011d224e8058893004522ee00d8397003215c445e86b50586236445d48bd8abe086c2c048bb95ae0d8495f46b58032236400d8015072e09741308b5d15ad15c600c8015128d051e68d872f0b71006e00c801b1c8a170c2ac821b157a0e540a385710e5e19241fe88bb0d6a346a397c60d0c2a09da2b8c01b1c8a)))) (q (q (ReplayFast.packedGroup 6 0x37640dd8de70526065c0da8ddb00ae046c6f681af1bba029c0de8def006e34341e2902d0c521024114858b106637ca114c6dd04a2377c6f282291be120ce08d8ded0e2237640d78ddd014e06d46ed8057032e011c6f080370376379c14981bd1bde34341e2902d0c5202442c186251a2e37c2388c11b1bda10240238de1032e1c446ee80a7106612246f781bf0372379c6ed92bd05260bc402b8cb7124f04c46864833823637b43888ddd0812029c395cb5d1a191c4608d8ded0812011c6f081ad036606c46868ddb1bde379c0518489105504e620a87111bd1046e686811b1bce06c40dd81b71bba376495e81391bd21cac822880d0ea71214770472b9be2046c6f381bf1bde4bc40db81b11bba027c09c8de90e22376c02b80471bc200dc0cb86fd225e377c39587128e2310642088df30e2237aa395c0471bc2024414693008273046c6f381b71bb6015c0d88ddd013e06fc6f781bb1bb24af49788df1008e37840cb8091082a1224437881b208a378c37e912f124e377a08dcdf1012204e408d4711871247aa09cc1390e2237640d78ddd013e06d46ed8057037a37bc6f880471bc2065c04482530e5607442988449008e37841498037032e18a431b88331be646d43ae472b82721c446ec81af1bba027c0da8ddb00ae06f46f780471bc20a4c01b81970e7e1d143868753082a160c8558de8827337c40228df30c6e022409c47119be202243888045026237cc8b78ddc8e23011c6f082f11be2022439587111bba164c6f1930d8c8a04e2395c0471bc237c4048872b214a4c34129811aa61b011c6f082f11be2065c04889530e3202846ef93019bc6249e14089268c7f18fc22452f1836206ec6ee81311bb14a969858276a3af15842f285b8a26709dc1f7833123ad42ae20892891bd540be0508d0c9a8f028482c4711835e06b46ec90c51bb5011e8019223008d012690b8de6808f351c6f98dd91a1a01140248ddd0362379c0d98def035a376c04881fd048e0914899858305d237cc8628419052e1cac38887d90142011a024c0491be6351e0fe91328093343452e804900524c046ef40498262012498a809f032e351c02680092155351e02280330092065c04f931522a2431c6ed8297036e379a024c0491a1a01148178df2823744c46f1408d882e37ca024d3111be216940248dd92006023412083110236477a024cdf10b4237cc2d38de9082e343495280491bde06fc0d98d46a54b37c46868089012209140fa8ddf04aa378c6f282cd0b8e0c9a6a3cd471bb901266f484891be6160c0cb82e9021e1cb43c69319077201240068011196e0a5c90d8de6a2670244887d2a5048d40be9868df0808b40bc0228ddca05f37c40958091026237646f2902f1bc20c1c12592f1048a169424b81fea05f04ac52e8df1026237646f286ad23ce37a404f8197006606ec6f38297036a376c02b87130eea1c543ec90dd0ea21e1c0de8def0d6240bc35985d5221e1214899510f92620ee4025910ea26737bc6ed819709a2133c29884570a22136c6a98deaa05f160c2c591331bd1011652e8df1006602440d781ad036606c46ec8ddb1bde379c0228de1205e4c5c05080a32626378a98bc2970d62015c0cb871710561dfc24284890c1248166f48cd58b060f0252ec4170832104c6f492051bdd011e66a8de2808b04c46ee81b11bce06cc6f786b1006a022404893170142011c6f182cd0d9e011452e531989120eda98bc1b11bce0a5c0d98def0d6210640d68ddb00ae065c38b877f205e4894304502f81120244314902f1bc618ac8b68dec9a8f351c98ac2e920054c4e8988dec9a8f37c4686809f1bce4c346f98d471cfe37a2986c5a12621351e0cb8297082e351c2448def0372376c95e8057196d351e48c8d472613003491283b8a60337c40fa92b6a5fb41646ef47118186015c0cb80910e214bee0518eb0a5f306ec09452f7851e378c05a9148a5e3091400e8124a2bf02c48af52ef87fa1112975c1a7006a0bc439490dd21ca1d44007823e8e530024005872892ab18ac4aa52e79be6105c20c8de925b312646f74fe981a63fa296bc0b51bda101c204840b1bd637a46f7838925a312b481f52cfa3a60f0a966c12b02624b060908dd8a573485c959c24d254b16846f8502d881640b2951c1bf0d9217948db529d8d1a0c342d68664a52f175413b5293801e08e2945c5830c4a4a1e31c8df0a4e30f14937c53d1bd94976198817702d9496e0ce828f0e194536146914d1bc5495e364853d0a59494e2048407081a37a46f58df324123fc2927cde5060e3782923cde5060e376291bc1bd024548d69658d0d245209540149230a4670cc41bb41eb853a06c40f5523181460142914c3c51a1948962c19310a4470c1c6f2521ba006485e1818de48d8f4aa46ed44e7832e067c0ce819b033237bc6f38dd91bb614f424e803b01a214b429492ad0d8e139c18781fb23bd440e11e90cf21820004881521584a63432906c0a9052a094c905c3c511d942661fe89068c0b0a3401b90d90e2a42640f687d904f2181495390690baa0cd475b52098b3e37c2903c6c9125948168648dea923f48146f381a3034e376c6ec891f03ba1af416552058d921794313520384aa377a8f9c1bb2337466c8f7c1451bc947b636485e30c4d469620484171bda37cc8e386c9142e10f48d251dfa302) (q (ReplayFast.packedGroup 6 0x48cc0ab44af86fa37cc1388017008a024c04a81df1bce15c46f0803701a2376c02b80490172007420984af0d5e189c6f4858b0f3e37740cc87130e2a183c39d87d91bde24dc887860a8f3f0254965922911da3432313c01f207e12bc357837d1be6104c00b8045012602542b88de1006e03446ed805701a6012424290551bde069426d87130eea1452257c37d1be6104c00b8045012602540ef8de70ae2378401b80d11bb6015c06980490172189c6f484af023a41541bb8def0662069485d8936895f189c6f4837d1be6104c1e78271002e0114049809503be379c2b88de101a2376c06a80490172007c1e18583095e46dc6f7462786fa37cc2b88de10b161e7a1bec0d501a6189c912837d008a077c6f3831506e9189e1be81df1bce0354069930f0c4d1e7e1388017008a024c04a81df1bce15c46f080d11bb6012405c840f095e37bc30781991bba4b2c91486dd1a19183e02b90cf05d247ca257c03700ae0694867871305d21cec1bb8331126d0df600b8045012602540ef8de70ae2378401b80d11bb6015c06a80d3009202e400f801d0d5e1b1436486651bde06941be8deb0822136c38987170e761dd43cf89370a2a0cc424282770baa15841ee83c306f637a2138c0d501a6007c6f88271208637a2138c017008a024c04a81df1bce15c46f0803701a2376c02b80490172007c1388df30b16485420b8de3125e02d46868ddd1bda06646f287130e2a2504182919f0e761f646f58331119a055c35784d50c1617541f742718ae237846f88017008a024c0ef8de701aa034c8ee82710c4a18e41bfd2151bc509c606980d523ba007c00e86c5259e199413886210ad60b0c2bd828886fb178421f430b860a37920efc1df01aa034c98781df01a20d34069801d06fa007c0ef860f06fe37a417580d11bb6015c02481a30ae2378401b80d301aa005c022809306161c5c3cf834d003a0dec89780450baa0f7426a92250d8612bc297460f83be0bac0688ddb00ae01240d185711bc200dc00f80d301aa005c022809306161c5c3cf834d003a37bc3078deb09b644bc2f185d50cca0f741bd8de909620f0a307c5e5087f13bc1f7430b861637bc20a84111bd237ac1e1902d23990c2e022837f1bd210246f6830b081e37aa185c30b087a10fc1f48a170c1e1994257852c86ff12b41e1437d9bd61794897430b8c4218942f082f38d861992175c017008a0baa0efc017008a077c175c0950125077e6f980d11bb6068c2b88de1006e015c02481df26261c5486e90a50f0e0c2c2428115094237a42c589310772004c1bf837d21b208fc17982eb1bca1dcc686882500961a546f886ad13950c2e0688ddb00ae01240d185711bc200dc98987150fb2007c1858def203a162c1e18de8a03b1ac402486b30baa4c5a185d313003e0f0c6f48de50616051480e430b8ae237842c5803701a2376c02b804903461c54852834d01aa034c00e82e9061608fc867866503de48549c68ddf1bc6156c86692dea627034c0688419082e104c6f78de91bd641547f841df9be615c46f0803701a2007c02293130d161a143468127262e077c20b903f1bd1077e2ea85831be6376c0d1805700921c5438987d90e8a182c3588def0256068c00b8045012614b429881df03a2377298bc0d1069a034c00e912ea62703441a680d501a600743328561225d4ac626a83eea52f034c068801f0832105c6f78de920aa40fa897c33d04ed15c691185708b6b16b42da8664a21f0cc494b4abb8b3637c239ec01d048d15c600e8244809315c4145801d0092091238ec9371bd501262b8871d1be60a5c024471d8ae20a2c00e910e87f316ac1fc457180f20a2c05c801f002e00740228de1052a0a4c1468df31bce378c49780931bba343455d83311e820ce46ed873d04e21c745498ddf256218846f7930f01aa11b46ec83ef026237ac8978571126d4c3e8ee8df08e7b37841498de715760ce400f80171e820a546f9801d008a178c39e8def229a11a46b684af01b5453636492a308da14ba39ecde1052a37cc2f28deb0baa0a4c6f38abb0672376c198828d1bc6005c4978ddd229a37b4041807f017214cc26d89370e7a1e7c3ed83dd0a1e0dec97ec4851aab3b846f44abb9bc20a346f18045051634341498de7002e24bc6ee914d1bda0a546f9808300f2007c00e82770bc60db492882db15761b2496786171bde03541e18dd91aaa37a28a6c04522994b3e36292258bc61992709c3050516384c0e9502d8bc24bd2673c19f2059205e20684171bda205c6f447798d5e37740cd82e9012a378c1548045026202dc6f283031bce4bdc1ad8df10ef2168437d930725f900260d3803510661bdc3c1800900221c341498de11a1a4c442c185b3101237a2042c1a7006a20cc0989301010a1bdc37d87830e4646e40858485001200446fa8df319ce37a49128808810b20cc8c0804f078a37a46f880850b4e4b3a980c1a7006a20cc0008007000600a40858ddf0e5a434c987878d0b0620246f485b31be637d6206829721b924661298df484530a7c049411b8286438a023c91907610116686811b1bda20cc1148de9008e37846f890251dc223142c1859f090a12846f78df31bb204e4022829525d62b5c6f381b71bb54bc68f58df0a1571ed42184d1789423762419c0a31a191c460278007076508a60238de10e22) (ReplayFast.packedGroup 6 0xee2017c1111bd204546ec80350092015c0d082bd1bc210fc6f180e7205e160c0178def0912105438b878d0772004c90a90d8805f0d6c6f3843f002e039c0178df3057a04540a886b5022237a436481f1081e10246f58ded234a16f431b8e2883e300bc6f9835b1bce1b2421f8de303e2005c022902f012604546ec81a100ae054401a80490172007c88a87370b4a0ba41bb83311e82055c06d84d508d22e322d2c057057a378408a8dd9034210fc6f1902f01ce160c0249215219d0d6e21f8de3057a378408a8dd905e20d6a21fc02f1be60af46f081151bb2068402b81111bd2012405c8017008a0a7c1758093016202d46868ddd1bda04c42048a7f196e37bc17485a481cf04446f481151bb201140a886b5005e37cc6f181f101ce0ba415e8de105e2379c3028def0912005c049902f0342012402b8035087e1c5c3ed91150e6e02e400f86270d5e145426a84db1bd617941f74627808a3a041bb85e506621c72302c0170126007c00e86c9270247b41bb8d6d229910fe08a8dd9057a378407382f11bce07c40178df3022237a400b8045082a103c0498def1bd617949c040e79bc607c415e8de1022237a408a8dd9002e0114073840901264b2c686880b1bb9039e6f1835b1bce40bc0178df3022a37640d08057022237a402480b9008a4394242848901ce37ba1adc1f1205e00bc6f982bd1bc204546ec81a100ae04446f480350092005c00e80450c0a445438a882b087e1e643be848509120cc46f78277012617542f28deb06f60f7426a8b8d0d5e0d6a302c1111bd204546ec8017008a102404992cb1a1a164c6ee41f1895a00be15e8de1022a376401781f11bc640bc30282f10c1f0a8c6f341f1853200be17581111bd2105c15e8de10b1604546ec81a100ae00d402487150e2e42943c6860503e2378c90a802f1a1a004c00283b90212431a0f8c1151bb20af46f0860505e2379c0888de9082e06840248057006a1c5c3c687150fb2445439b81f10b1602e400f804506ea0db435783310c12182c0ab86290baa13546868d7d1bda0fbc89f8dea8c0b04446f48417022a37640d0804900ae00d438b878d0e2a429415e8de10b1602e465b848da19e08fc00983b3009634320f8c1111bd2105c15e8de10b1604540a88dd90342015c01a804901720ba416d80db08960bac38a8717196e439486790a50f1a123490a823f002607bc0f883b30eb2096215ec2a10e7a007415e82a7242e091215ecdf1057a20cc8178ded1bc60a6c89842bd9be2166c2d09315022237a46f98417022a054435a8dd90342015c02480b9003e005c00e8cb721ca04ac24282bd1bc643e416d87330636402c35684ce857b04546ec85831bce37c42d08df3262a00d40888de9082e068402480570e2a02e48728485054212246f787d9003a10fc198826f1a3609e42ea860b022237a420b81151bb2068402b80350092011435782bd0c5649bc296443f822237a408a8dd900ae068405c804921ca12246f78cb7025600d488a8737172a054c6ee817722d504463028de1022a376408882f11bce0a8c6f8843f0b46166408882e9003e005c00e8045207e35b41b64605887e169e2d38df08b4b0bc4114c91d1bcd077e95f8de6822334340ef8de30b4a37b400f903f08d212141df81151bb202e402284991bde06a40889045045204ac09890e31bb908a68178583022a376402490811bc216d42d980d71be6376c20c8ad683bf16946f6801f207e005c02281df016a08a497345a5803e40fc96c8833003e0efc2c1903f08d2121408a8dd9009202e40d4840b21ca015c3948ddb1bc2035c2da45719cfe37c2257c4af00a112c61298919095f001411b41df853204546ec80490172007c00b8045012602540588d0d1bba04c40cd8cb700ae376c06b80d9208637c208ac1df022a12b61528df2887f007c1df411583be04541bec2991bc5045608a8de1003a034c06a8df11bca0c1c12482718b4a417a08ad215205e0df46f784191a1a09c401b80d11bb6015c02490dd0f0e1c548528045022a37a42c5802f219e004c00282e90772431c242812b024d045602281150942474208ac01f022a40fa1bec01f06fa105c9688de886fb40bc13880d11bb6015c024801f008a4b446f4858b219e0ba48cd427183be022c0688ddb01aa034c024801f002e01dc0d28199034637bc6ee8de7238e24bc1538df31a1a378c6f0825304e237a4476920d24e237b422486411be109c62568df120820f0a0efc0d11bb6007c21f8de903be06949688dee83bf005c0228093095e3774965837d1be6457c6f1862b081a09c404a81df1bce15c46f080d11bb6015c3078604895f0df46f9929701a2376c0cc860f095e37ac1be8df3002e011404980950ae2378401b8057009202e400f801d0e261c5439d87d90962182c2ea91328c1f10fc6f484af1bd6160c2508ff0896303446ed8199087e37a400f86af0962160c1df44b18ae2378401b80d11bb6015c0248017008a024c04a87130e7610fc6f484af1bd609c40ef8de701aa034c05c801f219e0ba41bb833102ae13541f785e70cca12c46f885a3078510fe2578deb06fa37cc1388017008a024c04a81df1bce15c46f0803701a2376c02b80d5009202e400f858b082e1e7c6ee81990e261c5430790cf2456436439d87d91bde10fc17480130baa0ee430585090d5e))) (q (ReplayFast.packedGroup 6 0x37cc00b80451b7a01346ef800709ce0ee46ee848502ae37640d48def206a24b431486af0c11189e2578de1007637b42cb848d051a3434129902f002e0114302835b090a04a409182e90256440a2cbc58b0c1d0d6e1ad840f082a37ac2cb8dee86b700ec6f6848d095e3784146902f06b6183a2cbc03b1bda343431392710b2d189e01d8ded091a12bc6f0828d1a1a094c81788ed0c1d181601d8ded0c0a183e09c8df28c0b12342578de11bb200ec6f6828d205e011420b835b090a12246f7853d109d165e1fe8442807712342578de1051a3434129902f008a48341e284091be61b742c18df1054a024c01d8dd90b2e21242d2c0330e1a437475891ad0dee1d440028053021208da2cbc1a71bce06a46f786352381164e0918dd8895f00f40228e4c891b378c022848d007e4342256d16d1bb91236246930d1be112366f48df11a1a01146f691491bc212b431c8df3052a123437082511bbd12b6022895b21a112366868833241510fe0428ddc875f1f64304437f878a48c21becde90b064092183c12b02410c060ff824685d70a4486e42bd893a37ba150c4a11bd109de0cf8ddc847f04c492341f1910202c46ee80b51bda02166f282e9060e0c0c18482ff1bb202146f3414580b237aa09cc1391a1a07c46f18df10c6e379411581451bc2094c1468ddd205e005c022823f0b06165c2ce86ad0ba615fc6ef81ef0472430437b9059025604c49668dd906023f8c091423f9be218dc8948de4828b022c2d0824b0c4a0c1c3bc8dd88273011413b81f11bc60a346f8823f1bca08ac6ee902f0c6e005c02286ad0892174429e85830b3e37bc6f48139033e039c24284891bb20514091423f808a08fc90a8de084ef378411fc2a926c908ae059916e84530e048f541f19be20a7c89841578286048a088c19f25e501266ee8d0d022201246f188a51be104460228111053e44d2024c03d00923782088cddd1a1a378c0178045012601246f092b30ef214f41748ddd1a1a00bc04080450a5a14ac08884850d1e135423292bd1bb646e40ff87250e6e055c19882770bc61f0417f8de4822b16841264111808a14b41658deb081e37a42d991cf048d0126405859305d208a2017c2a9055637842c98de6802f007c0888de9005e376c06b80d9002e105c20a840f081237cc6f78deb1bda13a41f785e10cca1b0c29e82ca802f00bc6ed81151bb2012405c8017008a07c46f7822b047e0df46f982bd01260a846f692cb22c637746f18d0d0262211a150c2a1075e3772150c37f047e0df46f982bd03e237bc175822b054237840888de9022a376401a8049002e242c9148d0d1bc646b421f878b0f1a429438084b1020a014a21fc1111bd20a846f09229002e0df46f981f11bde242c6f1837f1a1a21142c181151bb2012401a822b047e0bac15e91ad008a024c723891f1bd50dfe1be8df3054237840f88def002e0ebc6ee890b06fd0ebe11f82eb045604446f481150e5637621bec1f11bde08fc175822b005e376c0888de9022a376400b837d1bc6458c6f683af0e5637721d7c23f03e237bc00b83af06fb04446f482a11bc2162c0f88def047e0bac11581151bb2012400b921501ce066c6ee92211a1a48346f6423f84560a846f081111bd204546ec8049047e0a946f9858b25d6183a11fd02f06f908ae115902f06fa0baa115c1111bd204546ec8485054237840f88def005e376c00b822b0336069c6ee8de7240e34346f9823f244237b490683afa5c6378a11fc541011640ec0b08d12845708fc174822b1bce00bc363423f8456379c24281f11bde005c022843f047e37cc15e9257240e1b248e3848d251602da115c1111bd204546ec84850542378401a804901720bc421f823f1be60af486e9115196e1bec3a8848d075a0ebc11584af1a1908ae1508de1022a376401a80b904561b7c0208d0c891b04546ec8049017232dc01a90dd0ea21e1c1508de1022212346f4423f887e0a846f081f11bde00bc6ed81111bd204546ec80350092005c2c584ad21ba433c3c38751242a08fc6f1801322c60ecc9148dec895b04446f482a11bc2162c2f581f11bde00bc6ed801f002e011402c88f71bd613a41f78093171a179c6db443f854237840f88def005e376c0888de9003e011421f80591bd60a9427483ef1be614bc2f3858b1b6e23da21fc2991bc60a846f081151bb200d402490dd0ea212b40888de90092162c90a823c85430a840178ddb01b2007c00b801d048a091c55d873283e304446f480b9022a376421f8e2f0e5a1e340f88de10352122402485a5261243922d2d02f1bc60a6c175443f83e23784174801d1ffd07c608a8dd903e20bc42d28de683e307c46f181111bd210fc6f9858b053204546ec81a90912012405c82eb0e5243922d2c02f0e82376a21fc1f11bc604546ec81a9022237a4244802f1bb6012405c8045053e0bac15e8a8d21ca10fc09582e905e237746f380b106da057c0f042bd805e376c00f801d00b20af46f5443f83e2378c14f82eb022a37640d481111bd2122402480b9124e2a320f8c1f11a190dde2f2909086b7162c90a80e683e340bc08a8dd9035204446f48489005e376c024801f003a094c073858b1be637c40f880591bd60a9415ec5e504ee05ac1f741f1822a376402481a91bca04446f4848901722a34872812b05d243da073d22b1fda) (q (ReplayFast.packedGroup 6 0x8c1bf83811bd1039e0078d0d0026376401d802f012a00cc860800b0e1a06840d48ddb1bde0ce43608f8c8017015c0058ddb0e8208da01fc03f1bc600ec00780131bb200bc0458d0d008a01ec07381a10352066c6ed8def1bba4b2c0a286f72182089c6f4920d1be61b2419c8372844f00bc0098dd9033637740d48def0342376c01d8087002e403c1c0802303da07ec11c84ab19a9077e0098dd9035223146f74145805e004c6ec819b1bba4b2c0d48def012a34340299229118a37a2073c03f1bc600ec0098dd9005e025468680330e1a4374863881b0dee1d44002848500a608e41d6920480f7004c6ec802f012a343402b807b1bb61d04856403f8076003c0098dd9005e025468680b11bba066c85682e9007e015c363403f8026376401780b11bba066c05a8ded012a3434019870d218e1bdc0018053151a0f1497e403b9a1a094c128803e801f004c6ec802f012a34346f3800f1bc602c46ee813101ce37841788dbd1be21b846ef400f80763434007825504a608fc6ef81f51bc1003e01780951a1a00cc0098dd91bce069c11390dd0ea2434c386873f0dee05146f082f112a6433c258827703be160c021800f06fe4d9c6f484850781051601d8d0d028a00a46ef81f5005e022c12241458076004c6ec8de7034e3434019802f012a089c38686f70116005c02290c7259a377444d81451bbd089e0178087002e01646f5822721b6377a13bc2f1046d08fe017808b1a1a094c1228de0844f00ec0098dd91bce343412a80e71bc20bc444540e7a00600ee6f3803b1bc2039c00b81fd00b237ac9b5802e83e315045c04145828a00ba073c2e9002637640d3802f012a3434019870d21ba1cfc86980e703bf004c6ec81a7005e02546868033002e01146f692cb016a37746f1912b172a376c92e90e681cf004c6ec81a71a1a00cc01780950e1a1bdc04380170836039c6f180b71bca0bfc18481391bbe051691a85711bd104e60fa91de81cf00bc68680b1087d00ee17480131bb2379c0d3802f012a343401d89531b7a094c01fcddf1be21b846f1403b85d2004c6ec8de7034e00bc04a8d0d0262377496580b11bc6094c01d8ee11bd20f142d28001001642a448c403b9a1a00bc0098dd9026237741138de7034e025400b8045090a1a3c41592eb0642376c2c1866305ae05d401d849926b100ee686802f0162378c12992cb0026376404a8de924da0f142d284e90289004e01780951a1a00cc00b80450076121400980b5016237b46ee81390f06039c01f92cd047e37946f083050942379c6f4819d05260f1442b40e7805e4b5c009403f83be378468680e703be378401d81f102320ba409c90c10eee00bc00980b11bba02d46f680951a1a00cc01f88590df609dc198830b1bce067484a82931bea0d742c1870d1be61abc74084070bca37aa13bc1df1bc204e486081f105d21f4c01780130162377405a8ded0076121404a8d0d25be377c6de871925ae01fc14a8de71be63e3436486af1bde08f6299851283e3004c01d802f1a1a09dc6f081f10d1608f213bc03b054204e43c1802f002602d46f6803b090a34341e284091262391c1db8df31bd6160c8518df0847b04e43c1802f002602d46f6803b090a022c68681f10b064dcc2548de925ae4b1209cc02f002600ec68681391bc207c4345849703fe43e492781398dee343401f80e784a237c46ef803b092e128c0fd92b6807f00bc00980b11bba02d46f6803b090a025468684a1093a37a46f783c50812067c02980e702560a4c6f28e131bcd004e01d82a11bc6077c6f0828d1a1a094c01d848502721bdc3c190c1007e08f42cb823900260ed211ec03b090a04e437b8783007e378c0ef8de1051a343401782532182005c6f680b708120ec4009823705d245f46f2403f82721bdc6f181df1bc20a3401d84851a1a0f146f68597093a00fc6f74139802e011409c91ef024104e66f181df1bc200ec24282e9057a0a346868253005e1054073819f1bba4b2c914837f0962001c8fe875681cf00bc04a8d0d0066039c2cb8ded078a04e20efc017008a47bc9118120827346b4000837e807f10543c1802f012a343401983b707720f1400692cb04ee1c3201dc017008a04e2017c02f00763552017c02f007637a401f8dd903524b6201fc03b054100be11e8deb00b200ec6f4803f008a0c1c01781de860f00ec1be402f805e12342578de1051a3434129902f0066005c02290d9219e001417482f1218e0c1c6ec423d807637a49448583095e00ec6f4848d047a379c0178de1051a40bc8bf848525d6345a11ec03b1bd200fc02292be805f08f46ec803b1bd200fc2468d0d008a29746f9835b1bde102c2088ded1bd6024c944802f0c2a12b21adca5d1be600ec6f4849924120f0211ec03b1bd2005c02291ef0942048a01dc017008a00ec040860506b6121409cd1ef024500ee00b80450c4e04e4174803b1bb204a4090849d028609dc6f7403b8c4e343424684af1bc2094c146803b1bda165c81786dd008a06a40cd8def1bba3794938884a820b0ba400b80450256041496041398c4e00ec6f68d0d091a12bc6f0828d04a6165c09c8df3047a1d5c3bf84e7020e2de46f5909925de17548f041078256005c0228485020e164a273c4af1bc200ec6f685971a1a1234129828d047a430437b87570efe1e34313902f0272) (ReplayFast.packedGroup 6 0x19c42c845938332164a48ec415263102663398e70805b026401648338cbe20ca48cc40f27d918fe05a863e91db0a0c7b348a584f23cda08dc1af0235055e0d78156911715847a64881812e40f2438c025212521660bc8e3a807b00f4726474d8d261d321dac1850769215e0da909c909f02bc87a406588ca0192425c2db1fdd0f5e20683d6909319b47374295852a2de2419c46b15611f2633987c8905719546ca474d8cd21d3228ec68f0a39208e16c8ec09037175443d4817992a328c2808c9c83e707cc666480f815608ca11cc4e90471202e04c91468fcb068483e47e3870610041ce409b813634aa3e3c4e907dd1f0615285e524811e7e32d88228f1706ac358932e8eff3ab43f087e30fda20a46e0856e8ef3447414447778a024502374c6e90e291dc62fa86b48eb31e4c3f247578cfe365c9d18dc50552226a0bed10b02fa3ed212bc22f04ad1d4606e92768e830b5c332473d8486188a395c2d110391ca66d2833c8e3b1c7468185fd1a0d1c762f785f51a011c666828d0b0bda3422370d1531b4d08d604b8025009a1bdc391878300aa00cc0d4841510de12248638011021e08d41dc45918aae17f42c842fd833e0bf236fc6172431195e2f7865726b91b762f486c7854a189235ac80f0c59193624185128c7315647274627816207a230ac31b063a0a9c18045d99e3a3b140988d8a85bb0f4c16e85d88c23147c23292608c1f00fc2dc4605893a3ae22d3c33f148511362268d568b4b0aac0df86c903220dcc0b1815f032a14bc3e384b501fa0aac36481bf06e606440b187c7097a14ba2cbc40916b916560cd81cc8b2704cc72e458d816207822b8d15913c5144e701839e89cf02740129227227d12c61c6903e895f066c2c644ad803a0084728839e895717bc48144a386a2306a246c1c71fbd10fe065816e876b032c0d6816e86fb02ac039435d99163284660435b8d7e33fa199c51b12190c2e8eb9050860f109431643059f3e3dc41288dd685e3184404942eb8c9a11d216ac5251f5d0af600f80f885430a8407180e513d90a8650c80e116c90a4e76a8e8d025e36b213bc4f919bd08fe67286b919d908e60dc8528846f06e40ba42278cb6198c18d420b875a16520efd26320d617a209cc03d027101ee24c807a81cf1b3c00a408785ae020a040c0e70cba021c0409087011a196c32e868b010e1a140418c52811b115410540878d16021c0468bfc828b17bc9a14087810e2f72083c3e50bd1021e043808106a2041c41c8509067e2dda083c08701020d4441c810709ee115c0a88081010e0d4416a9087104e1dc419941078d16041633f84c881cf1a2c622408d867e2db2043c68d1759021600a86d8810749640c6852c81031a14635407b837e14b2024c3930045011604380b326d2101201fc6610cb20c62017c40b03561c3200bc2ab25c9004e09581010c9d003e05282ea801726344d28351131d002605391e8800b100403a400380060ba400790031bc1000e0028003005e00246f180b70522183a004c0091bce003c6f0800b0026376468680051bba04c40178095002e07f401d8ddb22a200a44ac8dde801300bc05a8ded001e378400580131bb234340028ddd0262000c041807f012a0a5c9808df3009a1bdc004887080774bb48ed92a6801f37940098dd91a1a00146ee8131005e02540078ddf0052000c1498de70016005c6f8914505d245446ed819525d9003e001828d1bc60a546f98281250e0b1a005c0031a1a002c6f0828d052a09446f18df31be2377c31c8281058d002e0028ddd00063434022921b1bce0a3c97b8de31bda02148014005800600bc0588de3051e379c1488df3051a4ae46f04003805e001401d8de90016000c965925308164b62005c0491bc63434129800b1bc1000e0028049005e02dc0078deb1bba00ec6f480131bb2343401f8de100061bdc39190c122fe4a24242858325262032007c0131bb2104c208800e8007377401f8de1002637646868131009200bc6f18005007637a404a804d000640947708583090a4204822880c807f00fc002803b1bd2169c126400b8092378c0028d0d0016480a024c005007637a4017808b008a02d440b8ded1be6101c6f5838925e100fe00282e9007e3784024840b1bde00ec6f4849924a501260098dd9005e34346f692cb016a37744058de2807f0ba401d8de90102004c6ec802f012a34340058ddf007e37b496580b51bba378c09890590dee1c8c0878485229e37c201fc03b1bd2102c2068def1be616cc955403b802637640178409082e10546f692cb001f37cc0248dee801707d4017808b048e37c49c285a1011a37a2002c00f000a486c6f040059a1a00146ef81ef005e0254007803b007e1bdc860823705d2002c11c80131bb201ec9548cdd0342376a005c0051bbe07bc01d803f0dee430411b800f005e02546868033020a002c386403f800a377c0f78d0d005200ec0098dd9005e025402681311bca377496580b106fe378c6f481df1dc24094242858327224b243944005807600bc0438017007e039c37b80050eae1d44852878d020e016486d8dea820f343401780131bb204c46ee92cb012a00cc86e936d020e37bc4628de9078a46ac1bf4005807600bc0098dd91a1a00fc0988ddd2596039c37b80051bca04ac11b82e921ee37c2002cd0d005e021c00b81ed000a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13ca761c87b09e12c763378b1c939f28744e7834513a12ca6038910e958b14842328dc31d852a9e5628b2906822a9a892cb9b06822ab2887d1bd114a2a623c5c4190f15440e0af8b630326063c0348ec09c5301c471447c598fe30ac64389a1189a1f1462d42f7a63a0bda5bdd10716f5274e513834713a528761a48a1ca203340c0b384f2958b0cfc1a28ac4a1f3032491b50f78afa429a87ac06d0809439e06a831aa1b7371c0ca50d98ab24e8c1c08eec94db3ca47a08a6ca19f0e5c86750d581ca368a868cd0309d9368e34c88270f721d8c6d182e68b4f169c51950cf8ab24212866c8c10891430e2ad8116a18306fc29550bba232064a856c25f048d42a67368b32a14f11f43324b81836e2e02851cfe3029d39461ca8e5094e32e4c538509d887a024a55ccd0309e915c62b8834306922ae284ac227060128b622e84b28a4311942904a21944228b2849c0890a59423622f8664a10b39343995081829a050c18e507386be41ca83ec361067941ce1b08092a0d7198c18884b2a0bf149c29681b909e5416634984d09c5f0b5c71750558d26134a828c4a110a9410e32f85ad096540f632f84a900351ca639483208c1f1a3414e829f0c1d38be717833ca0770b5c76683631d720c82818c241003540be30e8092a05b0a3c017501d868e2ce2807c0c90639044e0898f2897d3212c5f4500b9ad21cba7ffcd690cc93c962338e5a95c713ec44e8ae29bc3032c07d4dd998223fe45d1866f1c3a305c46d88d7165a0d145648f2506aa0d4c7cc8345210e20b437788270fda17bc68e8d851bc237627fdc4b518153c96843882520264a347cc412d825a3c927fccf9f1835325e40b84fb0a12325a7f7c06f03212c368018b0c8c33186404944a389462e8a257c029095d128e2518bd29bff37fc90c4beb88aa47da1c6c38d2085284e5f5834314253fb622e8e5a9fd71a142294fe981b63ca27f1c08b20613ed634286170d953e8626d8ca0936f26dc0c94f9f8d9a3c3c70e8c1118321a6c41387ed26ba3e661328c149f1b4a6c94f4f7787c61b7a7b4ceb91ff536566df8ffa9917197c3318c8a943f09f450f4b47836e3da24b0c98712c128465088347168d236646c8d94919723644654d5191b23542682c8d91a09340e46c8d028e5f23643974b9591b22e527b8c8d92109247e46c891e94ff236453f4cb791b232da7b3c8d925c112b646c84ac885b23642164e5b91b2396a178c8d905e1005e46c8016809323640244f6391b2470a7b0c8d9224d1cce46c87329e9b23648924f4191b24932708c8d91c2135b646c8d6c9e6f236490f490b91b2242a6e3c8d91b8d019646c80648033236400c4efd91b23bf217cc8d905f13c1646c8f989dbb23647a04ed391b23d8a728c8d91ca13b1e46c936888a723642294ec191b24d5a746c8d925c53a0646c92be925f23644974a9391b22a4a73fc8d91e0939c646c92489cdf23649104e5d91b2471a727c8d922c5024e46c80929c9b2364805498781d2038c4c34e3b82c63b32702c5671c0938be75c831a9c5327e41a48ac89c2727e41a38b2c9bff45fc2e04df58b5212ca6f9c6510add37c61e79096915f15844574def884a3f426f6cbd306822b226f5c5d10b01008e46c8d031f42008a6f4c16b13d1379e46c91749bcb236492c82611a0526de4db8194858323640378ddd05820b0c94f8d51032534ce0588d328b7f16fc34a41238192048a6f1cfe902451bd62ab86f496c305445b04de19eee18b2309c02b0c2536b66b98daf0a6636b26efd189030234926eec06f051101de03b804e9bb7067c0e64dc59b8a3d624f8c9f11db9376633785869b8b162c7b04dc18bda18b26dec6171b6d36561368d029aaf199419d907287ef198432e86630b7a0fdc2db4d558546263a695d3111131107e2f8841f0c592dde11782f68abf157c0fa858096070fcc4014a2394462c0a5b6cb7f16da2dda68bce3303023cd255fc33f157d344e6d0917e9a1b103420c84131ff1342e6e2839e808f462c006804697eb015402c8dfe89cb13945fa4cdd8a663372684c417076d250633689409a0f101c1f984312202018a397ca6d0e5d14be29785289a0b1994681c46d08d6008a297c6d10a5d3406206862b086d33fe2ad8ad795ae1b72175c7b905d5278e4f18b2e8297052c67bc48302011aee29f808909361aec2964cef8da21342676c53d088133965ab8cf699bf015c8ab4cdd880e029c088918c99ab06dc19b9184908b0f144224b89811211225b6cb890a122db264dc4fb09f2326a660d08d24763dd265fc87b2495262e7f08ed31f09259e150896701d2262a4aac40d12a932de1b78f4116cd0136013809f0266013238ec0b508911c6638e8718994324648a58e46992b197433085b8991712c42e04bfd8ba249120b9c1731b4a036400f90d482e306e40b84bc9884a18ca5cacfeb004615a49af4b8d909e0a225c0c2ab06e52de600f80fe96bb047406d4ad78c324862153c227054e1e7a53fcfeb14fd2aee2bf91829563416c07f4a7f8d1e430c8e14a5d812e4c8a521c59920492866330861493db30e42fe8c3a93c70d1c4fd49cba3aa31d24c7c65d0cc64a924adc0d325f1256625c903e891f1154284848e92a7140475649418cde19a45e4493788aa3b1c85349318d7e33ba493c429084632fa48fc0f30045202e0cc880a8b23) (q (ReplayFast.packedGroup 6 0x6ac31682b70816124209ac103162a04dc09a8baf0d3620bc3f388270f721a4c1968257174e039423d4257975a2ed451b8399174a457445881c309ee2e8c220804b1b5904de0818693026a039c5d74135946e2c542aa821305dd040e09a810322d504d612b81030cde1a5441787310d260b3c09a8693065a274c0808137068e2cc459680e3009634d209bc9fd130e279209ac32d13a60bec1a38b2d009612d48a58109026a04dc6a781791b7e358217dc9f9009612d44ff81091f7a353a167c66f0d2a20b43c98693065a274c2468347140627e402584290799095e12b8d770207040c16782f792fe0d144c242cf82060b3c3378695105a25c442f885b02ee0bdc41290130dde1a4c19682fb0a621b444d28d590bde33d478d81ab06a618b415682b70816469c2f889910b7e264c2bf8ddc8be3153479a42fb8206217c42d8971059e05dc3378695105e1f9c41686ef13360bec319862d05620adc2f8834b8a76418c0cf90b285f710a44c842cf8206095c4d0410385f6040c12b82cf16320d2c374810305f60b3c513834b8cde0d1456686f11b96443c567851715a10b3e17d86d1059e234c13c81770cde1a544129013105a1bbc45b8a2711662d0c6ac85ef19ea3c6c1a883530c5a0adc017834a91a70b3c12b8b3e859f095c17d81030cde1a5441686ef059e234c4c3c66f01ca23d2469c6d1181231042f79343183a15343e2c06f11a50b3e3378c3d059e3fd428b8be487970acc56742fb82064152172cd331bb9084632a86d88207095c17b8103042205dc3378695104a404c41686ef07960b9417d86e995321bac3688b4285f722cc45b82790da22cb45a1841f1ab233d41a9835506a20adc37442e585ee1a4c19681030da2095c108866f0d2a20b4377882520260f2c41787310eda209c3b18399096a0b946e680dd0a9a063c6df864e85cb0b4c33782e505f604246288c1f0bde16fc60543cb911a224451383450f6e1b4452c42118da22f941cc84b50f8a082629f889c82072674349825705ee0cb43378695105a1fec34989871f1e1bbc3c98103166e2cec2ac8b2d1b1e10a4379804b0bd617bc27b83cb09a208245a141038c1e19bc34a882d0ff61a4c4c38f8f105e1f9c39888250eda1bbc3c988270f2e0cfc0818bdd157215645e98d8f08521bcc02585eb0bde13dc1e584d11bf208261d1845d0d0e3e4491641039abe1b640818f5f072e11f42e880191dba3af2081c6d907320b4c108820905ca0bec0848103183e309c22e86870ab20f4678c83971ad9040e36c839909a2195422083eb0206303c62984232689040e91f842502060f447e849878cde1a5441787e7105a1bbc5278a27112222341a289870732291a4cec257167e2f9417b825714aa19bc34a834515b61a4c4178731104a1db419683990db226746afc21b072e00624cec2d3133a451462681091d7e0b9417d499d9856319c32a8b6f0882316c1f5934485f704d412882fa92cb382c1444103860e10948ae85f30be218cc0e4810304aa04d23bccb2912ca398217bc2570cde1a5441387ed0d260cb417b87791bb2174c0258db08ef326746c2898485ef19bc34a88270fda4d745284257a2c61de436b8e9905ee081c13c866f0d2a209c3b18693065a274c2468dcd04ae16466af8d22891b07944f28b37130a2cb40e393b084af18a419f83471c26257c02583991b62170c12b42f78d26134c696866f0d2a274c72282790c5220bc3f383310732095c4f28b37130a2cb42468b2e84af19bc34a882f0fce20b43fd875b068e278c5038d491c26257c11785911d5a3f7c02582f7033e07248248256a2d7257c1a38984a2c71a4c0738778a2b308bc59d515782be2d1c65b51539d8e37f23bcc7791d2f19bc34a88270fda4d7480e47798cde1a5441387ed1d2e1a4c1968b110ef2454c6124779933a29440378c11009636c43218778a2a72c4433786950dae31844ce8a51105a1e4c6088fc980963f228a8ceb3104d3a5e72f92d313733a5c8bd820f15311ede2f78cf51ab23c6c3db862c930f22c4212830722ba067c3198fd50522261a4b3cc1d07a630ca150c967054226e28a7c42307f545362148dc09feb26846e58c5a93cf17b418345258a4a024a4c3c1c9213525864c3896113cd3ef60928127255a3ef4069801d012244ba7e2c127255a3f147fa42cf859e30f28a5cb331a2b0d1c4ff4b299a2a3182307cb291d310a6e14d860ea0871964821506b8cba41aa680c0a91a01123e339848e847b102c11e41cf814e073a2cbc09f0b2d244600f891097eb015c5fa4d55866a35524adc30f12b5431e01990c6808b01ac02251498186468a4aac29112a91d5e2e2875689cf0fcc2735147814a496a004c19f001108f60cf823c839f067c0e746f58cee1bd27dbcc3b133e3edc62551459f8a3652556c3451559322e4f28985038e2cda593cacd069227f255fc65b19152a7e2f585be890319948c084810735026e02a809a87ab0f545134341957e2a7c1a08b26957f0d1455f4ea79d4e2cea8a0d3c3038614dc89ac4f71bc928165028bdea26741e493f917710612f965f28b3ea2632f7c895c33f16712a9e0388aa6940b0d0c50251298bde0262167cb3f0de23132143c287059d24de27c8936940f2cec1a38a06a03b40745024ab9867e2f820b4c1691571449e0b4912709e2198c0c6512782d2) (ReplayFast.packedGroup 6 0x130c3688c3b1906248484342fb82fa026463f88fb11f205dc337810302561a54416882f0dde1f9c0ea8c29124230ec0be809918fe19bc34a882f0fce040c07b929f182a070c70a41d5a2ba10944588307033e18cc27f829121690266337817d0d26040c04c84b9187642f417d409982fa312c36b817d0cde040c6328695013230a40ea8921187507563378695105e1f9c07b86cf253e320c0e19268813305f463288fb11f205dc081812b01321b3c64140998cde1a5441787e7104a404c28090ed01323a7429b835506a63f5421390b282fb05f408184bd0c1e05f41fd8475020604ac23384b903aa12f43378d230d261a5c41387b91a9635dc69685b90b7e41e47098697105e1f9c41686ef0852107c77a862d0a760294148818310fa21e41a545b988ca1b64343851f1e863c6471f83df1e510756081817d097a075227ec52108ca175c36c86870f2a16e404592a483ab040c337817d07f611d423384fd0d2e20bc3f388270f7201bc7a98651253e070c0ea81d90b7217cc7fe85190a7610a460645f38a32316a2dcc06f0bae058422488e30436454a27ec697105e1f9c41686ef02ee12e409588e511c22cc461e8c35067e2f5c2eb8c331812292421486f3083e363c319853b09fa17cc15b90b288cf3a5c081817d07f619bc23385b90bae3a4c28c8c548baf11945548f05105516e63378e932261119e25c8467186d11d623a86d70c1d11d636b8475020605f433784b90d26039c6a58d230d2a209c41290131a5a16e43678a0f0b7e33e422788c91ade175c39545bf9af22cd22dcc4650d9e283c2dc823109ee206c27645b98bd617f4503868b0ab2170c248d0030b7111d6081817d07f63a5c33784b908ea3a4c62a8519186d11d62908a931bba081c3378697104e1fb43dc87ff25a630dc898875108e90fee1fd8103097a05f2233cb31125629221fdc60f0cde1a5441787e7104e1ee43cb846704f205f4081812b13c6384c6a584911a460fec23d44918972040a1fdcead08423f7c1fd81830c25119e3378695105e1f9c41387b90f2e16fc0be81030d26119c32884910dea441c39847cd965e1db619f8bd48e6337dc59a46f58972119407386d90d0e147c7a18e350966050c941819489231a4c0be85bf0bbe19bc34a8103104e1e5c41787e708ce1ee47fe866f0d2a209c3cb882f0fce119c3dc8491220e3082248c66f0d2a20bc3f3882d0dde209c3dc879702ee09e4095869301ce12445b787308c27067c3094651904e1ee476545df8caa0212233c4b9186a2cc425c833f17ae30746048ead08420e6c27b83f508ce49644b345bf8c1e19bc08186f50b7e407485e8d228b7f04ac3378695105e1f9c41686ef02ee2c4463088f311e230dc61291310bbe31c4183915d084a3bd47ea85be8bbf19bc34a882f0fce209c3ff87b908ea03748a08c5510761b3c63a447588ea41e4225865118aa2aa41e785de8e633f7c75683fb033e184c23d46f5820612e40be46f196c6455c79446e9811644ba305cb7520ba2da2246c5d111790d6634980e682fb0d640be848c8be31154606417d82fa130c081417d86b205f4246c66f0d2a209c3dc848d16664174598448d8cde1a5441383471a4649ec4ff417d9d2e19bc34a848d166e2ccc59689e5105e1f9c41387cb068605f45928b35197e13dc7568399165d12363378695105e1f9c70983471a9227d44ff848d073227ea246c4211d5a42bc27b8cbf14010d661ac81030cde1a5c413848d0be2182c0ed81950d26039c3dc86e9221e4f0c3e684728dd3016c3cb929f24f6302c626914f183d182e33780dd11e917c626186931862039c61e8b310ed60cfc5eb86d11882347427b85091bca30ca246c66f0d2e209c1ac810309861ee4759848c8b7f17cc052834a86b30d6428bc6930991123661b905d188d0fb622f890e86b3040c337869306b23114607848d0732039c61183ed18ce16fc2f78c6a87db303c34a882d0ff61b3c63386f518c602041cb88270f96308c22084230b7e17ac28b8c5307da11541e9901916c23f4228bc39708be24444ac8f2903fe36e2246cb1118c10d66081869306b2021408183590cde1a5441787e701ee12345888c47154e31d42808f8c891b19bc34a882f0fce12345888c4718ea254c612448d9822392c60d435986b21b3c1cc866f0d2a20bc3f3882d0dde209c3cb81770256124428b88df183e2374615841f08521bcc31686330a76140c246451781ee3f7c5b781c3032a016c1fd449191ae236c60b8c0716de457418388b10c66067c7ea848d8be642d21acc66f0d2a20bc3f380f71f3e2c4462386cf18e210a4379853b215e13dc0e18c55032a1f8c92542ef966608461a28ace8207040c5d98103133e08440818a088423123408182ef18de2cf43378695104e1a4c882833f06b230ec7db8dcb18b2145c108435994a619bc34a882f0fce20943e1876d105a1bbc1cc8c2906b21b4425a82091906312c3e48c5886b331fc47d88f90d26319436c915d084a22c418386af038a0724319841905621c543be87d906b22ddc305448d82061a4c17782fb81ce31ba177c1030cde1a5459e8a53104e04d610989468207040c09a898c859f2ab458a4135826a040c12bc9f7162904de8a8869a826b040c51b81370d362094809882d0dde2ed446188bf162a04d43688bb91ab217bc67a8f1b051e))) (q (ReplayFast.packedGroup 6 0x5dc04c8265144e0b4c1b785310d260c9c52c8fb31eae369c100854d095e3cb2139c0990da22a04139910f072e09b424186f084e70ccc3378695104e1ee446c834504e6395a46ccb35220e1daa199ca81221e058c48786d11da623641998cb691db026456e8b4915021a4c80181dd11da2b9a498c55b1b7a24c45068aed15ea43f4570493181022b945778a9f0b8123b63498a8116922b740ee92450ba226cc476866f13061a5c1a2882d0f262b745a486931502077422092450ba2400c4988a0d15f62b82498c397010224c466749838d262a045a48add03ba400c4c18ae7a48a1a4c2e8855b148e36f436c49838d262a045a48add03ba49142e8900311da19bc34a8345105a20bc3c987e7130626ce3ca86d893072b9c4d98b0515e22c4c2108ead079a14040258af90972260a5a8c33f1697209c3dc8b4b141a2fc48838bec969730048838bf6968b300c8838bf8964b063c0b0826313612b765a48b2493cb156c92290030db2416c2e88e8915ba2792592ca810d26120404c48ed91da0262552cb7b16c923b63378a810d2649145a488ed0ba2077434b8aa50db21e544d64aa58d262a040ee8441248a174480182c7164a12e44f28b45154907761cb900309862c941638299059a098c0ee8069269e3ca2476cb490d262a04240c3270ab649148018b4b04ca174482d8e8905c2135c14c8d3311da0b340ca848126d6167490c4b4b864e400c16384d696931a4c0738a80968b20bc3f3882d0f26209c3cb92450d2617442c185d51692283457d8b4496932d545cb8b4b08423ab41e38f0707ea14049824aa5954a2d22506c82d0dde209c3cb8a0c93e70d1c4f94b4f969e441c5a84b258656135a588c34713b92c361a389d895f710a41e6885104aa094c7a54aa5970a2a945a984231acd2b76170899295b71b3c2e842f387c61c3c1318f291a0613cc93080d705e523d68908a5c894723d425183ad17612ab67dd8fbf078a369a540c09914fb3a64538c2651a5927be5f6905d17dd1e5622f8617200627bc4f28263020e035c3ca49ad8ab626b2498c55b1dba24c24d9c9e50d0a119428f89ef1f6a0cd44d94a698d1635b2531c3e30db928363fc8307079e2832523c59f20a6498a506c5eb24c5280e5fd8194940330847798c1e874f0e9c7ab41f3835207ca4fdc1751e1927e66be84eb1bf927062ad82f48a5f3d0468242758a5e09d2294c0890a5126d64e083d3136927de32f86871bea1b2a4fac5611bfd27be2b08617111641046db49e58ab61a1430b8dfe938b30b464083d318b926ce8338fb49363008c35e8106921b1a1c7a1851f121926b6342861720061b7c82985c0934f3a1479a49a587c617e4278865f0d7a1c3a4cfca0d06862f9a4cec2f90809264e2328e24931b196c1518952930f159c1ce490d9c6a2b12395d1af230215aa297c26f20d2024430d852f0d951ad6291890c86ff1ad4395402980520dfa17ad18105e9254e703825b09dd041e6f381071e511dee3bd893191b21992471c9a311c628322ebc4830bad24ae57d8adc8baf175c1cf49218252053a487c16308d60f9427948f98116189247acc5117520d445ec45738ae63102309c6130bd11d46662875091c7071c63448d783523c0a3b8c6710ee1234e29684ee8a43148404946bf9b623cd40988ed886b71afc1ad893109f2338223acff708ea375a461c61f06a63f8245fc3bb07ed10b6345842d0b8122e62418abc8b3316648e948af9e8a0f1479f45e78bce382243cc5611075217e6ef8e7890b7474c2de483b88ee3c94794482b8ac2458240dc01f073d205e0d9852a8ff71fec210842914c51fee540842314bd1d466598c8f084a32923a5c60d161a425a3a4c60d115d1cae4d689a7084a26aa35ac72b138a108c4d8441f8d6a362a1a9c41f06a51cae210842913651bd697d8eb1012e38c235cccad1932142464f46b59efa0f147c04651a2fe167c9314613854a09ba2f9ca7d14d229c454545df8afe45ca2ebc01f01f516e62d184b08a6f43342dd44ff992e205c64d8ca68007009c0128002883f1d2c20f44fd813e074223ac3c52001119e2f786b4884f0e6422042779b623f641e28fcc847f09dc11f441f995632d21fdc421199108fe66b8cfd0a1208fa13bc6b904ee08fa1f6d3d31fad0d5612090be853f0a7c310431d91720c721a9c74919610bee7a08d6926bd095e22f83ed070613ca0eacddd05324a920becf430f2a0f7c0b08f28820737746fe81f71d8e370c704409981322ecc081835302f9040e081817d01321b444a08697104e1ee45d3905d1751040e08184c302fb05f40ea80990a2e2c545d3833f068e2e6c4f785d70a322eaa0bec1d5073205f20eac099175a095c04c869b104e1ee430781d502fa1a4c17d869b105e1f9c5d28b15174e0cfc5cd914117562acc5d142fb81ba2c545d3833f253241e45cd8ba90bbe2eaa0eac17d0132095c04c810302561a4c0bb84b901ce1a6c416882f117e230c5d68ba517522ed437787e703a905f604c8103175e34fc5d384b91e763a4a04cc09902fa39a204cc09902fa282204cc09905f60d4e25e8102813305f404c8c7f02060bec25c8c3b18ca19bc34a8827105a1bbc095817711f223ec41787e7069630a474d927d18de113c62c869309f90d2e212830722ba22c43198fd50522067c85a42fb82fa312c17d8c650206) (q (ReplayFast.packedGroup 6 0x19c320832890f317a475d8dc7156e379a3a5c5610e950ca603386d7221e1a4c54080990ada0ca455485cf15c209b419a887909a12aa6194856d044a1a4c1938a810132019c367910f153e3d7c5118aa915c3134c51ec39314790ca62b682250d260c9c540809900ce1b3c8878a9f0652173c7af8a23155228f41128f5f00420864124863d211e45ea554cfd9119a43048f28fdd0c9214cc00b8f34865318345548ebb1b8d019e5408ae1065215b4033854d00de19340ca406b880a17a403588ca95db0f84794432981322a04349856d00ce0ca456e886d237e134c268845d0db21a1c7b84add80de0b946ee929f0322097c1318d7d01960b349b58404934b0f8c92586d9134a1af40b08263020d2ae655c8b3a86531a4c2b680670652174c2b68225058e2b7256dcadb153d2b9e6d180e512fd019e54083f102ee1a4c2b6812b064e2b8413c806f15ce11c407b84b903264ab42e98ed91c663a4496d80bb238a019a573c69b104e2b8404c927d15cb09946ae4ae18ada08941638693064e174c56ecfa91ebe0f5413d821315312aa655b8aa891eb36c447a8e3295b7058c4d24ac59b86008a55bc15f01e2063a46bcab711ae3aba55bc1a1034a3b5a554c21904da3ca2552c3e315512a7e1f18f5502c6449c8b44a97a35e40447634a47905e1f9c41686ef104e1e5c91f834a947b09b45b14a399fce162c7c54a2f84ca3a62516c265013121261f1846522ce49840dc8849080a01b412f80929093097c84e45538aa6212250cd09d21e926b646489ad269905e683c883102f249fa359c7d90d6528064a3882693c7077480e8a0113c5282609b8a08940328048a58d2d1d3244ec1328a08940334b474c8a811402352c1328a09145a283c1b18a191c2528b67258a0894331dfc76f8e86940334b474c82650da228247258a0e93df158439948638aa6218a422c253108927861c98fe88f170a5c3c549c1814e339a4c1c6892075211620488448eef19cc3bb40879c76021a30cc34713c10f1e9eb83c68a3b17d49a143c79d5a10849ae84fb0a020fd498283c689030a4454b4201a27a0e420eec2730ab20774100839708fa1cca1aac263219d0806139855903ba080424092810dbd0806139855903ba120434982731c8a260c2ac835520b616040ee89c101fa286450082010a3a133a100c2010d351476523905b136e4a0c034930324c6147430c49c184e6391434d882d0dde209c3dc89830ab216040ee8a19148e27043318a2d05320b349bd92630bd627bc08c926d097a40a2516c1dd04e60d544c18e450d3628644e086630ab21604523882d0dde209c3dc8a0105124a0c03492630bd6186451689ef9c3a2f949a189ee945b1a6c28e82009383416c3468e45138212f41004a1993063a2482d8023020e283627b85eb046237e2500cd2d130709cc0ee868d14651ae61b18e2e86ab260c0ee82730d721a4c197868d0ab2433c16c835493cb117c39949838d72260c261860e93071ae40ee8273219e09b4887474d8da2183a35cc27303ba1a6c41387b9141a112c75a82d7221d123676390d084e7260c0ee86930d721d342468273072e35a434485d12622160432f8f4101ea056450089e519dd28063448ac321020da48ed809284e709cc3a6c6cf0d7112363a6848d0c1d1d3650c86b98d2612340428982891b1b443498983145a1b5c51c8a2f091a12d451e8df917ca1d3434b8825202620b437790f31e3617bc66086b92686280251ec6930dae28b44c189111e8237aa246c397091a1bc251dc09d1a0d28e636b82738d2609ca519c2d723f128be5168e7b0d36209c3ff8e691e223a9a516c6d1248a260c34980150ba12836239876a93df27bc19f8b2e940f4d0c57989ad8bd635d24c1ca0d130628244d68a069307260c50cc69315b64912506c6cf1305279608e832f0b4d26ce34483631a5526b66608d76930729f4498c69b11b3209c3ff8a09141e3c4450347958a3e4d6a3bdc5e909ca1b2a2d3c65f14310bee1cb82fa895f3e5c07f44818d1a3a241cd8385070238e468d90910b810cce41d8f290cc60eec25942738ba22bda100c82711b21ee419f827283bb0264540848104021a4c2ad839703ba2d24257912512620ccc4d68263204a3ca4241869b0b4e20b43c989830f2a0cfc3bd4983977e2f345dd8bd1200a2f1a498c1dd169238323cac69b173a28345cf477b962e283458d44af84ca09b425741dd95021a4c24086d703ba080451b448181320804540869309021dec3ca826501ce24c434d8b5111b124c65e1851917951e563bd86931502039c3ca92450d26400c2e888ed8ab6291c6de4795840212043498a8101ce23b43ca820109021dec3498a8101ce491480188ed0cd2421c34985d111b2291c1a2893091db2c841a28ab68ef7120454086930ef6039c4f24795979e2f04506869a8ef7156c48780e71dba1dec36c448184022a0434986d7090228da100c20101311bc679484832205169e25c86871eb6365451680d708390cce07386d90f2a40944c1839704be098c794848309a2370c59281d91ecd09ce5a58b4484032a041398265040223b433786930d2e039c37885a7067e0cca4c1c51f0d0e12e456248d9904e1ee451c8b4f141a2a92378ca331452283451744af872e3ca4241815f1e410cce51e8a0d147509ce47683d4840309cc54086d111da) (ReplayFast.packedGroup 6 0x2af2419c39d22860fc44308e728e2302d47b982911b1602bc70c802500aa02cc78e809507023b841de8485118a128424a8f831d8a176420c819f218e211c26b80b91ee11bb678e8d8b0bb204cc8c88e728dd3157c376469d8812028c21887af0f0e1bec38843a780de44b420d865685e71714179416182c21c3c13186610cb23ec20b0c16108da17e218fcadb00e10c1610d852e85e71a0c2ac8dd30cca34142af8832846b0c1414f8d8683fb275451580e112e5071e0e389a083b735a418f415d83b64a7c7f780cb05e62e7c0ed929f1fde032c6ee815d072a3ca41308b9c82bb377414c81db1fde4a7c065815d173e26dc0b189f9254905765cf81db253e3fbc06589b700de196c32e86590dd2377472882990d3a0e54794826103fa2e840ae8ba50f8e20dc2e88feb0e66396c954809902523b6c1938b23074e1b847e089f11c5a3b446d382351ef52e966fe8e4f09d92e865cf81db1fde4a7c06586e9072a3ca41308ddd173b2d440ba46e983b64a7c7f780cb05e70e541a841db85e6076c2ad89b71f2e1ba407a869f207126de1ca86b584c63ca2179c39500de064c0d681db07321ba45cf855b04ca1ad436c82f3136e4aec06c8e2504be371c26646e983b6097c73846b580de064c0ed8b9f0ab62e9406c8f4885cb172407341db83b61ad42bf85c905c91ad61ca88bd16361ad40ed806f01e2064c0af80d901ae25942be8d3883b70e5437486b503b6039c03788bd16360e64078819302be035c06c89650afa13247128a028dd3039c5d446b58a9a2e7c0378b9d17420e541f78ba9117a2c6c68181611b861ad40c986c103d203343744ba1973e1b645cf8b9d072a2e825cecdfd01662e725d0cb9f174a2e841f74ba98afe0b925d2c35105c92e86037816108da370c0c98f930366033434086270cca15f46ee4b9f8da6039a5cec4491bf92e5e03490df23b52e1633a84fb19a52dee33985ef1dc52dde04f91a693973b6c03389ca942315fc1d0496192c228425bac5011e292b5627483e6958711f41cf4a399fb636cc1e28fce92f717fc1ed497989aa149a4bbc39503b922fe45f883a92df0f3c2f59263167923f6368836311fa09b44b6c26100e123f61ca8b62915f079473042a98ab2171433f8eed11360aa481f8d96910b1a348678a3290d31a342ac839507323bb47d58d0a8ca7194c4424309878a000a0fac38307ce07d4184864909d70e0c6b8435184363ca2001c003009d0c2618484eb0dae1b3c165838306a249647b08e9887f322bc6bf4351a5be0e0c92283e886130d44184858086a3156c4f4430987063b4c96f41f58dae4264922838326f60fe42ad9281169244dc22f845714160d440fa8ec70196034444d8ac31dfa0c2447e43518d9e0d4484c855b248a4dec940845f07f2115c5058683002a0e0c1028f4d1a59217e8c4885f1cf2349401591c512450d4684c83830ab649149bd928108be0fe422b8a0b077a21a436783510d231b4c3484351a13249140fb86cf2132156c922937b2502117c1fc845714161a043458383077a110c05a91371d8e12e406580d102d60cac7a8864f12f625e44b7897712da0d4451c8370941719940fd893581ae3b1a1fcd2450706156c1fc86cf0dae14b436980150936124c6b68d2c80a7027c02943f9a6f613a40d98091248a0e0c76992dd050a064469643f7855241fc1fc85a105fe0fda15cc03900b2103c86e424f851a093c49a40a5814a09f415c4329865245ec59c820d15a9071e50581c718cd2dbe68d85c087c30f842bbc69b104e1fb42bb935d16cb2cf41098a5287c30f842b08b650d1a0b5c85343e196ca425c1c189ef0d1a11741f0856104c642125b2c56d00ce2a5c84b4aa59b5636bc26d8d60894b129425845438da6039c112406b87c62a947aa91270cbe150c03543d188ba0f42591cba1067e2c8a4d6c827104a1f2c80989ac96c3167c1e04b5d820239825aacf9701f92d4e19b92ba882b1c8c3c18489082a38ac437497f96a625fa5a8c09116a12d4e15989a096a302241664b4f961229621e5ca4b079631325a5c61713e92c5e0ca8b1703252196432833c9693022c22142bd857a03e46b4900e87db0fb46d74273873209ca510c65b14412d167be84151f05169e32c85a6964b34cc1444b21872a15e48054b1b917a3ca258bc1ad0c4d224e3478892956f1a242bc8ab69627439c332430b85b60c2a3c8c79110252c1634685c31c8a3eac86c4afba13a101257cc39903b92bd66b490f695e7156c3874af18a022bbe29a92951b192b862fa906486bb13ec1ae4ac38d062ade23e8aa9872e3ffa4bec5cf1c4125a63419095062d085610a8969042625f254fc1231ed1224e16d8892844f047c0d9822724d9288632f866317d125ae22f80868eef10a43bb475188523e921fdc75119f60fec65948d388be234a10ac21512d526e651e80708d731a2435c47498cd239221f0d09722fe1d22194c56d13710c2e2348b5c82271a346b48ac306360904089421984323ca2033c09906520994540832900ce15b4185864710f10c2e540809900ce0ca42b6869310f2190c8018dfd07c20f8c1938e1d04ee0efc1de830a90f344746ee432995020264033832908721a4c367910f153e106c55486470c7621e41968db11f521a4c196856d044a3d7c51182551a7a3c1c510487988722a7c81188789553)))) (q (q (ReplayFast.packedGroup 6 0x3e0c205822300a23df40008e19047a3c740588d8b1ee600940048f7f07e6166451d82af1a2100266c58025016200240528f810816088c04a827f086234443d684d70e0a200c13c87c0847b08f46c5427f87e213aa11ec009014a3e042058223012a00343d7843107e20fcc2758f7e801b070c11186fb0c0a2202004c039014a3e042058223012a3e1c0068f7301623c746c580091efe0dec1f9843119ba1ebc3d6827f0f3225ea004cf87001a3dcc6c580b11e3a00e411180a51f0202240048389106a1ebc3d586fb04fe1f4c4408603047a04ac2ec8133090a1d721c4c00d1ee602c478e819f1b1602947c0840b044602542fb85fb04fe1ebc3eb84310a220de61f884d526f509fe11180890f0e1bec684891d11021214762812b02661d72004cd8b1e3a01540528f810816088c04a80090dee1eac440843102660fc473984832501003602a8039014a3e042058223012a022415682911a021ebc3d687ab0df61c14386802f19be00a40d48f7b1dee362c2cc8ec5004a22047bf80d110ea04ac1f881211d720c546d081fb1d8d00060288f7d00723e0c11180a51f0202b40558f731e3a00047bf8059001a3e1c148862b138100367c18f7f01563c740568f731b1602947c0808b001a00a414292410916048e2bf8a248053362c26b80291e8d00361bd8059033e00e40528f810816088c04a808901161bdc37e87010f06451c3a287b5227e0ec47bd84370b061214244862911f2188476281d10d8a178c0958de2800302b47b980a51f02102c1118095000210c421b8d0107e218a47c28f871ae2201c2ce8390800302ac78e8d8b007202947c0840b044602543d787ab0f0e048c004800119be003409585d91dee0ec42428eb8824702b47b98d8b014a3e0414782911ef63e1c2f2840107d20de41c888090d8a160c8ad40519f06167c35b8f7f0712014470c80ad1ee60a447c384011ae101467c1859f0d6e3dfc0528f810816088c13f87070e161bec3da80511ee602c478e8d8b1102048c0998e7284ff3e0c2cf8d8b0d6e3dfc03f80a51f02102c11180950f163dcc0588f1d04fe39cc099818121d222023c5c38904460a440288f870f5e35c437d83f110e20abc401427f8d6e3dfc03f80a51f02102c111809502461bdc38087d30f6a10c41f8827e8247088c044812311011ade0528f810816088c044878b0f5e1eb437d87050d6e3dcc05680b11c323c746c583f310c22204739812382561764250812290673c9c438478b844602947c0809508620fcc70c80ad1ee61ade14888328b3f02947c08f83044600d470c80ad01563dcc41b8d8b00663c740528f810816088c04a87ab0002337c09585d90e223bda028c223014a3e0404a843107e20142000c0330f5e1eac37d80090002013a028d053044602947c08095086e34043148f871f0a167c50b8ff1132623e201ac0a51f023e0c2058223012a01540288ec5006a06a438687170f561f6c21883f107e63dfc13fd05309aa1d4c2874051814a3e047c1840b04460254045827f1e3a457c6c58f730066009435b8cdf1dee1e2c02887010f6a20de68088339f0e08a47c2478b9b163dcc11180a51f023c9c3c588810e021ed42d7cd010b5d1e2e095871189423ae235bc025044602947c080950dee1eac0288d011e4e16be1148f868b33362c012803300aa02947c0840b0446025404583f3147610c468882790f56135c66f802f25ba3bdc19c8f7a84ff1d4c7c1819f00aa02947c0840b044602542cc870d1a861eac26a843107e20fcc13f45998446128448443a99ce620cc7bf422384463e1213fd0531efd088e1118229044602947c080951f0e103413f8f83204a0e047708a430b0616642d1848509423b1401a81a91b160ea47b980ad0162386478e85d900aa14cc35b8e7309063e5c2d780ff1ef605dc14b8b768d6f060485b8b708b5f02240458edd1ad20db21d4c0351f063e1c0528f81012a0224045862b1dba35a41b68f7b245a389c3c5427f918a088e20f80a5816a02bc7b98e191b1602947c387110446351c52e8f471e4e18dc1d44223814a3e1c0598f1d015e386405a8f73012a1bdc37c870504fe39cc35b8837090640941c08ee1045216bc2d48d0b092a088a41bcd8b0066009402a8b450906451c7c28f7b106e3d1c29c90fb07e205dc0bd905b25da3bda41bca110afe0fc4245827900c51ade6c580250a7a3e1431b844107e214e40318f4704f21ada419c17702f63bdc065886684ff1be4382827f12451c466c580b31e3a18162ec812b026639cc216c0c92029105e09585d90266127487c8e7284473e5c7b840a58e223df420b80b51ee60a446c58033015e3864012805501663c7404a8089085a18144a891150df61c140528223218e013409585d90ebb048c7394223804a3c9c2bf8833044609e4031892307e239cc2418a10814b01546c580330e1a1d747b984d7014a3d1a302c0b31e3a02bc0cf819d0332066c7c18f7b1dee3b1429e92ad0c0a424c09f8363032a483a216c0b31e3a10b40cf819b1f061274762442d8e223df420b80b51ee60a442f58d8b006602bc70c802500aa02cc78e80950112254488a86fb0e0a10b4863804d025617643768e73023a4052216cd8b015e386401280b31e3a02d47b980951e4e135c2bf8833003e088c21682790b9a173c02f89231ce610f425b84bf02ee) (q (ReplayFast.packedGroup 6 0x34c250815680ff00340288f7d1f0600040d281a903563bdc7628f7b061e4aba01ac03b1e3a02c40238e19001a3e0c055807f006a16647be800980123dfa055c095014a3e04111800d1f06102c0238e1900763c746c580b11ee602ac000850f090a0764762895b1ef60a3c1d440ab804a1f5c3ea87750df61c143d8887100be0acc21b403b814a3e040068f830816000404a8089038614cc0cf80ab1ef600ec76281d90a1e1f6c3a385d9039907660068f83034f12142448ee11ef902ae0068f83014a3e040238e19039e00347c1819f014a3e04299840b0446025439f87470fa61ed4288883508621abc358862907e63e1c46085e51efd011e0528f81001a3e0c20580010446025404480ad0156362c7b98f1d006614cc014803b1ef6073c1c6873e8077034c0cf895b061e1214090850f02561f6c3a381cc805302947c0800d1f0602ac78e8533015a3dcc11180951d8a17642ca87430e7e1d1c37d84150f6a07642d78f7c801b00346c5400f833a066c7bd895b1d8900360008203001a016402b8f7f126a3bda006c00107b23c744628f7d001a02b47b9803309263b140cd80a51f02102421f80290df6080c02386630112126c7bd800f1f0e355419a92a301ae4a3c01d4029800202947c08029034e076224dc3d91e3a23147be800d015a3dcc0528f810812124c762819b087e00cc0238223228e1bdc39f802903b213f42bf85311f3e424a249c43f00660f6478e80470002088c0528f81012a02244ad80d302523dec16c84931ce6009c462804f1efa1bdc204800d015a3b1c7b98f7f00b2451a249c001008e034c09f9236887f0f6402380010cc21974044812b1bc617621ecc0470002198432e80891b160f640958de31d8a04bc49685411ce6120c36684cc87b3022c7468f73011239fc70c8d8b0002088c0528f8107b20fc41f98f7f07062b5477b843f104205fc73980cd04063ca221fc001011609e413e8f4703f23b7413743d98446220437c8705004a000432e8663012a022c8d4853900c209e419b8f4702ee3bdc0fc919504de05fc76e839716f239ca19bc0010cc21974331808b04f2355a023c0a51f02011c20488c51ef907666c582231102014c70c80ad1ea1011e2428001014a3e040448047093212747be8ec507b2362c1c48ca91e3a41142a087e51dee335419b8b5303b2147c11643d9825600046c5812f1ce6033480a43a99b1600947b980550002088c04a8eb11e4e135c0d3c1f9256d011e7bd808b07b23c747468f73051e0ea470c8d8b004a00cc02a84850002088c04a8499093a3df476281a7008e1c5c758812f0f1a135c7398e4703f203347638f7e87b3362c05283891f010ea60528f810156362c78e838989320f647be42bf880e3dfa02ec43f1ded000615f8e19014a3e0402e8f7d0002088c044808b001a3c742a08e8d07123e1421983a90afe3dfc7cf892d0a56121426a8ca088673dcc7a38029221a14e21d4c3830a8215fc1cf91431f3e2b0c1ce892d0596127424989e087130004045805d1efa0afc0068f1d1d1a3dcc6c58e19044602947c083f107e63dfc1c183890df620cc858802887130fc400082bf1c3202947c083f31efe0e0c56a8ef7120e1394045805d1efa003478e8e8d1ee6102401c82230f5e0e2421283a9125a1b3c60b43a9893612743328ec50bc206844a88f8687130fc415f8e19014a3e0400083f31efe139402e8f7d0812088c04a808b086e34047c286291f0e285c8ee86650d861892006ce191b1600940528f810812088c04a81c3001a0f641c487070e861e6c3d783a90862202c1f883f3076f3bdc8388f7e875302947c080950a6214a426a83a907e63dfc2748ef702f606640e543a9812a0224430806112320ea215fc05d1efa000411180a51f02025405680ab1b160e2415f8029009e009c7c28e730906284403685de857f02947c0800100ba3df42048223012a1bdc37f87010ec21ed41db8433086e0fc415f8f8487b3121424e85971d890afe298878301563c740568f73014a3e0420480390446305c1c68f7b07b23e1c15f8f7f0fc615fc0ee85c9171d0afe3c183cf20ae077c2c182bf0b623fe420bc57f09ad0f6611184eb0d923dfc84984851c8d0ede3c1800100ba02ac78e80ad1ee6362c0528f811efa102401c82230c5218ac7c38f85071a3dec8e0858323ba44fc23e92831efd0e3646d914687133c7420b8d8a80bb00047c284990b720f02000c00100a23df47c2805d16c20f0455f904080bb127c24a838c80a3022404580a51f023e0c2998f1d1cfe38646c5802501623dcc11180511efe0e241f8842504fe3e1c1c1937b05220fa402e875f1e4e42c426b405d9ee609e413e805d1e8e07dc2458ac50afe3d4432489de871301447bf8089011602947c085331e3a39fc70c80551b1600cc0588f730816088c1c4827904fa3d1c3e092411f0e1754148862b12aa250c28391a10f650e26044808b014a3e042998f1d1cfe38646c58025006602c47b9840b0446025440187070e161e1c37d87b5106621c401484330c520ac43938503076e160c11ec57f0b9901460528f810a663c740588f730112022c73f8e191b16102c111837b07e6014458187070e061e1c3c08e4709f20f62028c0a51f020fcc1118095011609e413e8f47248217541ed879b0f021bec3d58871056610ca000c0a51f02) (ReplayFast.packedGroup 6 0x460c1c0839b02ba01746a68483230601fc2ac902480ff460c1c08f970b02168c02fc49f07850176241918307023ca47a080fd0906460c1c0839b02ba05dc02e8ef70012231409f81491f06235c6c58ec51e3a027c8a4802d157607e48e983c1099219fc86c402d8dfa1c2404f803300ae0fc400480011e8e12b40168d47045238647b98f8708064a0c1628d0d05161c4a02ec38101963ca47708495093e4c2a01dc0cb030a03fa01ad111110100363208f848013003478e812b00123e042a581e5001a3c740048f810a96367c0bb80351c32362c0128097006601540048f81001a3c740958f85045619147c38f73052200ec02f870321c6448c0cb91b51f0500ee13c827d0a863d1a01ac00d1e3a00ec0048f81001a3c740958001006a152c0f140359b1600247c0800d1e3a04ac0d78ec5025e47ec739400982560004004800d1e3a01740f080351efa003478e81af1d8a06cc7c184890012106c0958d8b083e04bc7398ffb020101760068f1d02560794004c009001a3c7401dc12b0002062c7398d8b025e3b140d781e9001a153478e40359b1600240068f1d025600d4739812f1d8a06bc03f40358256062c67b4009825600247628d8b025e39cc241803507020e7c1de83bf0ab23e5c80a40358012362c762812f1ce6120c0068f1d006a06b477b80c303623dec0d98f8300ba00ec0cb8e19013a015420d8f7d083e122404a8f7f07063e141cf8c0b0af24a4497a85e51f0e48b471182970d6232b48728ca3192616242c282ed09b24ce204ac3f31f4100d602e800d1e3a04ac2a68626801301740068f1d0256002449c86d5127d00262508e19001a3c740d7812b00124644739802b1b7e3bdc0bf805d0076121404e841b1efa00e401a8f7f083e43c201ac00d1e3a06bc09591911ce600ac6df8ef702fe048400f801d125e3dec0d182991da600d2004ce1900ba002404a81771ce600ac242841b001a3c7409584a11efa107c8788f7f070607ac0ed4095801a3c740d7812b0b19018e6c58025090a106c1c183811efe3df420f9113209d0176095841b001a3c7402e8ec5035e018c20f807f9f0a0e0405584a10786049c510904080c7018c0bb8e191b1600947b9807f1e8e135c87d910d246101fe03181771c32362c0128f73013a025441986f90e0a01fc02f40958afe447202ec06302ee362c0068f1d025e39cc0c28ef7034201747c2407f84f2445a02ec4831c32362c012841b01363df420f8095081201fc31483a107e2017204dcd8b00663dcc02a822915763e1c7a384d7143502566c58e1908363df420f807f228617341c1858309ce3dfa03fcf731c3215fc7a384d70512287a031c12b1b163dcc70c841b00c618a43158f871f0a08a47be841f00fe3b140978e731172175c1f8857f086501fe0068f1d025600040d781e3085a39cc4b084b50daa049c0ab85d30ba2007486740639f0a00040958d8b001a3c7403184d70afe175c739812f23e23b12031c00d1e3a000409590271f06102c7c28d8b00663dcc70c809d00aa106c031841f04523e1c14881e50a6201fc1eb809b0c0e09e47a383f10afe46c203fc1a503523bdc3888ec480c7009404e92310e021ed421b853103c9017604e919d00c101460ab8ec4807710342058f8712163e0a006c00d1b1500d602a826f06ee09e47c3805f052e432a014d17f1efd00360e186048013032442e40018112000432e80091e3a362c0148177001a04ac09986ed057a39ca006c0351c32362c056800d1f06002478e819f014a3e042998223012a00ec14284d700a61bf4023c74503a100ee01a8e191b1600cc0568f73001a3e0c0048f1d033e02947c0853308160004330865d0cc60254045820304de355c19a8ef71ef6015c8304029806a38646c58223012a00ec3a186fb1f0a00a48418f470afe0a142454029800200d470c8d8b00123c74101802901a60224045812b02661bb473982d704de01a407c403b801a3e0c0048f1d014a073c7c04035801a3e0c0048f1d014a3e04299840b0446025401d84310f621d140e780471ce6002478e8035011205dc0bd805c808f02947c0800d1f06002478e85330816088c04a802b030200ec3258060807700d40528f8107e20fcc9bd8f7e801300347c180010112022c73f8e19007639cc0048739008e09e419b8ef7034a080c137817f017a465a023c0090e0e02240458e7f1c32362c0128035014a3e0404a8b0300c63dfc1f8937a801300ec7398089011639fc70c8d8b001a3e0c00082230f0e1bec440812f1d8a034c0ab80ab090a3df40288e47001100ee0588035001a3e0c00083b51dee069401d81f9008e4adc7a84047800200ec0fc8089011639fc70c80551b1600940588f73014a3e040068f830816088c43886f50df20a3c14887051ef63e1c6aa833504de179413c8b031efd00ee044808b1cfe386402a8d8b004a02c47b980a51f0200347c1840b0446025426b8f4710e21bd413e86f905221c147c38b0300c609fc7bf4035801a000433184d509de00d40bb80010112035c19d816c806b02947c0800d1f06102c0008223012a011c70c805500763c740588d8b1ee600cc012803500a23df403f80ab1d8a0abc83b8ef7066e076402f8f7b205a1c0a157c0250066015439c873b0df61c243898871055e017a0eccd8b0002088c66a8337030a20840978e728157))) (q (ReplayFast.packedGroup 6 0x1be438d80ed017202ec05e8f291d8a3bdc45e81b502523ae43538ab70986021201dc6371f0d00d66c580351e8e002400086290c8a10e431b8f7309ae3e1c05082911a8e1bfc3b0874f0576466470c40358afe4132016cec70bd100ae0128e73005a02ec76280531b1600d40128e73005a02e47c0802b0012026c1f98f7f03ee3b1a01ac0350076362c0128e73005a02ec76280091042014e20f80ad1dc100ee13c8001059200ea016cf81013a0094739802b0012362c0168f7f07e64b1c04d8707083e434c1c088c51f06018481f402d9b163e0404e80251ce600ac02d8009002245fc7be841f061200b441040358c523e0404e80251ce600ac0048d8b00ba220404d86f70e020fc41f987350f6a3dfc008917f1efa102421b8531006a3e0c11c937b1dee135442c80531e3900d604e8409086e002441a84151e3a3b140ab80d1006901767c08d8b0c52027420f805d070223147c28f7f17063e0c96383f30e0e1c2c86987b5086a14c403083c10b8e0e04264895909a101860128e7300121214250911b1d8900ee6c58f4700123dcc26b8aa2805f00042008073070600249509283152e12e425b80e707fe00ea008c485004a39cc004801100ba43242508f831d8a06a466690450dfa22046c5401180223e0400bc3fd005100466c5809d00c63df420480251ce600ac1c18485001232a4027873b0dee1be438087830e0a1ed41d8801101623b1424e8f83005e3c7400b8ef7034a05fc9bb837900c100be0128e73030214cc03f4017890a0e0c7be8063013a00240128e730056013c38087b508121bdc3c183b1002202c476281b5093a3e0c24b803900aa00040a18dbf0186024c00b828b005e3dea061cf7d081200240128e730056027402786f7007201547c38f8501863dec14b802e818700240128e730056027402787010f6a1bec0f591c91ee615e468089511f3e141c4d740b1801232a48228409004a39cc00085970fca43844378f1d1dee3dec7c18f6715aa397414e83f11f0e45547b940638836107a02ed0c91f0601741c183bd251245fc000806320a638d468984d50ac2282c0588f8125de110c72284b5074102c624280251ce60024000840b09423b140f9842b0a66108402f8f1d04663862031d17f090a0fc41fe84011f02386404e840b00be02b4762405f80aa00947398009000202ec0d48a8d199a0a2c3928d510e0a218478e405d9b1643248bf8485004a39cc01380091dee017c1f883fd08023e040568e19013a3b140bf805d00c1017e8bf929120a5014e0128e7302fe02f437b873502aa00040d18ec11ef500d604e80251ce63bdc0bf80bd005600242108d8b1042013c016c6f90e3603aa014c00110e5009601280291f0a120c07f805f230500a60038d8b0a6200247be80291f02107c20480a3090600b41f8869d0862160c3d786fb1f0a420c7a3857f0daa173a016c0a3004a001c2988009000201cc1cd8e19070622047bf870107e642aa014cf7d000e00942a5853d1e3a3e0c2418029027e131c7628489006a2ac2014c025109e386424180070a7a3e0c2a58f1d001222e46f080fb07fa3bdc8508f7f02f6136c4b14025800e15240128e1903163c740c48ef70332015c0bb80070a6200247c080a7039a1d0c3a386fb0f6a00a47be80390812469c6c5841f00a6420c016843705623d1c1438f72805300a46c5402d87e2100415f843080530e040128e1903163c740c48ef70332001c298800902ee3e0405381cd0e8a3e14241853f22860e6c55d805f1fde00b47944025800e05dc2988d8b004a3c740148ef70196018c7c0807f083e405425e8ee080ff025c004888100fe1bf47c187451bb5018e2a480068053009402d8dd4804b362c0128177000e00240c281d71dee00a4762813b0a963e0403180ad01360fc495040ad8942107a014c54b018606846c58097006601540048f81015a1c8c055810d0812101c24280291ef902b67c08d8b004a025c00487030dee4b1c03088811efe0fc420f8383254245fa055c1a100121c8c39a870d218a4b0c145834f05d20cc41b68f7a814b3e1c1488f728137220404b91e280ff029c004802511021be437e87050e8a0184963880b07e20eda02ed21d0fc9001e241800709921a9c7c2400780fe01747be8483090a362c00383a10136052425f813f1e3a3b142cb8f8108821b3c00a80fe8137120c03f80fc80770dfc7c04007890a01fc02e8f7d0906362c0038f811f2a44e4762803520723c7201acd8b0012100c70c83fd1efe00d47c2840f06f6025c37383f100760ee42c1809514ba066c37b83ab0e461e04406810f07b6031406386790aae17fc3fb40958ba2173c32284168077362c04b802507e21e14382806102ee05ec68c8ef6800f121402e8f7d00120f140038f1d0712165c7c18ec50a6604fc4d54007801201747be84851952411405183c5081201fc2418149000e03ec3c6818b0e02220470c400787e201747be84830012391c1d88f7f000e4a0c0278e190df200ec3828ef700c21f940bb90371d8901fe0648ec501963bdc0048095090a1f9439287050906416c1f8881b00ba3df403f90391e3a362c04f85971f02100c9008e1880ff1a0403f40958906206c264869f00ff3e5c2bc8f8480bb120c8c1805d01fe0334812855908ee04147cb405f819e03341c085792082017c7cb405d8906) (q (ReplayFast.packedGroup 6 0x10f414480b70dae0b7c0c6801d1e9a1b3c65b81e51f26356c77e868f0afa472a031c06109d205747f781b3152621e2030c26510f6233c27884ed08d641bc7b0405fa24e101412e909c80bb1a4c5fe405b94de3bf2029c15d01320b5c21d894c80a31a6c41387ed26ba2cf2027c44f1359011e0ae8b18807708bc000400380062a2201ccd631b6500d68d9875680670acc513402b8652397c731802994021a6a012c69b104e49f43b54011930226241068974801f3afc6c181311e250036399937280133e6c800858b1fe5000e2fa85ef150d000600683810002121481f4001804a39cc6c5800d00063dfc00480011f0a08a47c3800f1f02004446284a11f063b1403080bb03521c9479e870505160a447b982c504f20a0c5818e1880233b84006400f9f0a00040078443006a1112007c00d07e2003c8f38ec4801f000400687211c32000c7bf8f8504523e1c209800f00523e0a007cd8b012e00947398027001206a402f8ccd1dee1c940bf90ea801b00440068f1d0236003a008c41f1f0200ac0018f7f00223df4723878d0e020142008c011090a003478e800f035e000c7bf80090002055c0a1805301aa409c0f18ef71f0613d42a584db083e26a2008c485001a3c7400781af00063dfc0128e73001205dc6c58027028600440298ef7006615042a58f831f02107c0d284db01463952019c00d1e3a00040f4401786722ffa007cec51efa000c7bf80251ce600246c58027002e003c0198e46801f005c0128e731b16009c0078ec50176000c7bf8f7d06f6103c01c800d1e3a0164004841f1f0a08ac7c380291f0606a443786e30e4a1cb40f687990f1a0f6c1dc85d50bfe2a3405080971ee638641418f2a805300344438f1c802f362c0078ec500063dfc7be840f001a3c7424284891f0606cc2a08029083e0eb481a91710a5a3e1431484d50d5e08ac00b89191f0e0ebc3ce4029801a3c742a081b3004a39cc01380031efe3df400480291f02028c02786f70f0221ac48c40299efa003478e80031efe00248b8802909aa100c48c8e190f361bec4404029801a3c74000802880671e243c690450e0201dc66640298a8a110a007cec5001e3e041f88028801f0fc40018f7f001a3c741f98e1906fa203c0bb8ef7001e00ae0518d8a801f06840128e7301763df40068f1d00063dfc007872521a61cdc15c81550516136c7c181b31cfd003e20d80251ce602ec0018f7f1efa103c01c800d1e3a0164004886f1f0606cc6c5841f004e013c05586f6801b0024000800d033e003c7c0802b014e14cc70c803307e201cc0bb81cd0e86016c006800f1f0214cc053802b1c32000401983f100e605dc03a84f70386000c0128e7307021144238924b031e00ec762812d004e362a01dc85704c21bc2019c03b0066362a01dc00d001e3e0429980a700063dfc208819f00b2009473980090076060c8d3403b80763b1402391e700b7003c20f86fb001e3e040538051804a39cc004888f1b15011e007800d1f0214cc053819f0012121a01dc28b000200ec7b990d7001e00347c08533014e000c7bf8411033e002421a80470f6100ee006800f1f0214cc05380031efe10440cf805909023e1c0128e73017600340078f810a66029c0cf80091f0a074411487431efa434c43740178c8a18dc052400f801a067c0128e730012003c00b8ec5034e2dc48698743007601e40e5403b801a005c76281a7004a39cc05d80031efe10440cf805900122a3404f8d8a802f003c0018f7f001a10440cf8059004a39cc0048d8b0066009c04f805b1dee06d47c291e7002e3df41bd8051218e2ddc15c84f90f0e0ee42c186a70129005e00b8d8b1f0a016c77b809f0066003c0018f7f001a10440cf80590012479c7be803b075a01745bb91150e2a14c428087990fb224641f884410c5218dc3048f868077016c77b805d00063dfc1bd8d8b1f0a027c019800f001a10440cf805900122ddc15c91150e2e14c43c387990fb60ee448c83dd0a2a0fc42fe803b088101760da80518002014202dcd8b013e0094739800f00063dfc006819f0012136c43f8858802f016c77b8017036a362c0018f7f001a00947398009000200cc013809f009e1bdc0288110802f00340128e7300123b146c58027013e013c37b8723082a005a02dc00d00063dfc0128e7309b6164c6c5401796e21d4c7be400f804a39cc0bb8181109e3862006cf83118a003c20f8f830a7a00040068448801f00240128e731f06362c013809f009e1bdc39a872300063dfc4628f7d081e00e402c800f1d8a02ec0cd810b0e1a016c0dc81bf1dee3dec1a79176801f3e0c00b8c0b118a3df40018f7f081e0dec00480251ce6362c013809f009e1bdc3c183b30cee00e402c8001037a016c0cc800f033a3bdc7bd80d1255a397418a8f872302161479481ed0db602fc060918708b1016e0018f7f081e00e402c80010e1a014614580928057009473981810055005e4628f7d00063dfc0128e73090a127472380171d8900be36984c8802f411c5b84011804a39cc05c80bb00a1000e0128e73001200bc70c801122fe3df400b8f81005602740c0817f1e3a3bdc6c5841f00061bdc0298ec5082a07c47c1405381a2055a017c001080200bc4398f80805f0004200807500e60e0c1cd87e308e200947398d8b004e05dc017917f1efa00241e280a3009e) (ReplayFast.packedGroup 6 0x2d41ce84b5097201bc00c8b170091031625c84b5016a0e74037929f162e29e469740b5896e12d403e8084812f12dc04c84b9065a12d46df83930702025c0ca8a79226e06b41ba80b5032e387205ac4b91b7e12d425b832d01320e4c1cb8097032a06b489b83870702007c01081630a56046c63d8c7327ae1fac60c8c890fea0fb47888cea812f061c32789a280cb12dc25c800d065a12d403e86d9002a025c1ce83830702077c1328065016318d413b8e1c812f01f425b84b50db2005425c800d065a02c4037929f14f206b4871826506ea4aec20289cb1c3a20ac9448aac80fb1b4405a84b9018e01f41418b1680fb02d403e800d012e031407a86b4818f02d425c86d100fa003404b80c501f2098c79480f51b2a3c3420e8b471f6a031a07cc0f900fa003404b810f1eb6035c13182e081f302d4343845d1bba05748dd40b59a5a025e132807d8d9a01f204accf3045e2f3203ec00d01321a1c006845d1b3a12e403e890d0caa07540fd817c80fb367436784b90da20034196807d1b3e02541fd83eb012e120c6ca8292812b01bc202839307dd01f66ce86cf0da201f470b844080fb367436784b90da2003470b83fb07d60cb44e28fd0809307dc144403d95023672006c68f001a11740fd80f30441003625c8147012a03cc347845d007a4ad4229839d1bba003201ec28308ba03e40ba8147012a12d407984b700921a3c14c935f256a4a9401e80ab0db23b341b187c713ee0474708403d8d1e0a64952882302b201f42da832f016a0b343238277132206a4935811f007906a618981eb0c9d02d616180b50db209dc7cf407d8b76128403e41598b5216ac69881590db20b548178ecd1e862e5c0b74175828e02549af859b08ba208c07c80491fda0566347811d0616005c190414781e60254024868f08ba051c1c9935f261615aa0a3c0f3012a0124347872b26bd03e607c80f3096e0254024868f08ba12d49af814702b207fc794856b01ea410c0ba91930d821b620bac68f08ba02549af804901e607fc2b585b50b363ca425a84b7090a0cbc0f2800d0c8e06ba0acc09526be03e425b832f1ad5051e04a935f01f2051c03ec07d1ad5051e04a935f0ac64c4207cc0950d1e117408e918126163ca2079c4b901e61a3c04a845d0c72185408e82fa8143039c07c40979e86025c7e84095896e025416c82db1e520bec25a838109720e4c16b866100921a3c19780a10d9e06a40a3931118f6456c4c5409585b20b6c0ac8f2905f646fc25a838109720e4c16b866100921a3c34989e3065e01a40508095182205d40d4c5cf0c6a2dba0bac381072609dc5a48f1f090614844fd40a18882174c13b8f9f035205d204ac2d905b63ca417d91bf0d260e04763804905d2121413c862907c24c442e7897d00023d7c6d88fcd1fa6291405082951fc2025413b415985b20b6c16b81590906065425b804912ca081c17d82d7133e0b5c5028e7513d506a642a873d0b6d05d62e588c282b312d46b484b902b20b5c0248381026207a4045898e82b312e4079c4b7065d01b674681908093120c02440658c761102024c4b500920b6c16c845d00da3ca476383810972097c0798b9700ca043420e8faf1e19043616d82d7046e3ebc0ba40f380920b6416d806d1e520e0425b84b90cc23b1c2f48393096a0b5c4f181e51426238c07989e3127a0fe4356899e81e718fc5c6406d80920b6416d82fb0441012613284b7097201b425a935f0ace15a4415868f021e02c4024810d06163ca2024c45d00de4a7c024815921c6179c20240b18c22212436c40a181420a34825824e80db4d7c6f380f3105612dc058400d896e007c25c84b503ca21b408e82db08ba1a3c058832f035229fc449926b1aca00342cd806d13c6238c79a406d837e21b403640b1823a0b6c00e868f0162464a0d7cfd91b623b6479a85971f99052e0a58cf6835311a416d85b51125052e00f801d123e206c0a5846905b600740d4406d851201b474041a98c722b020d3cdd30afa1cba0d2cfe524d506860ae8d2c8337022c2244199842615d20cbcedb1559062e34689f4830b08bc5de4183868a2cda0c0cb5719e105fe1ca91be82f7498c1b781f482e70d1c4af4171930a084c4b8416d87c6417c93040e383fa038c07289d082af15e47cb415588522bc20a4c66d0d2a20bc3f38825202649a47738b870a020bf4301860108fe14d20a1cb25032902ae05583e880a701ac0294115822a1ba209dc66d110504c60d88226825f1594818406b80d62b6a096c01d2201046e34583328223196c3bd410f8ab6261a086c17102e5042e476888a820b156445e8a6910760b5c45f40fb9c022cda076c557265503ae37787a70fe215bc2a88a06819f170c3a540cd8dd24362064c2530001031e34391d9018b44f470240c385662962060c54b1b3d02fe4bf8970817b0e5458d40bb8bea3bc2058c32f063902b62f78b748157017c1f740a58bea218c3ee862c81471ab4797409f8ede40fa04ec45f24cd026e8398098812f26d44e64095a4263ea203fc2d70e5101e64298f5c80c31a3c030407798f629d41d68a5a80bf1b5c02f831f1d3101d64518a85161608345c54073827e10b2008c2150021018618c84c1065d017e030805f224e01b4031c25d0125018603083df1c210186031806107be13a400e82df1e9a06347408a9300da))))) (q (q (q (ReplayFast.packedGroup 6 0x2d473d80b5038a3a644a6910e838b1b5c59f869b104a404c41387cb166a071459940b58d36209c3dc86d1016a182c36b8b3f104a404c3e581cb16b2441c5b541cb838a41745ad41c58a123bcc5bd896f200d02d62ac80b50d1a07140dfc1dd04361564368868d0d3620b43778d0505b6077410d86d7167e34b40df8107141a2b120dfcb3d1bf238740a28b2e816b156434680b5037e057469681c585ae3d840108d04837f02d4029ce9900a6443a05ac6d1016a36445a140b58da21a6c41387b90c161b5c59f85590d1a1a6c41290131e3608c459e85eb24c627d41218241016a29c434d882520263c6c59e8a2f04dd02d60ae826f05ae02d20decacf04ca2f620d7c693005506b63be8186829309e401986d1166e1a6c41686ef0c6610a4787405580aa05220d4c0550f6d065e02a834a83130154389418780aa1c520c1c0550dc9030e02a909a813f0b5c7328eb50ab21a340618581274640f404f40c39e1e1a3416382d706320d342ac8e651d6a15fc26b80c309523b82061ca55058e405c0618fa31b360f1442840c3990e030c56f40b78d1a0b5c0c185d31cc6166c4bb82d70d1a19942d082411e52036458981dd030e0b1c12082d71d6e498c1fe840120e61a8405b418785ae3ad41b18f2305ae36ec36884a70792498c11c833c8307353409c417d89a20034269417584ce29a20acc8f90c3e18949778ad6829b1abc0a0414780960f3409a878e82831b3462f413d864204ee09e81410329043e368807881f32ba456840f584020f9a077c68b274503ae9428d8481c70d6c4638c7a818f05342a681e480b3098472640579d6a1564344861d048636dc25286ca80ab22dc44f80eb01c623fc02c80ef104e1ffc02a89050bba04ec47d405581de209c3ff87cb01ea038c47f805500ae016406382d704ca38ec47d8cc104c223ac91e88f709c623cc4728e4d1d6903d645b889f00aa043c04c40e381f2038c47980f5116d038e10380e310fa01540ee88b702ba224410688ac81f303e447d814711e60154071835910f9051e9699285247904ee45b810f867e099446a40f9916e0cfc46a8265113d03d6109889081df1a6c02ac05501d721f4071c347116d015648086d500a902d6332833d07220364237408181ca30d202ac055113e22da02ac0c701c6020405a86cd0da601541328d5280ab057402c8055080a2fd4132826104ba005c3118e371c8640ac72086b112ae253c70f923c816b038c040805900aa03ac5fa833904ca056c71b86d30d9a015402c8b2b0a56390c72086b1016a2572075c0e304ca0faa071c081018e058c13280eb0d9a038a075c16317ea03ac93a816317ea064412e8dc71c060fa2075c1630d9a05741ef839f01c712dc0c884570366234a040c6cd0da6020205ac05700b2252449d891b016a48fc25b87a111ce2492040c8ef11fe01bc04080c791aa0cfc45b408184ca237c47d8081120903168c08b62816b015c02c805512ba24ec49992392486442a058c0e312e1020602c805524be48e203cc09900f202c401882651c3a0204210869b104e1e5c1fa83cf016a2ae2040c03118c615b43498099016201345408067007a02848d7901104ca2f1434b88270fda15bc2a88081267902c60138ad300f2009c02682cf0cde02c43bf8ac8816313dc54080990162031470e8ae315d5031634b8827105a20bc3f687970f261f9c1e38e7a816315b47cf86cf0d3620b40758b1880f3009c0338acb0132099470e8693009a019c2b6803d013201e48d790111d8e379c2f485eb183e3b9c2a980b0816b013404c869307c21b7c36c40b1985e185c61340a188c6118435a407980ce308a026c0670132013469f8c1d174e3024337842100621a6461c8827105a1e5c07583f51be230f2026cd3f1869010e843882f0fce140475688250f863b9c41c82970cd2123c09d8f090de60e946874027804e02844554027914a010c05882790d2601c401384b9009a159c4878ea3065a120c1a280791b2a406c4c2404d816209e40388027009a15b41ce4079a10e20bc3f38345166e49fc59a404d80ce006400e8b94804f0284058827900e202d4349834516da20e41a68027009a0cf416b806717220cb2026c27901620d1459b80a100e202d410b402784f202c41a28b37014201c405a8b6d0a4e11c41a4905904da03dc0958daf1d1e20e41a68231068a19a413c856d004e03bc38f86fd018a3ccc10f804d041e01e2062c1c321dd02d622f890f1dba020a058c0a104f239ec6a2876a81430d1402181830d3620bc3f3882d0dde1abc1a482790c1e22dc45985d501422cbc3678b3f060e0d2c4588bc922ba0a447ea81c5039209ec38a8e6b0d65028613c910f00ce0d8c51e8024812f18b43f98534808709e474c404180860104522403d801a00f4016c00d08ba12e40168483096a064c03780970d16365420e84b3016a0e041ce4097812e120c016819300de12e425a84b7001a02646ca8f0d083a2d1c05a839d07023a9419e8d98812f00b4241819300de12e425a84b700fa00340879025065a02d436c8f0d0fc63c7c13280b10bd100b625b802c80cb02646cc402d896a00b403e86d8805b019407a84b9001a025c80186d30c7a190c05080991bce098c01640a1864a295c1408e20812f01940c4828901ea012479486d3097202848df4065801a01f40328097018a) (q (ReplayFast.packedGroup 6 0x26c83980af0afa0a2204dc09901c502268ad808906c2026c071c24d01c5001e2bf8006816b02d451340ab80be02ac43d8391031a4cd40e0414982ea295a01cc9311b39001e0a481a104ca05742e485c30dae0e541cc8edd0d9e072c07f8d192622001c0a581be800f02641938b6718f6001c45a90251b8a00e41288a56839705241cc85c90dae134c36b814902ba06840e583951dba075402f85c903ae36940a781bf064e098459041d78dae05240ae81a103960e5476e81d50b920cf4130825d03ae0c9c0e9814e83af2c840df41d59fc635440f3907d10c9072e16190fe834306840a441bf873213220bacc7b045e2eda0a4c5c903ba0b946ce40bb84c2156416b872f037d029605280bb18721dac0e88c3f03aa05242ac81bf03ba2cc410d833f17ae0b5c0ba4149829230f40ea8c1d014a074461f869b105a1bbc41387ff0ed630dc69181d7186a0c1c598833f17ae072c1328c41187638ec4b3922e83af2cc40a48c3d014a074461f869b105a1bbc17488e1067e35743688c4103963bc4316837104620a3c054840b035606b20e5c76b029230f42f781ca83ab1dac0ea81d7186d075659881d1187e1a6c41387ed0ed60cfc5eb935d0395074635586cd0daa02ec61c80a5188235740e882410ed605245988c3d1492302461a842903aa30dc10987510395075605282d70ed602ec61c8149187a1564132872f187602b461841d18daa029405d8c390d1a22641a682d718121dac0a48c3d186a1ddc6188ea903a230dc2e2810483a330244ca8149187a10a45988147149102ee3b58149187a02ec2f681d4817735743b581d118820764974883f10821fa43778265187602ec61f81d1188219c40a48583187a17542ab861f0b1e37041d1841b181228e4356847483b3099461d81db051e07620edc149187a07443ef8c4083b302941748331029230f40e88c4104ca30ec2ab85db0ffa21046c681ab06ae1df43ff881111c218b40c3c0a90816061a05dc1d1188202941748149187a238434d8371105a1bbc6ae83310176076456640bb9b6a06ac05d8eef051e0ad420581ad835a0d5a0e8c6cd187e19ac3668c3f029230f42c381d11662052461e833f17ae07661328cc1187502960e28c3f0daa052461e81c5187e2e9c0e78c390cf2302461a84291aba029461881db09ee2b840ef40a59812052461e8c350852076461b81c5187e073c61c80a503bd076e6918c09029230f461a8429038a30fc0e78c3925aa30cc0ed81df8d9a31020edc4fb213d07665d381cf187219e46048149187a076460e842303b631043b88ae10ae613dc0ef8c3502aa13ec6188c3325aa348a0efc1cf18722e9c0ef822f1491077e0ec8c1d039e30e46048149187a076c620851d10261fa45d386790bea071461f820b097630c20edc1c51b9d07663b581d782ba348a0e8ce771599073e0e781c5187d073e3b581cf186e1b5461a86cd188207440eacae5187507465d386751812052461e84290aaa2c042f78b851b2613dc2808c33079e484461841cf8d9a30240a48c3d0daa30d421485c5174e310433a81cf1876334c2338b8509ee14042b98c331862041496a8b26839f171433f81cd022a4e8c8d98b31068a2b340ae826513fa0d0c5eb41cd8ab212420e2c099038a2cc20e5c26518750526367876b0dae310461a814909ee13ec6198b31067e2f5c6f28d2082931b4c61f8c41029208c457289ec82931b3c5988149187607166ae82651cad05266ae876b18822cc40e28c370aaa1b4c0a48d3b187d07162ea85c3020a1b4c61f8057013105261098a48816b456458a407794ee2a3c53a8a6500ee24dc5414057816a0d1402b409f8ede353423740578292156434682d70cca071402c8149038a2be458281cb00ae07342ac8af90d1a0b5c33284630d262c7c09c809e839b072c5828149038a2be402b8e0c83970e640e2405785ae04441b18057248107163468149037e156416b866508961a6c41387b908e62b320dfc68d0ab2052416b82611a0a02d40df85170da2057416b866508961a6c41387b905ea03649c5834d038a283c41c85091af107162398a14837f1a345198149816a052434d88270f720cfc6ae905d17b1052688781bf15f102d605a8399038a2cfc0a48b2d165e108c6b38a26829305245a18a9903962cf41aa80b4839702d40e28b3f15f21a6c41686ef037e2a740a28a9a838b05242ac80b515f21a3436b85c3166e0e5c86c89e516fe149c7ee82ff21ed05260a486cf167d052605a8af902922a640dfc21b219d062e0d0910e816b02d428b41118c2e156416b836302223ad205bcb370d361a4c69681771166291c09584cc816b1564346869b105a1bbc41387b90d261b5c36880b5069a2cfc0e281cb0ca206fc0c58303016d06fe34d88270f721b5c36880b5069a07340e58825202609940df860b1b22422a0e5c1cb167d073636b86d1016a2cfc1a681cd02ba073c59e8d59141d073e0ae8a70839b1b4405a834d0dae07140e68b3f0ab21a3434d882d0dde073c328818b8316405c2f58a351b122aaa0e7cb3f1eda2cf20e6c0b506061b5c0e286930ab21a340e680b7816e24520e6c30306261a4c0ae84af0399071605a85590d1a1a4c2c081c510d205fc0ae8eed095e0c4c18181cd899e15340a741c5838a02d20e5cb3d1ab2182a0e2c68d21b20c348fc40b58da2) (ReplayFast.packedGroup 6 0x3ac07a85c50d9a019419184bf22f213fc7ee406581ea02dc804806501fa353405b90090d0617143698a45058e394c09c8f5081fb02dc80480f50ab20194265811701fa264436685c501d6086c39781a70cc646cc05c906b021a0c4440b818f0025019605b80f50b8a1a0c265806505fe374c05c40658ab20194120872e81d702dc36680b701d603d409e82f31d12221470e40eb982229145968c1b1e1e3874132817701d6305207ac0f51c2505a62ac867f072e0f4415440f5827a02dc33f8b2d02d2073c07a8c110b8a15641cb833f17a60f4400c855f21b103d670e813d02d2073c5d18b2d05a6046460d8675181e02dc3698c1701ea305403885550bde00b4605850122524d5441e83cf103a3ce42f84169965a2e8c08c8c1b1c3a05a46088eab02ea20040bbc0b70da6099460b84ab182905d675581750f461fbc694935282eb15547cc416f874e30520b4ce1d08e22cb408c8c1b1d5602dc3698c1702ba0994557814882cb34a4608413d9826042e709811b020a042c09e8c14821702dc36a810a8297200422787ee829330546068c0f0ed2301a085c11b0882305c08580b7023204142c1811b06a6187c7ed86a9200104f660b813d1e1e05741d38c10827b046460d411b8da602da08cc6cd016d042e6038425181d02de05b81059c3a03d61328f0e816f306405b869b104e1fb49ae8c14816f30547098e1d183202dc07a8c1101321a6c41686ef02220414085411182ba077410d8089013e157400c410b983202dc07a8c11002e305c653815d19221094489862d06a6042c6058057128242bc83191351819042e0bb802d0d36134c0958a46820b306405b80f51822005c60b815d210e17bc413882d04621ffc37784f71e1637941ae8c8d203e327207ace291bd902de5968c1118323aac04c8e1318321a6c4129013182a1b5c60b815d0da2077410d8c1b1c3a19a49468f9d05ae0d346098b6304ce015a04dc5ef013502d607b90da813f02243448af904363934554409b9002240a01cc26500710226002809b1412027c368809b0c1e001406d809b01320224696836305ae3b34988826100fe05ac297409f800a407204dc0051a5a00145174097a22e0172044c00514fa022400286d10132183c05d8d2c8113001480e80051a7e348a002c0970d9e001451680db01321a4c0158a250d2600ac04c855b222e09b44bb8d6d0111013688b81dc800b1b4404b804d2262001404b80db0da2443c04c855b02ba077410d8ac51a0a1af428f82e124c608e47cb90ba800b026c04b8099221e05741318005048a042c349832700021b443678177038a00dc0ee8207013e03ec05a866f0d3220bc3f3882d0dde209c3b182d305ce2f943e680e5032d027e58a833f1735026e3688097009a44c2002c0970132036c045861b04be026c2ad926304d209d407a8aed1f2e11a433280d7000a064a04dc0970132097c0d740978d9e026c349809704ca00ac04d86d11d7638ec1328ecd05ae0d8c34980db0ab6355c47e81dd02224c1c030809e812f025c0c58148812f1f3436880b701f6026c06d869b105e1f9c41686ef17ca1094458915d012e13dc0e1836906d64b740fb8285158a2d7a05bc1dd0291026e36780a501361d340ae81dd0436041409581770da204f471d89111e822f943e6814b016e04643ca851f023504f604d874d02ba04140958177027a1b4407d87cd02962cd459e8ab3165904f61b1813c82971a6c19f882f0fce20b437780fb17ca1f344688196827b026c3a6815d03ba086c08286d101b60b5c05d89b31d760a14123813c81371b4436781491c760d8c34d882f0fce20b437788271f3e026c0a58c3d0f721fb4883935d19d1052e06d927d029630d204dc6d10d9e05247cf8e3b06c61a6c41787e7105a1bbc41380db013631c40a5c429012d041636881050c1d05266ae8d3f2261041634986d102f9036e368867d1a6d03663fd8a44801331ec1fd84410ba20022065c57b095d031e337866b13e62c7205cd1b301dd026e6718ab51869022680185d10d0a2d2a032c55910b500e600b8064805f34b400bc0170296001c0829310802f1b5c3678017005e149c02f86d70a4e0274483905e805f001c36980170d9e126407780150071005e00388bd002e00bc16b872f0afa005c0178007117a0b5c3978559001a1b3c57b815d0da600e2017c017000e22f40178105049101de0e98eea805f001c00b81050da60c9c00080990291005e36780070dae026c2c0814b002e436433f868d1dc20c9c04c85830b7617ac14080011f523f347a88db1108a2a0c54a8b7514e9005e04d86cf0dae005c03b802f000e16047698edd06a20364348866480ef005c00383c110f61b3c45e86d7011209741ba402f872e00ba00bc09b10f61b5c03b8017072e0e1474f84c8802f001c2c0835106be0d8416b88bd050a005c57d905b1c9a472424180da80ef001c04d814b0b0221ec36788bd0dae09e49c586d3002a0974140828501c6369403f83170cce05a41a880cb02ca2bec05c832f0256038c82d8471018e217c03b88d90d2d05a600f817f128a05ba0a5d3112006001c45e86d7219e00ba071ce3f091902260b486d30111026e32c855d01362e7c2ac865f04ba0c0407186d31b39038e04c8f6100fd026e33085590cb2197c43d86cf000e1b5c8ad8b0f0da613b40448a930c92))) (q (ReplayFast.packedGroup 6 0xe604c8039000a002c0ee8af91502057428c876a8073002c2ad8af9011249140ee8a8102ba001c03583e30c26080c01c844b08ca250434b882724f20d0201cc70f23ba298a003c09900160344044869301c6031c0038039019e0c9c1b790251f863f3405e88490945031e00580d101de170c3498089002a031c34a88270f7203d40029107164d03d600580e30d260344044801500be15c2077ca250015038e005869301a202240ee839b0ede005453840d180160344067809881a3002c068911704e50346005869301ce00e4696400b819a01e454080d10da2038c1048df90d2601940668a8101a201e407184c30da208241b7832d209a3f0c6d8800b00962c22071c0cd00ce0e8206bc6690cde2ee2068c00501a2022405291070f7e20bc843900d1771034654080d101ee1932068c0cd00f2130c066800500f212d454080990d260cb40688fc50a9a0994327875481a301e425a8f3b0d2a20943e1810f05ee01e425a82ef059e1f2473d40cd8132397c1329130815322c48ae80a9033e030a05ec55b00ca409413b902324c618ec36e4023800a02f4011409d9a061b5c4a980e302d63b740c68b67218614b2011c20501de027406880d7019a156c7638023020e13cc36e81b9002a0bc4810826506761aec48b40d7840a26c2068c0ef204a019407a80ef013a035c27780d10ab613b49228a0b003a038c00f80cd262203e4950898d1edd03e6077809d01ae13b4277801d01c6033407c86d903ea2e040bd40f981de007404e80d709da156c071924509de282c98880d1131a0c5a06bd2451a9a409407780d700ca03d636786d1088209da06bc0ef20b60074856809d01ae03d46769025024503d6132855b03ea2634425836e81af156c93184f30d7a1b1c06b816705e21aec84640ef8ab649141ca83e315e60a940fb8d031e5217e4930812d02d61af4465861314321b7205ed245000a289445e8d0301f20e541f18af31eee02f493089ef212e33fc09680f52232400c4ce80ef20bd03e6512855b117a340c92280f9003e042c46284ed09de0ef4505410b944a22f468180f9003e27bc3a5810b024709dc032410b8a92110207cc0651e523b1c0118381212e33b413b40f58bca47fc06b84f281d725c45a786e0819b1b3436986d500ca033481280eb04ed033636692450cfe03e407a83e525022bd425b80cd039903e636680f5013a1b4c276905f096e009a07ac67f0da649141f1812315e60bcc67f80bd022a422423688c524c103ae2ad844102b22bca013c065088246cc13b4005800a315c0138bab01ea400c01d8a4c800b001407585bf004e03e44cc813d00ca1b4c62d8c530852042c25b85590cfe1b4c3558b551b2a0a4c6cf864e821703ac00280650da6316c09e8c53085203e44cc8027175616fc62184cb02120e6422086ab1f8a3b5207cc005028e001425f8065000a1b4c62d8c4301f2055462b40f981f203ac00280270b7e2cd41a28ad102ba00d207cc4c5000903ae075800500ca042c62d8429028d03ae002816518aa00140a68c5f0cae31643148a4d166a084c19f80eb1ef1009e01380f58d560012013c005028e03d44cc8a4d166a00140a0802718aa06640ba4027804e317c07a8999149a03e462b8b35000a1b4c62d80650b7e0d14568815d184214743c88fc88283293403280f51332012c00281410a621abc77d85271b5d03d600286d518a603e462b86d301ea316a0aac155028103d60328005097e1b3407a8c4281f3001407c8c550b8a05bc36a86cd0646314c62f84bf22f23bec7ee416f800a05bc0e880f918aa019452685590b8a2cd43418999009603945aa8d4082df001407c8c550da6316c0328a4d0b8a0e6436a84c50882249c4cc804b1ba103e60028165000a03e40a3c6d518a503e60328005085205bc62180f903a213145268b3500ca051c4cc416f949a00140b78175896e07420b7c065000a053462f8b3504261d4462c86291a3e0cfc075c0eb04ca2f6a0b2c6d318b505261cb8d68827b1b54002410b8da60012013c6af028200160138c5f0d9e0012013cb070e62001456880270baa005c085411b80de097416b8bf315f601240ad8361225d042e62a8027026e3172013c5bf0216317435780050dae0054568802718a902d6037825f016a046636b817c8217042c62c41179a7e0292086c265002d00160868c59000a046462d4005800a31742df811702ba0774086809918be15f404f411998ba043404c869b104a404c41686ef05d219a467a8f1b251a3c2c59a833f051e06ac47483570efa061a002c11718ba04342df8119000a00b462a8c592276310a08ccc5b18ba317c086869b1052315404d8c58822f2cd462d811718be30340758c5d1d060d143688afc822f043462d8c5d15fe03ac67a410d9d92042e1328730820b0b5c839833d04d6056c04940fd8846019207ccb93028103d60aa8c5e81d703e462d40a98152072429d40b7873209944f4816b1e81021e16b868900b21992032c0b70daa2cb40858c1301ea02dc0868065010e303c08c80b71836303427d8065096e302c36980ea810f384c70e84b7010d03ae07e8c11182e04640758c1b0ce62d340828c14821b11f403240fd80ca02dc07a868320120e5c57a40eb816e081c804816480cb01947fc8e13020a046c60b8f0f00ca3044075816f029101960858c13016e) (q (ReplayFast.packedGroup 6 0x209480988270f961ee4693833110ee010c00284fb19f244cc4188f07119249fc84584130e76068c14b80a70311010e00d803d02ba21dc8438825202620b437782791a4e017c1328a550352277201ecd27004a14c401e8043000a0c7c4e74043995e009427d803d143a006c69383310a62421c78388390462209c417840d069a17ac14b87cb0fce49fc053819d00860f3c26e84e108b6054c39d8189112e26e443b40438732498c03889d4807b013400d403181121862014c55b00ba25dc02b826d14d1009652786d714aa0f5413c86d11a4e099434d8825202620b4377888d14b206a4529401b94a2002e014803d0d36045c005845f000a009405088270ffe209422e844b003615545b2401ba64e2cf417180070cda1dca005c56d001615dc08b80510086278c012869b104e1fb42b6869304ca00c42b7855100aa019c197808f235e40443f18f290bd20e0414183f71b0e006c51f4067804a00c41328ab9022e0154012800d0d260f8477090b90db2152409140558ada1a4c2e983e10b9d010e34d80f5104d00f60338051022e1a4c012803d008603cc04c869b104e20b441487ed0f960154969809b040e278c6178ecd1c7605440028f6b0bd636ec27b907b183d015602880f31851010e028802500ce010c4f1869b040e209c3f692d304ca30a2021c0511856045c012802d00ce02d402886d707c201e46118007185e309c16b8ee7010617f461188dd000a010c02a40b580a21b3c615408388be020a033c7cd00a3045c01280b500ce014434d88270fda4d7409a8b11020f098407cc3930de102d603380510d36209c09b833f016a251a033c69b104e019c07ac207128d019e033802515ba03d2033c69301f2019c08c802481f3009407c8a710582191c13180f122a503e60128ddd14e102d61098a4080a302d402880f581e634b205ac0510d36209c3f68025016a1b5c6c08adc816b009402880670d36209c34980f50d5e1b6413280b51aba372455a844b000a21240b640b5804a1a4c05a40f5804a0144033869b104e1a4c07a8005156a03e436c80b516d103e659b802500de01442b686cf167e2b7403282211d060ab402440f58d2603d404486cf134903d61f1806f080a1b6431d816081e7099401240ef89da0012072c45700090096012910f0ada002c34d88270fda0394077884d1d45039674c910f0412001436880e481df01e474c910f05de03bc4b5800481df2e6403c910f01ca3b3c5be40e59cf6039484340eb8dae2c62072c0e5221e01e45cc869b05ae13ec41384df0fda37ca072d10f0ada12d4177808d05ae002a06bc0ab023503460688c3701ae1a24130901d05ae460437840d78db2003462386cd00ca31d46308429015903466388009987a002402c80f301ae130c36a832f0ba20f0406840d784c2393416b80d7016e1a0c74f83991bd20c1206bc0d701c715f404340d780b209849888e4d01e6035c2be8e9e81af08fc293861f0ba20f044638c78816f02dc04386d881a3019413b854909a1002602c8a552622002406885d11b0d034626b86ad1b0d002612e839700b2098472680f31afa0f0c00486cd073201941f486d520be492c11f83ed0d522b1a004c0f3072e01641e1829f26220e6452a81dd0ba2002411a86d10e31016616b80591d6900d63698440800f001c3698b33006a311c0688c4b189a292c6c287eb0fea038c2558c5081a30344177403585de00d4068c265215100d685480d7189a03446228c4b05de001c03280351892155c8a685ed1f12204201ac5c5201222f444281690069035e17780d7188e05748a540d79666038c6288007067e0d141a38bd9159e27fc3698c4d074e035a071c6cd000d034636a800796663454599800701a2311c0ae821081a3313c068874916660d14567833f1d262f6406bc2651895034600380d7104e1fb45998c4f01a2311c1a2833f037a4d7462540d187320222003c0d7105a1bbc41380651666313c60f80e300d6001c62880d1188e07742be86cf189a0cfc2118bd90c66021c1e540d1966603445254007989e038c003899701ae20bc3f3882d0f26209c3cb87ed00ca039462383c709863112072c6af189e038c03580d7105a1bbc032801500ae313428e8c4881c72ccc62780a5011231446a28345188e033c56740d78d36313a067cb33189e0cfc5ec810d04ca313462580991f3a015c6244007800e033c6234007800e2ccc19f8bd90256015c6248b330d36209c3ff8693068a2b3c132832f18961ae406b40cf8d26033a003c12b000d033e0678b3281af3c4462840a991620c1c5e48419052202a2067cc4f01ae312c34d88270fda033c96940d7868a2b3c1328e6c81a3084c19f8bd90fda4b4c1a28c4b04ca2b3a067c2131495031e14d8d7c807315242bf8276804701ac052800b007202642bf800b0a32008a003c06b0072081c0038971144e1a6c41381c5017b0394019c2eb1b45001e032800b0072001c04c8693065a00cc02582650ea900ce2bf8db0800f001c58c806b01121a6c416875b0072081c03280a501ae02f41a2898507aa00cc12c40bd95ce2a62035ca81001600e42bf80bd072e01ac00384c3088212e43498065207e0c9c13b40bd817a00e410e81f7007102f6005809900721a4c132832b017a1b44140900306de00b47e2857f1ea2153407540bd805a1342035c3990015) (ReplayFast.packedGroup 6 0x1b3c36b804880bf147c002405d8842019200bc05d0672017c0218265002e1b5c367806680bf3fbc021405d80a6010c02e86d70d9e099419a810d00be019e02483a080bf09940558dfc80bb0a8c0d886d70166079c02e86cf021a42741d08265009101760d886cf24a1016e0218049805a016c037805300be149c43d8bf3009203e202dc053005a00bc01c8007004a019478b800502c6095a02bc89d0009000e0018c7280ab000c63d405380063662028c0031255013e0018c3e809b000c1fd40478006398a021c0031b3900f60018cd88073000c634403380063212018c003197900be0018c2c8057000c664402980062d02012c0031901008e0018bb68037000c64440158006332a006c00314ad002e6e180048013117c00240038012003401180030d260214005400d805e008c016800b02ba003400a4009801200ac6ae401589860f04012400980121a6c41686ef001600bc011815d000600ac0068015165e2ae40148df8802b1a6c413800b004600bc0ae81dd040e00ac00a80bd0ea90056015801b0d36209c3b18023001600bc0ae81dd040e000c14280090c52086c3498a0301ba03c4173844d1bf20b4453680ce801300ac00486d717c90026005802300061a4c0048015167d0026005802b0046000c349833f00120054602400980361a6c413802f001600ac011815d03ba081c07d803301ba02f43aa821b0012156c001804f000a3ee456284f7046214b42f5805a8017002c0159130805f00ac88740038056443c044806b0012008c04486cf005e003434985d10d121b4403e800309a203dc01880a1237500c69888d870506050a017c55b013d00ae004802f0d9e00343498265012e00aa017c00904ca06bc011800d00121a4c1328015012d00a628e8064804734b45178008801b003400580cd00460b5c01740238052008a017c00b001a44c2014c0090ac21a34332800d01421a348e54023835e003600485610036015c3468023001a45849338664801b008c00d8057001a35a41dd84bd004b07740328693065e00e2011c6930012006c02b800d0046430c2b08025005e25dc6e9802913dd00be2bf8022805312f47f2832f0f3d008e3468561005e4912006c0090036015c861868d001a1584011924505f600a4017c1a71ba6090442d40298d1a009c8fc82ff0171008e011857f03b9008e004801b00ae008c1318b20804b16841208218804715fc00d8009001a00a4887401b8d260c9c011400d8012391488b85c3212e0e0c72281f71e521834367825f050219241fe9023013a07d2004c00d0d26006c073800d0012006c017860e801b003470680098012006c0068099004a00c401e8df88063003400486d70d36209c3ff8c83190e3dd463e40258012003473d4009804a002474c4025801234b404c801b0012421c006803d11b10026334801b0dae00940ee8207006202640328043167e2f9400490d5210e209c3dc905d134212f400340438132010c843882d0dde3e740a28c27165e00f43b640438132421c41686ef167a0cfc614851d18ee2f8c01ec059017500c601280eb210e20b4377800300ca00f456c8145159500960018031004a00f63758842804b00c400d815d004a000c8438825202600f478d8e68807b00f404c82e9000a1434285862f19ea22a454c82b705620cfc0d6403da10e20948098669251a18ba018c01b0dae011a012c05300370094006800b18ea19a400d80990d362094809882d0dde0ba4005800318de23c46388cf51e164a3478d82b10356061c3be8357001644aa00dc6d701320034018801b007a010c34d82d7104a404c028804d000a25340b1834d24ca3b0a028c00b18e90136414800b09f602347508aa1009a00b465d83d319b5013666883d31971010e04c82d701ad00c60058aa6801b00c400686d1007b002c63040318da202640448043006200f400680e301f5010e0188e98807b0e644f14031801a0264044869300620b5c1b1833d02be3d040438071163e2dca018c6d101f500363678089001a01f404c803100ae0e640ee80e317ca1a6c41686ef21e600f419f8b2f13ce2cea01ecbe113ce2f52018c089001a026400586cf167200c419f8bde806331bc298847101a10096005901c8037002c898400d8a62183a001c3d50006099469340038036349c00180250a621a4c00b800d00d60164988803115221a241b18111016e01fa018c00d00d61a6c41686ef1a4e006c02c8065002e295400180250a6245345188a8b068e04444ed400d9a4e006c00b8a5504f2000c0128089146a229c1a380310d360574416882f14ce1bbc3f380a9148d000e01280030a0200f4693801b04ca005c52a804300ca10a47748a6b14e6003403540039a4e006c01e8265210e2094809801714aa010c35782311e36000c535805900d5010e01e8d2704ca013400d804303ba081c0129087105e1f9c41686ef007a19a4693801714aa01444508b3d14c243540cb40518cd200948438825202600f4693801b002e29542828043105a1bbc13c8ee51e363c2c9468cf5112a141c217828f0185013600d8043004a421c41686ef007a349c1a38a2904ca005c59e8ee514a9010e0129087104a404c41686ef007a09e46938043068e2224026800500be099452a81a916790136843882f0fce209c3e587b902f1010e00d803d02ba0094843882f0fce)))) (q (q (ReplayFast.packedGroup 6 0xf60258d34801f0894007803d12510136032927d0f1d012629a875900c9011e04b8aee808b020459b40438d9a001201ec07509f6288a01dc09701fa297a01cc6530ecd00d60f281c716b900ce002867f0b8a4362018c24b0492024400e8128805f001444d824520124592014c029137e271a014c509005100b65c48d9f124100367e68f510e3a0032015c6d3000900a627d89ba804b00d400240238daa001200dc0910a5900160028042802f132c40f814e802b028455280991f963bfc26d8fc680170c8c36a868302561b3426284bf0da636c400a8fcd001a026422083f10806002c38e8fa900363d7c00b8dd30afa0564011898b1ea217ca011c139102a019a00dce33003636c2005c3231b6200547e6800d0daa1b4c22084031c660fc4262812b0016005c7af80c71f52006e12a827d11e9005e0bf839e801704bc36986d508821a0c8048d972746374c7d88d4d0486002a00ac4bf1dc1003604e8db080171b4c19186cd0daa2e242208623072a09949288112800712dc02184b7005a014425b8002800b014c001c047002a000c34482d72302000c00a836304c22d8a001c0050672000c083800300de064c7f78015000a1b041b38365002e17540498dc70166380c00592b10809000e00a80050d8200543688015002e00a4367803b001a0224001802f07a600cc01c80a5089e1fe43d287a30f7611e4969400d8076000c00b8029005a015c011803909f2001a002c017002a1b3c12e8261000a0a0c368800d0036009427b802b006202ec03c4031800a0974141801b00da0092015c4f7002e00a401d8003005a008c03c806c8037097413080050502003400a86cf0da200ec00b85d5005219743428687067a015403c801b011a00f2012c25d04c200140068015004a1b2a006c0150076000c00b85550052041c06d802b0d9617ac2ed88010f460032015ce8d1fde057c7279152800b098412e80170baa0054002806f00560124343804d00620114292404d84c23fbc19d80c4808b39bc0228405003e4ac2024c02b002a1b4400b85d5009200c40d9886a806300c40814049802a09847f7833b16c601248c040318da20974018404981f2036a018c6cf17123cda015c26104ba01e419e8fef05be01147b3800a800b097400b8015005200ec0018025005600c401e8079067a198c1688005010e01f41e78093245e01a4400828903261d941039346807b1b3c01e86cb0d0a02ac02a403d800613dc011c555004600bc00382d307a619ec5f540318d9e00b4368922d09ee02ec02f402b8076000c00b85550bb620043d18029001b361400640258076000c00b85550bd6176c3ff8811002a1b3c368803900660c1c017401b802a1b4401d8003002e15542ed88050fa2054403c8039005e442c77c8060802f09940124015802e012425a803d00f2005422a8006802b012400b84b5007a01e40a886d70076000c13280250aaa041c00d88050ffa1f444209019006200545bd802a809300f403c8265004a0974024803b0006155401e807902b6054400b86d7009e018c16e8f65005e0f3c17c8dfc8093113c052403d802e00f4261803b020e404480a80170a9a063a01ec0170076000c01e806f1fde153c20283cf04ca009470f922e807b00ec1d0401b8bb64c9c0534017809a00ec0018265004a00f403c801b0db2005c4b6938b067a0974331865d0cc2021c00283cf1c6a13dc72c922f00aa1ff40118e95108219d4939403d84ca013401e801b0076000c0128059002e012402d83d3005d016e014938b0aaa48bc011814b0149016601986290db100f636c815100b600bc00d803b000609940128555007a1f3c3fe9326807b0f4c92a8e1b1df200f40168c34809b016c36c403b809a00ec0868265004a057402c4063806617bc00d4059805e00cc00d80fd0151013601d810d00f2022436c807f0a8e0644034806280771b44086815d04ca02dc05c803b009a1a2416b8dbb011a015402c91f8811b17ac01285570bb600cc01c8805005e02d43d483d3055a38f491c404d864e0132030c0a5005a001a026c03b009a02f4144404d816e02e4030826502ba023408686d100d2111c049815b009a02860508fd0817b043405b826502ba0234368802525fe00bc1e980331bde00e2030c6d11d7500ee3688ebb0436043405b86d104ca00940ae808d0076156403082d700b21cbc2644061864e00bc01c83d3006610942208fd08077086c02a824700c20c9c006803b0045018634482d706c626cc190806113060a1409d40b9821a13dc3688265004a057405c80bb805e0f4c019804f23ea1f3c01c87a70ff102e63688265072e25b400c40b784ca057403c80890d820cf43318907010d022603c800b8112002c002838f1c2102d605580ed0ffe20440198631007102ae2f68032811301e4044405b84ca25b4367805b04ba02d4055887b05be0b2c8a98e6f1fdd02d6037825d02ba2bec0ad81931fde371c289405b8da60994367805a81533cc440c8f0a80d701ac07740a7805617bc00a40a19fae136c780409f919a112204ec0991fb101961e6806481370e940324099878a0192025c04b00c9025e2148064811f0eb4032408d89aa0faa002c4ef000902262788004810f13cc002408589ea0012041c3e3000901fe28d800480fb148c002407982c60012035c4650009019e16d8b128093) (q (ReplayFast.packedGroup 6 0x1c741208313003a066c5c48373018243340828265015e08740c885a5013a01e400780108033004c0468e390ac200643e28070805b001c015802500aa066c5c48373003a004c00f8e67011a00b42b08536804b0074009800700aa048c012929d005a399473382db192a08b45c080a30d4900b625081bb153d009600e801300aa048c003865f003e12541c58241210a132a00fc0131442125c3cf401d8016004a00dc10103ca1de2006c02b007a0082003c047001a0074003902500b20264001812300d23d641288060801b007400380130056066c5c4871d001a169c00d931109ad0036001801300fa128424b830109ae01a4006401da04a001c00f809900b200b40178133003a004c012840307fa00d424e811f023a01cc018806b1d163a3c836894a806b018c327805f0d7d00c60398194805f007402a8f34805b001c0318970803f01547e6401d80c6004c09890e2800f004c00580068037004c03e801b01421d041b9400b80aa002a00dc013054e4c1c3cf40098e821d52003c02b07820024003856d0b9a048a004c4cb000e15b4009807d07820304220819b0c4a1934201847d0b9a1c748dd83011d22345c847898b032a276a003c00700560024265801b012e109c02c401b8012132c003802b0732009402c805d185500262658007002601f4004855b2622052485f40098056187c054899b149e012c6d9400798da001c4de89c91386023c280897100120f047e540098996004c03e897900364aac0048301237636a49cf8000800f31d46368a51000e3184025808f0a0236bc9558da8802700ac009801f00c602040168b89024200748c8819b1b7e1284001824500aa0034786805a805b004c00f84a10129007e02a8013003e00bc1e0802d010600340188b890252034c021809f255a2d9c5a78fc2806300bc1e08122805f00b400f806d002601d4019802f00863b842dd85bd0ac222ec40d8128805f007c0418013005e04a45c4805916a201b4016806909ae029a017c01f00da00b4019881a805b007c0368013006201d4016859b006a40cc048802e806b4dcc332809101a604a2016c013003e04fc0418035005a3b8409140358026007c018807500da034c06a86650ab2206a018c0310025005600a8084803f004c092801f024e3f1400e8091008601dc6964027800600ac01340218006018c01a4013802600ac0118021149e018c770805520060032010c0230026293c01180130092266a009c023002628dc01580ab1769004e0118013014a000c0368007004202b4084804b1a9d0086036802b004625c401d8a548027004c011802100fe01444b880550056295404b80591712018c003804314b214b42808fdc80a300ac0568063000e19ec02a8051012e016438e819b0115014602180070056321c28080510066045483a808880a311c40288c70815b00ac4d080ab812e016438e819b00aa022e6d88f511f52095444d8f5e80ff00ac03f804914a901fe01580230077025c02c8d9f00aa1afa010c023144e00ec01089850093012c023c0551b61008603180070a02008201dc02b167e00ec4c28063012e001c02c8441008e008201dca2700562cfc04b804b009100860218b428027008c009802b0882016401d90030001004e011802b0042004c52740218046010c0098a55012e016404f819b04960154011871d0182383a009c013004601fc12582490116008422483bf012b0154091407f80fe057402a8e21001a46fc1df407f858e3d4411e84d6807701fc04a803b012e0614661409594aa331c1178bbe80ff017407e809514a9004e015807f0046004c03681e50906193c1268003002e0e4c1e1806d12e200341cc85cc80ff004c036802303ca400c03f84830c9d01fe0368003006601d403f847d237501fe4b880551c4100461128011017e3d3a00bc06d08820dfc02c4013805635dc011801713a600ac05680b1002600f402c871d00fe066c12540a9815231aa03fcf5109ae01fc065403d812e352a009c017004602b40588013015600f40008059012e2c3459b40b180ea156403784af1d2102b601180170026018c06e80ad0066428c01740ad81ba008c00980ab000200f402c8097166e30d407489d8807b008c009802b1b3e053a009c02313a60794009802b006a040401e89851a9234d4015809700b21c7473e9003019102ae01190a30495016e08081e501623a14730401793a6008c015803900c601546d8881b14f603fc7af801704aa3ea2028c21314f63d7a01cc1e50072004e009805a807304040f280511d0a2ca4052847b0f7a1fc40098039130902a60c085f519c900ee01d844100b1029e52a8097149d028e0018ee0800b028c002400b80160012050c96900090276804800481273eb4002408d9d3e0012044cd970009021e6bd80048107131c00240818976001203fc6a3000901f6341800480eb19fc002406f8b8a0012036c4c5000901a62bf8a7a80cb1aac0024063897e0012030d3110001017e80a864d000a1a8c0ab405980b2001202dc591130901663538fd880af012c6d840558d4e0012029c0050daa014a023c501167e025c0238b750a6a02b459d85eb0fc22cf490c87cb00a9014e00180070056014a02ac3cf200e020a029cb37167e025c0568a7d1679013e002804b009e1ab469a4051800a1b544574035854200d2027c04b1a81) (ReplayFast.packedGroup 4 0x5e01583990d7e005a00ac0130072132c04e81a7004d00260078007002a0024006c00f00562e2402c8123001a3b82004c1e5002601f4037859b0072017c23e864f00110056003802b16a2024400781e500260ba418b8e671cca096c0db8fa7002a01bc01c800301ca120c00cc64f005100560158b511ea22154051805a801f003c00e8013000e00ac00a8019005e2e240128311005a158c2ac8a9f00060e7a017c01300fa00bc08f8031007e3b842e040318996004c03e83110962048c23e8270805f004c0128311005a166c2d68122805b004c03e81a51bc50096009807d007e17042508de28033001c007801500aa004c03e831b0b6e3b841dd8f62802b00540038013003a003c015807d219a11240608561015e019c80a8194802b003c00e801300fa009400c8317063237ec049911f05b200b42508ec7002900b6009800f00fa006418c82d9012637ec01f8317003a0164003802b1bc62d4426580332376135c794839301b1006600c8006804b001c009800f004a06d418b80198b420062012c055001e00740038025002601f418b8319007e41446f14025800e00662d981228023004c1b9918f04863254732400f803a001c0158013004a11040cd8b8901820dcc02a802d0482006432f800f010e1254770400f804a001c0158013005a))) (q (ReplayFast.packedGroup 3 0x7c0068011001e0794009807d0002012c6b98b291916084c8dd8d828003132c00f80150026001c0008037001a004400781e50b0601f41748a591d0a014c6b9804123763c4c0f7823b214a175c73080a301be038400281830136275a00ac011001e079402b89a6801b0024003801300fa01bc00693a3094200ca006c00700de1564004801306260c44006802c8023261400781728013003c0f28007002601f41748009002a0c5c7338e651ad60dcc884801119aa0aac03785c1007201ec00184831f4e00640724015800e004c1208055001e0794009800700fa005400b801d1e6a2ca423e817123763d7a00ec1e50d7d) (q (ReplayFast.packedGroup 1 0xc32f84971bc62e2401840038012004c0008311000e09c400a4001801a0044007802b0002000c010810100b6006c027804b008a025c02680a48003) (ReplayFast.packedGroup 0 0x3280430046004c00580090026001c015807d0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41221 : (runProg 6 (evenMask 217) (s41221,get4 s41221 0) p41221).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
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
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h52 h64 h66 h68 h84 h85 h90 h96 h98 h100 h103 h108 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u21 := (R u85 Z1023 85)
  have u94 := (R u30 Z1500 30)
  have u34 := (R u98 Z1712 98)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u69 := (R u85 (R u71 (R u65 Z232 65) 71) 85)
  have good : Claims4 f s41221 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3805,(R Z7848 u52 52),(R u1 Z4 1)⟩,⟨(R u65 Z853 65),(R (R Z4983 u32 32) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u98 Z1957 98),Z5559,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2842,Z6932,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z315 7),Z4086,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u85 Z1103 85),(R Z5175 u84 84),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R u98 Z2171 98),(R (R Z5648 u32 32) u96 96),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u121 Z3047 121),Z7122,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R Z492 u66 66) u90 90),(R (R Z4463 u32 32) u96 96),(R (R Z492 u66 66) u90 90),(R (R Z492 u66 66) u90 90)⟩,⟨Z1370,Z5290,Z1370,Z1370⟩,⟨Z2407,Z5864,Z2407,Z2407⟩,⟨Z3359,(R Z7357 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z663,Z4778,Z663,Z663⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z5397 u90 90),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z6792 u68 68),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3620,(R Z7592 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3840,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R Z914 u66 66) u84 84) u90 90),(R Z5065 u84 84),(R (R (R Z914 u66 66) u84 84) u90 90),(R (R (R Z914 u66 66) u84 84) u90 90)⟩,⟨Z2041,(R (R Z5600 u32 32) u96 96),Z2041,Z2041⟩,⟨(R Z2874 u103 103),(R Z6969 u52 52),(R Z2874 u103 103),(R Z2874 u103 103)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4173 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u85 (R u71 Z1167 71) 85),(R Z5199 u90 90),(R u85 (R u71 Z1167 71) 85),(R u85 (R u71 Z1167 71) 85)⟩,⟨(R u108 Z2224 108),(R Z5684 u100 100),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u128 Z3104 128),Z7158,(R u128 Z3104 128),(R u128 Z3104 128)⟩⟩,⟨⟨Z540,Z4578,Z540,Z540⟩,⟨Z1393,(R Z5324 u90 90),Z1393,Z1393⟩,⟨Z2440,(R Z6726 u68 68),Z2440,Z2440⟩,⟨Z3418,Z7418,Z3418,Z3418⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4835 u32 32) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R u98 (R Z1764 u66 66) 98) u100 100),Z5429,(R (R u98 (R Z1764 u66 66) 98) u100 100),(R (R u98 (R Z1764 u66 66) 98) u100 100)⟩,⟨Z2646,(R Z6836 u68 68),Z2646,Z2646⟩,⟨Z3671,(R Z7688 u28 28),Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z155,Z3884,Z155,Z155⟩,⟨Z958,(R Z5111 u84 84),Z958,Z958⟩,⟨(R (R Z2077 u100 100) u103 103),(R (R Z5616 u32 32) u96 96),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R u128 Z2921 128),Z7024,(R u128 Z2921 128),(R u128 Z2921 128)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4318 u32 32) u96 96),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1212,Z5226,Z1212,Z1212⟩,⟨(R u108 Z2280 108),Z5729,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u128 Z3247 128),Z7208,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨Z578,Z4658,Z578,Z578⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R (R Z5350 u32 32) u90 90) u96 96),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u108 Z2487 108),(R (R Z6746 u52 52) u68 68),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3470,Z7474,Z3470,Z3470⟩⟩,⟨⟨Z754,Z4881,Z754,Z754⟩,⟨(R (R Z1816 u100 100) u103 103),Z5463,(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨Z2665,(R Z6866 u68 68),Z2665,Z2665⟩,⟨Z3715,(R Z7738 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z269,(R Z4002 u100 100),Z269,Z269⟩,⟨(R u85 Z1054 85),(R Z5144 u84 84),(R u85 Z1054 85),(R u85 Z1054 85)⟩,⟨(R u121 Z2117 121),(R (R Z5632 u32 32) u96 96),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2962 121),(R Z7072 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z452,(R (R Z4429 u32 32) u96 96),Z452,Z452⟩,⟨(R Z1282 u90 90),(R Z5247 u100 100),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5816,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3321,Z7262,Z3321,Z3321⟩⟩,⟨⟨Z632,(R Z4739 u100 100),Z632,Z632⟩,⟨Z1591,(R Z5377 u90 90),Z1591,Z1591⟩,⟨(R u121 Z2544 121),(R (R Z6769 u28 28) u68 68),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3550,(R Z7530 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R Z805 u96 96),(R Z4920 u84 84),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1903,(R (R Z5516 u32 32) u96 96),Z1903,Z1903⟩,⟨Z2757,Z6888,Z2757,Z2757⟩,⟨Z3759,(R (R Z7768 u28 28) u52 52),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3823,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z866,(R (R Z4987 u32 32) u96 96),Z866,Z866⟩,⟨(R u7 Z1984 7),(R (R (R Z5588 u32 32) u96 96) u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2850,Z6940,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4125 u84 84) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5184 u84 84),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2207,(R (R Z5652 u32 32) u96 96),Z2207,Z2207⟩,⟨(R u121 Z3057 121),(R Z7130 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z503,(R Z4477 u100 100),Z503,Z503⟩,⟨Z1376,Z5297,Z1376,Z1376⟩,⟨Z2413,Z5871,Z2413,Z2413⟩,⟨Z3376,Z7378,Z3376,Z3376⟩⟩,⟨⟨Z683,(R Z4793 u90 90),Z683,Z683⟩,⟨(R u65 Z1698 65),(R Z5402 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2630,(R Z6807 u68 68),Z2630,Z2630⟩,⟨Z3647,Z7598,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3860,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z919,(R (R Z5077 u84 84) u90 90),Z919,Z919⟩,⟨Z2047,(R (R Z5604 u32 32) u96 96),Z2047,Z2047⟩,⟨Z2878,Z6989,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4201 u32 32) u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1174 71),(R Z5204 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2230,(R Z5698 u100 100),Z2230,Z2230⟩,⟨(R u128 Z3115 128),Z7166,(R u128 Z3115 128),(R u128 Z3115 128)⟩⟩,⟨⟨Z545,Z4602,Z545,Z545⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z5334 u90 90),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R Z2449 u103 103),(R Z6731 u68 68),(R Z2449 u103 103),(R Z2449 u103 103)⟩,⟨Z3427,Z7439,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z723 7),(R Z4841 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1770,(R (R Z5434 u32 32) u96 96),Z1770,Z1770⟩,⟨Z2651,(R (R Z6841 u28 28) u68 68),Z2651,Z2651⟩,⟨Z3677,(R (R Z7695 u28 28) u52 52),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z160,(R Z3903 u84 84),Z160,Z160⟩,⟨(R Z967 u84 84),(R (R (R Z5117 u32 32) u84 84) u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z2081 u100 100) u103 103),(R (R Z5620 u32 32) u96 96),(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨(R Z2927 u118 118),Z7030,(R Z2927 u118 118),(R Z2927 u118 118)⟩⟩,⟨⟨(R u65 Z415 65),Z4334,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1231 u84 84),(R (R (R Z5235 u32 32) u96 96) u100 100),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u108 (R Z2289 u100 100) 108),Z5750,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3257,Z7222,Z3257,Z3257⟩⟩,⟨⟨(R u108 Z585 108),Z4671,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5356 u90 90) u100 100),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u128 (R u108 Z2497 108) 128),(R Z6750 u68 68),(R u128 (R u108 Z2497 108) 128),(R u128 (R u108 Z2497 108) 128)⟩,⟨Z3488,Z7494,Z3488,Z3488⟩⟩,⟨⟨Z776,Z4893,Z776,Z776⟩,⟨(R (R (R Z1842 u34 34) u44 44) u52 52),Z5480,(R (R (R Z1842 u34 34) u44 44) u52 52),(R (R (R Z1842 u34 34) u44 44) u52 52)⟩,⟨Z2703,(R Z6871 u68 68),Z2703,Z2703⟩,⟨Z3733,(R Z7749 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z287,Z4018,Z287,Z287⟩,⟨(R u85 Z1062 85),(R Z5152 u84 84),(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨(R u121 Z2125 121),(R (R Z5636 u32 32) u96 96),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3019 57),Z7084,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z459,(R (R Z4437 u32 32) u96 96),Z459,Z459⟩,⟨Z1341,(R Z5256 u100 100),Z1341,Z1341⟩,⟨Z2336,Z5832,Z2336,Z2336⟩,⟨Z3327,Z7278,Z3327,Z3327⟩⟩,⟨⟨Z641,(R Z4751 u84 84),Z641,Z641⟩,⟨Z1597,(R Z5381 u90 90),Z1597,Z1597⟩,⟨(R u121 Z2551 121),(R (R Z6777 u52 52) u68 68),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3569,Z7549,Z3569,Z3569⟩⟩,⟨⟨(R Z809 u96 96),(R Z4946 u90 90),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R (R Z1920 u69 69) u103 103),(R (R Z5520 u32 32) u96 96),(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨(R (R Z2766 u118 118) u125 125),Z6894,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z3763,Z7788,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3827,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z878,(R Z4992 u100 100),Z878,Z878⟩,⟨(R u7 Z1992 7),(R (R (R Z5592 u32 32) u96 96) u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2855,Z6948,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4139 u32 32) u84 84) u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1139 7),(R Z5189 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2212 u44 44),(R Z5662 u100 100),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3069,(R (R Z7135 u28 28) u52 52),Z3069,Z3069⟩⟩,⟨⟨Z519,(R Z4506 u100 100),Z519,Z519⟩,⟨Z1381,Z5309,Z1381,Z1381⟩,⟨Z2425,(R Z6715 u68 68),Z2425,Z2425⟩,⟨Z3385,Z7400,Z3385,Z3385⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R (R Z4826 u32 32) u96 96) u100 100),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u65 Z1704 65),(R Z5412 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2635 u52 52),(R Z6812 u68 68),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3654,Z7615,Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z88,Z3864,Z88,Z88⟩,⟨Z928,(R (R Z5083 u84 84) u90 90),Z928,Z928⟩,⟨Z2052,(R (R Z5608 u32 32) u96 96),Z2052,Z2052⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z6996 u28 28),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),Z4226,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1189,Z5214,Z1189,Z1189⟩,⟨Z2235,(R Z5704 u100 100),Z2235,Z2235⟩,⟨Z3231,Z7179,Z3231,Z3231⟩⟩,⟨⟨Z551,Z4618,Z551,Z551⟩,⟨Z1447,(R (R (R Z5342 u32 32) u90 90) u96 96),Z1447,Z1447⟩,⟨Z2454,(R Z6735 u68 68),Z2454,Z2454⟩,⟨Z3437,(R Z7448 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u71 Z739 71),Z4852,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1787,(R (R Z5438 u32 32) u96 96),Z1787,Z1787⟩,⟨Z2657,(R (R (R Z6846 u28 28) u52 52) u68 68),Z2657,Z2657⟩,⟨Z3692,Z7713,Z3692,Z3692⟩⟩⟩,⟨⟨⟨Z164,Z3947,Z164,Z164⟩,⟨Z973,(R (R (R Z5121 u32 32) u84 84) u96 96),Z973,Z973⟩,⟨(R u57 Z2091 57),(R (R Z5624 u32 32) u96 96),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2945 57),Z7048,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4369 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1235,(R (R Z5239 u32 32) u96 96),Z1235,Z1235⟩,⟨(R u108 (R Z2293 u100 100) 108),Z5775,(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨(R u128 (R u126 Z3293 126) 128),(R Z7248 u28 28),(R u128 (R u126 Z3293 126) 128),(R u128 (R u126 Z3293 126) 128)⟩⟩,⟨⟨Z599,Z4698,Z599,Z599⟩,⟨Z1566,(R Z5365 u90 90),Z1566,Z1566⟩,⟨Z2507,(R Z6757 u68 68),Z2507,Z2507⟩,⟨Z3501,Z7515,Z3501,Z3501⟩⟩,⟨⟨(R Z783 u32 32),(R (R Z4905 u84 84) u90 90),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1877,Z5500,Z1877,Z1877⟩,⟨(R (R Z2717 u84 84) u100 100),(R (R Z6876 u52 52) u68 68),(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,⟨Z3739,(R Z7754 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4038,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u85 (R Z1072 u69 69) 85),(R Z5160 u84 84),(R u85 (R Z1072 u69 69) 85),(R u85 (R Z1072 u69 69) 85)⟩,⟨Z2136,(R (R Z5640 u32 32) u96 96),Z2136,Z2136⟩,⟨(R u57 Z3029 57),Z7096,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z467,(R (R Z4445 u32 32) u96 96),Z467,Z467⟩,⟨Z1358,Z5265,Z1358,Z1358⟩,⟨(R (R Z2345 u110 110) u125 125),Z5843,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3337,Z7293,Z3337,Z3337⟩⟩,⟨⟨(R Z649 u69 69),(R (R (R Z4755 u32 32) u84 84) u96 96),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R Z1602 u96 96),(R Z5387 u90 90),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6782 u68 68),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3591,(R Z7566 u52 52),Z3591,Z3591⟩⟩,⟨⟨(R u1 Z825 1),Z4959,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1924,Z5534,Z1924,Z1924⟩,⟨Z2828,(R Z6899 u52 52),Z2828,Z2828⟩,⟨Z3780,Z7824,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3831,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z887,Z5018,Z887,Z887⟩,⟨(R u7 Z1997 7),(R (R (R Z5596 u32 32) u96 96) u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2864,(R Z6961 u28 28),Z2864,Z2864⟩⟩,⟨⟨(R u7 Z336 7),(R Z4150 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u85 (R u71 Z1158 71) 85),(R (R (R Z5195 u32 32) u90 90) u96 96),(R u85 (R u71 Z1158 71) 85),(R u85 (R u71 Z1158 71) 85)⟩,⟨(R u108 Z2220 108),(R Z5675 u100 100),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7153,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z529,Z4542,Z529,Z529⟩,⟨Z1389,(R Z5318 u90 90),Z1389,Z1389⟩,⟨Z2430,(R Z6720 u68 68),Z2430,Z2430⟩,⟨Z3412,Z7406,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4830 u32 32) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u98 Z1755 98),(R Z5417 u90 90),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2642,(R Z6817 u68 68),Z2642,Z2642⟩,⟨Z3663,Z7624,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3880,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z940,(R (R (R Z5102 u32 32) u84 84) u96 96),Z940,Z940⟩,⟨Z2070,(R (R Z5612 u32 32) u96 96),Z2070,Z2070⟩,⟨Z2911,Z7004,Z2911,Z2911⟩⟩,⟨⟨Z387,(R (R Z4266 u90 90) u100 100),Z387,Z387⟩,⟨(R Z1203 u32 32),(R (R Z5222 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u108 Z2272 108),Z5711,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7195,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4642,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u85 Z1487 85),(R (R (R Z5346 u32 32) u90 90) u96 96),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z6741 u68 68),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3445,Z7454,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z746 71),Z4865,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1791,(R (R Z5442 u32 32) u96 96),Z1791,Z1791⟩,⟨Z2661,(R Z6853 u68 68),Z2661,Z2661⟩,⟨Z3708,(R Z7725 u52 52),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z3979 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R (R Z5126 u32 32) u84 84) u96 96),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u57 Z2099 57),(R (R Z5628 u32 32) u96 96),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2955 121),Z7061,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4422 u32 32) u96 96) u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1276 121),(R (R Z5243 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2308,Z5800,Z2308,Z2308⟩,⟨(R u128 (R Z3315 u96 96) 128),(R (R Z7255 u28 28) u52 52),(R u128 (R Z3315 u96 96) 128),(R u128 (R Z3315 u96 96) 128)⟩⟩,⟨⟨Z626,Z4722,Z626,Z626⟩,⟨(R Z1577 u32 32),(R Z5373 u90 90),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R u121 Z2535 121),(R (R Z6762 u52 52) u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3508,(R Z7524 u28 28),Z3508,Z3508⟩⟩,⟨⟨Z795,(R Z4914 u84 84),Z795,Z795⟩,⟨Z1893,(R (R Z5512 u32 32) u96 96),Z1893,Z1893⟩,⟨(R (R Z2740 u54 54) u61 61),Z6884,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3754,(R (R Z7761 u28 28) u52 52),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z4069 u32 32) u96 96),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1076,(R Z5171 u84 84),Z1076,Z1076⟩,⟨(R (R (R Z2161 u34 34) u46 46) u58 58),(R (R Z5644 u32 32) u96 96),(R (R (R Z2161 u34 34) u46 46) u58 58),(R (R (R Z2161 u34 34) u46 46) u58 58)⟩,⟨(R u57 Z3033 57),(R Z7105 u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z487 u66 66) u90 90),(R (R Z4453 u32 32) u96 96),(R (R Z487 u66 66) u90 90),(R (R Z487 u66 66) u90 90)⟩,⟨(R Z1364 u28 28),Z5282,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2402,Z5848,Z2402,Z2402⟩,⟨Z3352,Z7325,Z3352,Z3352⟩⟩,⟨⟨Z653,(R Z4766 u84 84),Z653,Z653⟩,⟨Z1659,(R Z5393 u90 90),Z1659,Z1659⟩,⟨(R u98 Z2589 98),(R Z6787 u68 68),(R u98 Z2589 98),(R u98 Z2589 98)⟩,⟨Z3609,(R Z7586 u52 52),Z3609,Z3609⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4979 u32 32) u96 96) u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1949 u34 34) u46 46) u54 54),Z5548,(R (R (R Z1949 u34 34) u46 46) u54 54),(R (R (R Z1949 u34 34) u46 46) u54 54)⟩,⟨Z2833,Z6912,Z2833,Z2833⟩,⟨Z3787,Z7834,Z3787,Z3787⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3806,(R Z7852 u52 52),(R u1 Z5 1)⟩,⟨(R u85 (R u65 Z854 65) 85),(R (R Z4984 u32 32) u96 96),(R u85 (R u65 Z854 65) 85),(R u85 (R u65 Z854 65) 85)⟩,⟨(R u98 Z1963 98),Z5563,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2843,Z6933,Z2843,Z2843⟩⟩,⟨⟨(R u7 Z316 7),Z4094,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u85 Z1105 85),(R Z5176 u84 84),(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨(R u108 (R u98 Z2177 98) 108),(R (R Z5649 u32 32) u96 96),(R u108 (R u98 Z2177 98) 108),(R u108 (R u98 Z2177 98) 108)⟩,⟨(R u121 Z3048 121),Z7123,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z496,(R (R Z4466 u32 32) u96 96),Z496,Z496⟩,⟨Z1372,Z5292,Z1372,Z1372⟩,⟨Z2408,Z5866,Z2408,Z2408⟩,⟨Z3372,(R Z7359 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u30 Z664 30),Z4781,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z5399 u90 90),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2613,(R (R Z6796 u28 28) u68 68),Z2613,Z2613⟩,⟨Z3642,(R Z7594 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3854,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R (R Z915 u66 66) u90 90),(R Z5066 u84 84),(R (R Z915 u66 66) u90 90),(R (R Z915 u66 66) u90 90)⟩,⟨Z2042,(R (R Z5601 u32 32) u96 96),Z2042,Z2042⟩,⟨(R Z2875 u103 103),(R Z6982 u28 28),(R Z2875 u103 103),(R Z2875 u103 103)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4178 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u85 (R u71 Z1169 71) 85),(R Z5200 u90 90),(R u85 (R u71 Z1169 71) 85),(R u85 (R u71 Z1169 71) 85)⟩,⟨(R u108 Z2225 108),(R Z5686 u100 100),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u108 Z3105 108),(R Z7161 u52 52),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z541,Z4582,Z541,Z541⟩,⟨Z1430,(R Z5325 u90 90),Z1430,Z1430⟩,⟨Z2443,(R Z6728 u68 68),Z2443,Z2443⟩,⟨Z3422,(R Z7421 u52 52),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4836 u32 32) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1765,(R (R (R Z5431 u32 32) u96 96) u100 100),Z1765,Z1765⟩,⟨Z2647,(R (R Z6837 u52 52) u68 68),Z2647,Z2647⟩,⟨Z3672,(R Z7690 u28 28),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z156,Z3885,Z156,Z156⟩,⟨Z961,(R Z5112 u84 84),Z961,Z961⟩,⟨(R (R Z2078 u100 100) u103 103),(R (R Z5617 u32 32) u96 96),(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R u128 Z2922 128),Z7026,(R u128 Z2922 128),(R u128 Z2922 128)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4319 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1224,Z5228,Z1224,Z1224⟩,⟨(R u108 Z2281 108),Z5733,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3254,Z7210,Z3254,Z3254⟩⟩,⟨⟨(R u108 Z579 108),Z4662,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R (R Z5351 u32 32) u90 90) u96 96),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u128 Z2488 128),(R Z6747 u68 68),(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3471,Z7480,Z3471,Z3471⟩⟩,⟨⟨Z758,Z4883,Z758,Z758⟩,⟨(R Z1817 u103 103),Z5470,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2693,(R (R Z6867 u52 52) u68 68),Z2693,Z2693⟩,⟨Z3716,(R (R Z7739 u28 28) u52 52),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z270,Z4006,Z270,Z270⟩,⟨(R u85 Z1056 85),(R Z5145 u84 84),(R u85 Z1056 85),(R u85 Z1056 85)⟩,⟨(R u121 Z2119 121),(R (R Z5633 u32 32) u96 96),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2963 121),Z7075,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z453,(R (R Z4430 u32 32) u96 96),Z453,Z453⟩,⟨(R u30 Z1293 30),(R Z5250 u100 100),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5817,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3323,Z7273,Z3323,Z3323⟩⟩,⟨⟨Z635,Z4743,Z635,Z635⟩,⟨Z1592,(R Z5378 u90 90),Z1592,Z1592⟩,⟨(R u121 Z2547 121),(R Z6772 u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3564,Z7532,Z3564,Z3564⟩⟩,⟨⟨Z806,(R (R Z4924 u32 32) u96 96),Z806,Z806⟩,⟨Z1905,(R (R Z5517 u32 32) u96 96),Z1905,Z1905⟩,⟨(R u85 Z2758 85),Z6890,(R u85 Z2758 85),(R u85 Z2758 85)⟩,⟨Z3760,Z7776,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3824,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z871,(R (R Z4988 u32 32) u96 96),Z871,Z871⟩,⟨(R u7 Z1986 7),(R (R (R Z5589 u32 32) u96 96) u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2851,Z6941,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z321 71),(R Z4131 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1129,(R Z5186 u84 84),Z1129,Z1129⟩,⟨Z2208,(R Z5655 u100 100),Z2208,Z2208⟩,⟨(R u121 Z3058 121),(R Z7131 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z514,(R Z4478 u100 100),Z514,Z514⟩,⟨Z1377,Z5302,Z1377,Z1377⟩,⟨Z2415,Z5872,Z2415,Z2415⟩,⟨Z3380,Z7380,Z3380,Z3380⟩⟩,⟨⟨Z689,(R Z4796 u90 90),Z689,Z689⟩,⟨(R u65 Z1700 65),(R Z5407 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2632,(R (R Z6808 u28 28) u68 68),Z2632,Z2632⟩,⟨Z3649,(R Z7603 u52 52),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3861,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z921,(R (R Z5078 u84 84) u90 90),Z921,Z921⟩,⟨Z2048,(R (R Z5605 u32 32) u96 96),Z2048,Z2048⟩,⟨Z2888,(R Z6990 u52 52),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4202 u32 32) u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1175 71),(R Z5207 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2232,(R Z5699 u100 100),Z2232,Z2232⟩,⟨(R u128 (R u108 Z3116 108) 128),(R Z7170 u52 52),(R u128 (R u108 Z3116 108) 128),(R u128 (R u108 Z3116 108) 128)⟩⟩,⟨⟨Z546,Z4606,Z546,Z546⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5336 u90 90),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R Z2451 u103 103),(R Z6732 u68 68),(R Z2451 u103 103),(R Z2451 u103 103)⟩,⟨Z3428,(R Z7442 u52 52),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z725 7),(R Z4842 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1771,(R (R Z5435 u32 32) u96 96),Z1771,Z1771⟩,⟨Z2652,(R (R Z6842 u28 28) u68 68),Z2652,Z2652⟩,⟨Z3689,(R Z7696 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z161,(R (R Z3923 u32 32) u96 96),Z161,Z161⟩,⟨(R Z968 u84 84),(R (R (R Z5118 u32 32) u84 84) u96 96),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2083,(R (R Z5621 u32 32) u96 96),Z2083,Z2083⟩,⟨(R u57 Z2939 57),(R Z7034 u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4342,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1232 u96 96),(R (R Z5236 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u108 (R Z2290 u100 100) 108),Z5752,(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,⟨(R Z3263 u125 125),(R Z7225 u52 52),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u108 Z588 108),Z4674,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R (R u30 Z1521 30) u32 32),(R (R Z5360 u90 90) u100 100),(R (R u30 Z1521 30) u32 32),(R (R u30 Z1521 30) u32 32)⟩,⟨(R u108 Z2498 108),(R Z6751 u68 68),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3489,Z7496,Z3489,Z3489⟩⟩,⟨⟨(R Z779 u32 32),Z4896,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R (R Z1843 u44 44) u52 52),Z5485,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R Z2713 u100 100),(R (R Z6872 u52 52) u68 68),(R Z2713 u100 100),(R Z2713 u100 100)⟩,⟨Z3735,(R Z7751 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z288,Z4022,Z288,Z288⟩,⟨(R u85 Z1064 85),(R Z5153 u84 84),(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨(R u121 Z2126 121),(R (R Z5637 u32 32) u96 96),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3020 57),(R Z7085 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z461,(R (R Z4439 u32 32) u96 96),Z461,Z461⟩,⟨Z1352,(R Z5257 u100 100),Z1352,Z1352⟩,⟨Z2339,Z5833,Z2339,Z2339⟩,⟨Z3328,Z7284,Z3328,Z3328⟩⟩,⟨⟨Z644,(R (R Z4752 u84 84) u90 90),Z644,Z644⟩,⟨Z1598,(R Z5382 u90 90),Z1598,Z1598⟩,⟨Z2556,(R Z6778 u68 68),Z2556,Z2556⟩,⟨Z3570,(R Z7550 u52 52),Z3570,Z3570⟩⟩,⟨⟨(R Z810 u96 96),(R Z4948 u90 90),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R (R Z1921 u69 69) u103 103),(R Z5530 u100 100),(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨Z2825,Z6895,Z2825,Z2825⟩,⟨Z3775,Z7820,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3828,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z879,(R Z5000 u100 100),Z879,Z879⟩,⟨(R u7 Z1993 7),(R (R (R Z5593 u32 32) u96 96) u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2856,(R Z6949 u28 28),Z2856,Z2856⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u103 103),(R (R Z4142 u84 84) u100 100),(R (R u71 (R Z333 u69 69) 71) u103 103),(R (R u71 (R Z333 u69 69) 71) u103 103)⟩,⟨(R u7 Z1146 7),(R Z5191 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 Z2216 108),(R Z5671 u100 100),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3071,(R Z7136 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z522,(R Z4509 u100 100),Z522,Z522⟩,⟨Z1384,Z5311,Z1384,Z1384⟩,⟨Z2426,(R Z6716 u68 68),Z2426,Z2426⟩,⟨Z3386,(R Z7401 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z4827 u32 32) u96 96),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u98 Z1743 98),(R Z5413 u90 90),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨(R Z2637 u52 52),(R Z6813 u68 68),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3656,(R Z7616 u52 52),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3866,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z932,(R (R Z5085 u84 84) u90 90),Z932,Z932⟩,⟨Z2053,(R (R Z5609 u32 32) u96 96),Z2053,Z2053⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z6999 u28 28) u52 52),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4261 u32 32) u90 90) u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1195,Z5215,Z1195,Z1195⟩,⟨Z2241,(R Z5705 u100 100),Z2241,Z2241⟩,⟨(R (R Z3232 u61 61) u64 64),Z7181,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z557,Z4619,Z557,Z557⟩,⟨(R (R Z1473 u21 21) u61 61),(R (R (R Z5343 u32 32) u90 90) u96 96),(R (R Z1473 u21 21) u61 61),(R (R Z1473 u21 21) u61 61)⟩,⟨Z2463,(R Z6737 u68 68),Z2463,Z2463⟩,⟨Z3439,(R Z7450 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R u71 Z740 71),Z4856,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1788,(R (R Z5439 u32 32) u96 96),Z1788,Z1788⟩,⟨Z2658,(R (R Z6847 u28 28) u68 68),Z2658,Z2658⟩,⟨Z3694,Z7715,Z3694,Z3694⟩⟩⟩,⟨⟨⟨Z166,Z3963,Z166,Z166⟩,⟨Z976,(R (R (R Z5123 u32 32) u84 84) u96 96),Z976,Z976⟩,⟨(R u57 Z2093 57),(R (R Z5625 u32 32) u96 96),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2946 57),Z7050,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4370 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1239 57),(R (R Z5240 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 (R Z2294 u100 100) 108),Z5793,(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,⟨(R u128 (R u126 Z3301 126) 128),(R Z7250 u28 28),(R u128 (R u126 Z3301 126) 128),(R u128 (R u126 Z3301 126) 128)⟩⟩,⟨⟨Z620,Z4702,Z620,Z620⟩,⟨Z1571,(R Z5366 u90 90),Z1571,Z1571⟩,⟨(R u57 Z2509 57),(R Z6758 u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3503,Z7517,Z3503,Z3503⟩⟩,⟨⟨(R Z784 u32 32),(R (R (R Z4908 u32 32) u84 84) u96 96),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1879,(R (R (R Z5509 u32 32) u96 96) u100 100),Z1879,Z1879⟩,⟨(R (R Z2718 u84 84) u100 100),(R (R Z6881 u52 52) u68 68),(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩,⟨Z3750,(R (R Z7757 u28 28) u52 52),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4042,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u85 (R Z1073 u69 69) 85),(R Z5161 u84 84),(R u85 (R Z1073 u69 69) 85),(R u85 (R Z1073 u69 69) 85)⟩,⟨(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58),(R (R Z5641 u32 32) u96 96),(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58),(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58)⟩,⟨(R u57 Z3030 57),(R Z7097 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z470,(R (R Z4447 u32 32) u96 96),Z470,Z470⟩,⟨Z1359,Z5266,Z1359,Z1359⟩,⟨(R (R Z2346 u110 110) u125 125),Z5844,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3339,Z7300,Z3339,Z3339⟩⟩,⟨⟨(R Z650 u69 69),(R Z4758 u84 84),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R Z1603 u96 96),(R Z5388 u90 90),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R (R (R Z2584 u34 34) u52 52) u58 58),(R (R Z6783 u28 28) u68 68),(R (R (R Z2584 u34 34) u52 52) u58 58),(R (R (R Z2584 u34 34) u52 52) u58 58)⟩,⟨Z3598,(R Z7578 u28 28),Z3598,Z3598⟩⟩,⟨⟨(R u1 Z827 1),Z4961,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1928,Z5542,Z1928,Z1928⟩,⟨Z2829,Z6900,Z2829,Z2829⟩,⟨Z3782,(R Z7825 u52 52),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3833,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z897,Z5037,Z897,Z897⟩,⟨Z2030,(R (R (R Z5597 u32 32) u96 96) u100 100),Z2030,Z2030⟩,⟨Z2866,Z6964,Z2866,Z2866⟩⟩,⟨⟨(R u7 Z337 7),(R Z4154 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1161 71),(R (R Z5196 u90 90) u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u108 Z2221 108),(R Z5679 u100 100),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z7155,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z531,Z4551,Z531,Z531⟩,⟨Z1390,(R Z5320 u90 90),Z1390,Z1390⟩,⟨Z2431,(R (R Z6721 u28 28) u68 68),Z2431,Z2431⟩,⟨Z3413,Z7412,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4831 u32 32) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R u98 (R Z1760 u66 66) 98) u100 100),(R (R Z5418 u32 32) u96 96),(R (R u98 (R Z1760 u66 66) 98) u100 100),(R (R u98 (R Z1760 u66 66) 98) u100 100)⟩,⟨Z2643,(R (R Z6829 u28 28) u68 68),Z2643,Z2643⟩,⟨Z3665,(R Z7625 u52 52),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3881,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z941,(R Z5104 u84 84),Z941,Z941⟩,⟨Z2071,(R (R Z5613 u32 32) u96 96),Z2071,Z2071⟩,⟨(R u128 Z2912 128),Z7017,(R u128 Z2912 128),(R u128 Z2912 128)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4286 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1205,(R Z5223 u100 100),Z1205,Z1205⟩,⟨(R u108 Z2274 108),Z5719,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u128 Z3243 128),Z7197,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨Z573,Z4647,Z573,Z573⟩,⟨(R u85 Z1490 85),(R (R (R Z5347 u32 32) u90 90) u96 96),(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z6742 u68 68),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3446,(R Z7459 u52 52),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z748 71),Z4869,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1805,(R Z5451 u100 100),Z1805,Z1805⟩,⟨Z2662,(R (R Z6854 u52 52) u68 68),Z2662,Z2662⟩,⟨Z3710,(R Z7734 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z247,(R (R Z3997 u32 32) u96 96),Z247,Z247⟩,⟨(R u85 Z1050 85),(R (R Z5136 u84 84) u100 100),(R u85 Z1050 85),(R u85 Z1050 85)⟩,⟨(R u57 Z2102 57),(R (R Z5629 u32 32) u96 96),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2956 121),Z7068,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z436,(R (R (R Z4423 u32 32) u96 96) u100 100),Z436,Z436⟩,⟨(R u121 Z1277 121),(R (R Z5244 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2310,Z5803,Z2310,Z2310⟩,⟨Z3317,(R Z7256 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z628,Z4726,Z628,Z628⟩,⟨(R Z1578 u32 32),(R Z5374 u90 90),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u121 Z2538 121),(R Z6763 u68 68),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3512,(R Z7526 u28 28),Z3512,Z3512⟩⟩,⟨⟨Z797,(R Z4916 u84 84),Z797,Z797⟩,⟨Z1894,(R (R Z5513 u32 32) u96 96),Z1894,Z1894⟩,⟨(R (R (R Z2741 u21 21) u54 54) u61 61),Z6885,(R (R (R Z2741 u21 21) u54 54) u61 61),(R (R (R Z2741 u21 21) u54 54) u61 61)⟩,⟨Z3756,(R Z7762 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 Z308 7),(R (R Z4070 u32 32) u96 96),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u30 Z1087 30),(R Z5172 u84 84),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58),(R (R Z5645 u32 32) u96 96),(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58),(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58)⟩,⟨(R u57 Z3034 57),Z7106,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z488 u66 66),(R (R Z4455 u32 32) u96 96),(R Z488 u66 66),(R Z488 u66 66)⟩,⟨(R Z1365 u28 28),Z5284,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2404,Z5850,Z2404,Z2404⟩,⟨Z3353,Z7346,Z3353,Z3353⟩⟩,⟨⟨Z654,(R Z4767 u84 84),Z654,Z654⟩,⟨(R u1 Z1672 1),(R Z5394 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2590,(R Z6788 u68 68),Z2590,Z2590⟩,⟨Z3610,(R Z7588 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4980 u32 32) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R Z1950 u34 34) u46 46) u54 54),Z5550,(R (R (R Z1950 u34 34) u46 46) u54 54),(R (R (R Z1950 u34 34) u46 46) u54 54)⟩,⟨Z2834,(R Z6915 u52 52),Z2834,Z2834⟩,⟨Z3789,(R Z7835 u52 52),Z3789,Z3789⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3808,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u85 (R u65 Z856 65) 85),(R (R Z4985 u32 32) u96 96),(R u85 (R u65 Z856 65) 85),(R u85 (R u65 Z856 65) 85)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5585,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2848,Z6935,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z317 7),Z4102,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u85 Z1108 85),(R Z5182 u84 84),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨Z2189,(R (R Z5650 u32 32) u96 96),Z2189,Z2189⟩,⟨(R u121 Z3055 121),(R Z7126 u52 52),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z499,(R (R Z4467 u32 32) u96 96),Z499,Z499⟩,⟨Z1373,Z5295,Z1373,Z1373⟩,⟨Z2409,Z5868,Z2409,Z2409⟩,⟨Z3373,Z7367,Z3373,Z3373⟩⟩,⟨⟨Z679,(R (R (R Z4786 u32 32) u90 90) u96 96),Z679,Z679⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z5400 u90 90),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2625,(R Z6799 u68 68),Z2625,Z2625⟩,⟨Z3644,(R (R Z7595 u28 28) u52 52),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3858,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z916 u66 66) u84 84) u90 90),(R Z5072 u84 84),(R (R (R Z916 u66 66) u84 84) u90 90),(R (R (R Z916 u66 66) u84 84) u90 90)⟩,⟨Z2044,(R (R Z5602 u32 32) u96 96),Z2044,Z2044⟩,⟨(R Z2876 u103 103),Z6985,(R Z2876 u103 103),(R Z2876 u103 103)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4182 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u85 (R u71 Z1171 71) 85),(R Z5201 u90 90),(R u85 (R u71 Z1171 71) 85),(R u85 (R u71 Z1171 71) 85)⟩,⟨Z2226,(R Z5691 u100 100),Z2226,Z2226⟩,⟨(R u108 Z3107 108),Z7164,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z543,Z4587,Z543,Z543⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z5327 u32 32) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨Z2446,(R (R Z6729 u52 52) u68 68),Z2446,Z2446⟩,⟨Z3424,(R Z7434 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4837 u32 32) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1767,(R (R Z5432 u32 32) u96 96),Z1767,Z1767⟩,⟨Z2648,(R Z6838 u68 68),Z2648,Z2648⟩,⟨Z3674,(R Z7692 u28 28),Z3674,Z3674⟩⟩⟩,⟨⟨⟨Z158,Z3895,Z158,Z158⟩,⟨(R Z964 u84 84),(R (R (R (R Z5115 u32 32) u84 84) u96 96) u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z2079 u100 100) u103 103),(R (R Z5618 u32 32) u96 96),(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,⟨Z2923,Z7028,Z2923,Z2923⟩⟩,⟨⟨(R u1 Z401 1),(R Z4322 u100 100),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R Z1229 u84 84) u96 96),Z5229,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u108 Z2284 108),Z5736,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3255,(R Z7217 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R u108 Z582 108),Z4666,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5352 u90 90) u100 100),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2489,(R Z6748 u68 68),Z2489,Z2489⟩,⟨Z3472,(R Z7481 u52 52),Z3472,Z3472⟩⟩,⟨⟨Z765,Z4886,Z765,Z765⟩,⟨Z1825,Z5474,Z1825,Z1825⟩,⟨Z2694,(R Z6868 u68 68),Z2694,Z2694⟩,⟨Z3719,(R Z7740 u28 28),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z271,Z4010,Z271,Z271⟩,⟨(R u85 Z1058 85),(R Z5146 u84 84),(R u85 Z1058 85),(R u85 Z1058 85)⟩,⟨(R u121 Z2121 121),(R (R Z5634 u32 32) u96 96),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7080 u52 52),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z456,(R (R Z4431 u32 32) u96 96),Z456,Z456⟩,⟨(R u30 Z1305 30),(R Z5251 u100 100),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2332,Z5820,Z2332,Z2332⟩,⟨Z3325,Z7275,Z3325,Z3325⟩⟩,⟨⟨Z637,Z4745,Z637,Z637⟩,⟨Z1594,(R Z5379 u90 90),Z1594,Z1594⟩,⟨(R u121 Z2548 121),(R Z6774 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3566,Z7546,Z3566,Z3566⟩⟩,⟨⟨(R Z807 u96 96),(R (R (R Z4939 u32 32) u90 90) u96 96),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨Z1914,(R (R Z5518 u32 32) u96 96),Z1914,Z1914⟩,⟨(R u85 Z2761 85),(R Z6891 u28 28),(R u85 Z2761 85),(R u85 Z2761 85)⟩,⟨Z3761,Z7777,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3825,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z875,(R (R Z4989 u32 32) u96 96),Z875,Z875⟩,⟨(R u7 Z1987 7),(R (R (R Z5590 u32 32) u96 96) u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2852,Z6943,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4137 u32 32) u84 84) u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1135 7),(R Z5187 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2209,(R Z5656 u100 100),Z2209,Z2209⟩,⟨(R u121 Z3059 121),(R Z7132 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z515,(R Z4482 u100 100),Z515,Z515⟩,⟨Z1378,Z5306,Z1378,Z1378⟩,⟨Z2417,(R Z6713 u68 68),Z2417,Z2417⟩,⟨Z3382,(R Z7381 u52 52),Z3382,Z3382⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4800 u32 32) u96 96),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1701 65),(R Z5409 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2633,(R Z6809 u68 68),Z2633,Z2633⟩,⟨Z3651,Z7612,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3862,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z922,(R (R Z5080 u84 84) u90 90),Z922,Z922⟩,⟨Z2049,(R (R Z5606 u32 32) u96 96),Z2049,Z2049⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z6992 u28 28),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4203 u32 32) u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1182,(R (R Z5209 u32 32) u96 96),Z1182,Z1182⟩,⟨Z2233,(R Z5701 u100 100),Z2233,Z2233⟩,⟨(R u108 Z3117 108),(R Z7172 u52 52),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z547,Z4610,Z547,Z547⟩,⟨(R (R Z1445 u84 84) u96 96),(R (R (R (R Z5340 u32 32) u90 90) u96 96) u100 100),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R Z2452 u103 103),(R Z6733 u68 68),(R Z2452 u103 103),(R Z2452 u103 103)⟩,⟨Z3430,(R Z7444 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z733 71),(R Z4846 u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1773,(R (R Z5436 u32 32) u96 96),Z1773,Z1773⟩,⟨Z2655,(R (R Z6843 u28 28) u68 68),Z2655,Z2655⟩,⟨Z3690,Z7698,Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z162,Z3931,Z162,Z162⟩,⟨Z969,(R (R (R Z5119 u32 32) u84 84) u96 96),Z969,Z969⟩,⟨(R u57 Z2086 57),(R (R Z5622 u32 32) u96 96),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2940 57),(R Z7043 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4350,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1233 u84 84) u96 96),(R (R Z5237 u32 32) u96 96),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R u108 Z2291 108),Z5763,(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨(R u128 (R u126 Z3291 126) 128),Z7241,(R u128 (R u126 Z3291 126) 128),(R u128 (R u126 Z3291 126) 128)⟩⟩,⟨⟨(R u108 Z591 108),Z4686,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1553,(R (R Z5361 u90 90) u100 100),Z1553,Z1553⟩,⟨(R u128 (R u108 Z2499 108) 128),(R Z6753 u68 68),(R u128 (R u108 Z2499 108) 128),(R u128 (R u108 Z2499 108) 128)⟩,⟨Z3495,(R Z7499 u52 52),Z3495,Z3495⟩⟩,⟨⟨Z780,Z4899,Z780,Z780⟩,⟨(R (R (R Z1844 u34 34) u44 44) u52 52),Z5491,(R (R (R Z1844 u34 34) u44 44) u52 52),(R (R (R Z1844 u34 34) u44 44) u52 52)⟩,⟨(R (R Z2715 u84 84) u100 100),(R Z6873 u68 68),(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩,⟨Z3737,(R (R Z7752 u28 28) u52 52),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z289,Z4026,Z289,Z289⟩,⟨(R u85 Z1067 85),(R Z5155 u84 84),(R u85 Z1067 85),(R u85 Z1067 85)⟩,⟨(R u121 Z2128 121),(R (R Z5638 u32 32) u96 96),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3021 57),Z7088,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z462,(R (R Z4442 u32 32) u96 96),Z462,Z462⟩,⟨Z1353,Z5260,Z1353,Z1353⟩,⟨(R (R Z2342 u110 110) u125 125),Z5836,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3333,(R Z7285 u52 52),Z3333,Z3333⟩⟩,⟨⟨(R Z646 u69 69),(R Z4753 u84 84),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R Z1600 u96 96),(R Z5383 u90 90),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2560,(R Z6779 u68 68),Z2560,Z2560⟩,⟨Z3572,Z7558,Z3572,Z3572⟩⟩,⟨⟨Z811,(R Z4949 u90 90),Z811,Z811⟩,⟨(R Z1922 u69 69),Z5532,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2826,Z6896,Z2826,Z2826⟩,⟨Z3776,(R Z7821 u52 52),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3829,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z882,Z5012,Z882,Z882⟩,⟨(R u7 Z1995 7),(R (R (R Z5594 u32 32) u96 96) u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2858,Z6952,Z2858,Z2858⟩⟩,⟨⟨Z334,(R Z4145 u84 84),Z334,Z334⟩,⟨(R u7 Z1148 7),(R Z5192 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 Z2217 108),(R Z5672 u100 100),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z7138,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z523,Z4518,Z523,Z523⟩,⟨Z1386,(R (R (R Z5314 u32 32) u90 90) u96 96),Z1386,Z1386⟩,⟨Z2427,(R Z6717 u68 68),Z2427,Z2427⟩,⟨Z3388,Z7402,Z3388,Z3388⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z4828 u32 32) u96 96),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u98 Z1744 98),(R Z5414 u90 90),(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨(R Z2638 u52 52),(R Z6815 u68 68),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3658,Z7618,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3868,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z935,(R (R Z5087 u84 84) u90 90),Z935,Z935⟩,⟨Z2054,(R (R Z5610 u32 32) u96 96),Z2054,Z2054⟩,⟨(R u128 Z2909 128),Z7002,(R u128 Z2909 128),(R u128 Z2909 128)⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4262 u32 32) u90 90) u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1198,Z5218,Z1198,Z1198⟩,⟨(R u108 Z2269 108),(R Z5706 u100 100),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7185,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4622,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u85 Z1484 85),(R (R (R Z5344 u32 32) u90 90) u96 96),(R u85 Z1484 85),(R u85 Z1484 85)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R Z6738 u28 28) u68 68),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3441,(R (R Z7451 u28 28) u52 52),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z742 71),Z4857,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1789,(R (R Z5440 u32 32) u96 96),Z1789,Z1789⟩,⟨Z2659,(R Z6849 u68 68),Z2659,Z2659⟩,⟨Z3696,(R Z7716 u52 52),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3974,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z982,(R (R (R Z5124 u32 32) u84 84) u96 96),Z982,Z982⟩,⟨(R u57 Z2095 57),(R (R Z5626 u32 32) u96 96),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2947 57),(R Z7051 u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4371 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1248 57),(R (R Z5241 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2295,Z5794,Z2295,Z2295⟩,⟨(R u128 (R u126 Z3302 126) 128),(R Z7252 u28 28),(R u128 (R u126 Z3302 126) 128),(R u128 (R u126 Z3302 126) 128)⟩⟩,⟨⟨Z621,Z4714,Z621,Z621⟩,⟨Z1572,(R Z5370 u90 90),Z1572,Z1572⟩,⟨(R u57 Z2512 57),(R Z6759 u68 68),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3505,(R Z7520 u52 52),Z3505,Z3505⟩⟩,⟨⟨Z785,(R Z4911 u84 84),Z785,Z785⟩,⟨Z1885,(R (R Z5510 u32 32) u96 96),Z1885,Z1885⟩,⟨Z2719,(R Z6882 u68 68),Z2719,Z2719⟩,⟨Z3752,(R Z7758 u28 28),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4046,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u85 (R Z1074 u69 69) 85),(R Z5163 u84 84),(R u85 (R Z1074 u69 69) 85),(R u85 (R Z1074 u69 69) 85)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R Z5642 u32 32) u96 96),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u57 Z3031 57),Z7100,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z473,(R (R Z4450 u32 32) u96 96),Z473,Z473⟩,⟨Z1361,Z5267,Z1361,Z1361⟩,⟨(R Z2347 u125 125),Z5846,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3341,(R Z7305 u52 52),Z3341,Z3341⟩⟩,⟨⟨(R Z651 u69 69),(R Z4762 u84 84),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R Z1604 u96 96),(R Z5389 u90 90),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R (R (R Z2585 u34 34) u54 54) u58 58),(R Z6784 u68 68),(R (R (R Z2585 u34 34) u54 54) u58 58),(R (R (R Z2585 u34 34) u54 54) u58 58)⟩,⟨Z3603,Z7581,Z3603,Z3603⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4966 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R Z1945 u34 34) u46 46) u54 54),Z5543,(R (R (R Z1945 u34 34) u46 46) u54 54),(R (R (R Z1945 u34 34) u46 46) u54 54)⟩,⟨Z2830,(R Z6907 u28 28),Z2830,Z2830⟩,⟨Z3784,(R Z7830 u52 52),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3835,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z911 u66 66) u84 84) u90 90),(R (R (R Z5060 u32 32) u84 84) u96 96),(R (R (R Z911 u66 66) u84 84) u90 90),(R (R (R Z911 u66 66) u84 84) u90 90)⟩,⟨Z2035,(R (R Z5598 u32 32) u96 96),Z2035,Z2035⟩,⟨Z2869,Z6965,Z2869,Z2869⟩⟩,⟨⟨(R u7 Z338 7),(R Z4162 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1163 71),(R Z5197 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u108 Z2222 108),(R Z5680 u100 100),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u128 Z3102 128),(R Z7156 u52 52),(R u128 Z3102 128),(R u128 Z3102 128)⟩⟩,⟨⟨Z535,Z4562,Z535,Z535⟩,⟨Z1391,(R Z5322 u90 90),Z1391,Z1391⟩,⟨Z2434,(R Z6724 u68 68),Z2434,Z2434⟩,⟨Z3415,(R Z7413 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4832 u32 32) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R u98 (R Z1761 u66 66) 98) u100 100),Z5420,(R (R u98 (R Z1761 u66 66) 98) u100 100),(R (R u98 (R Z1761 u66 66) 98) u100 100)⟩,⟨Z2644,(R Z6832 u68 68),Z2644,Z2644⟩,⟨Z3668,(R Z7630 u52 52),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3882,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z942,(R Z5108 u84 84),Z942,Z942⟩,⟨Z2072,(R (R Z5614 u32 32) u96 96),Z2072,Z2072⟩,⟨(R u128 Z2913 128),Z7019,(R u128 Z2913 128),(R u128 Z2913 128)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4306 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1206 u32 32),Z5224,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u108 Z2275 108),Z5723,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u128 Z3245 128),(R Z7200 u52 52),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨Z575,Z4650,Z575,Z575⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R (R Z5348 u32 32) u90 90) u96 96),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u108 Z2485 108),(R Z6743 u68 68),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3449,Z7471,Z3449,Z3449⟩⟩,⟨⟨(R u71 Z749 71),Z4870,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1813 u100 100) u103 103),Z5457,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2663,(R Z6863 u68 68),Z2663,Z2663⟩,⟨Z3712,(R Z7735 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z267,(R (R Z3998 u32 32) u96 96),Z267,Z267⟩,⟨(R u85 Z1051 85),(R (R Z5137 u84 84) u100 100),(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨(R u121 Z2112 121),(R (R Z5630 u32 32) u96 96),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2957 121),Z7069,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z440,(R (R Z4425 u32 32) u96 96),Z440,Z440⟩,⟨(R u121 Z1279 121),(R (R Z5245 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5810,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3318,Z7258,Z3318,Z3318⟩⟩,⟨⟨Z629,Z4727,Z629,Z629⟩,⟨Z1579,(R Z5375 u90 90),Z1579,Z1579⟩,⟨(R u121 Z2541 121),(R Z6764 u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3545,(R Z7528 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z799,(R Z4917 u84 84),Z799,Z799⟩,⟨Z1897,(R (R Z5514 u32 32) u96 96),Z1897,Z1897⟩,⟨(R (R (R Z2743 u21 21) u54 54) u61 61),Z6886,(R (R (R Z2743 u21 21) u54 54) u61 61),(R (R (R Z2743 u21 21) u54 54) u61 61)⟩,⟨Z3757,(R (R Z7766 u28 28) u52 52),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u7 Z309 7),(R (R Z4071 u32 32) u96 96),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1088,(R Z5173 u84 84),Z1088,Z1088⟩,⟨(R u108 (R u98 Z2164 98) 108),(R (R Z5646 u32 32) u96 96),(R u108 (R u98 Z2164 98) 108),(R u108 (R u98 Z2164 98) 108)⟩,⟨(R u121 Z3045 121),(R Z7118 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R (R Z490 u66 66) u90 90),(R (R Z4458 u32 32) u96 96),(R (R Z490 u66 66) u90 90),(R (R Z490 u66 66) u90 90)⟩,⟨Z1368,Z5285,Z1368,Z1368⟩,⟨Z2405,Z5851,Z2405,Z2405⟩,⟨Z3355,(R Z7353 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u30 Z655 30),(R Z4768 u90 90),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u1 Z1674 1),(R Z5395 u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u98 Z2596 98),(R Z6790 u68 68),(R u98 Z2596 98),(R u98 Z2596 98)⟩,⟨Z3611,(R Z7590 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u85 (R u65 Z849 65) 85),(R (R Z4981 u32 32) u96 96),(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,⟨(R u98 Z1951 98),Z5552,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2836,Z6925,Z2836,Z2836⟩,⟨Z3801,(R Z7846 u52 52),Z3801,Z3801⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3820,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z864,(R (R Z4986 u32 32) u96 96),Z864,Z864⟩,⟨(R u7 Z1981 7),(R (R (R Z5587 u32 32) u96 96) u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2849,Z6939,Z2849,Z2849⟩⟩,⟨⟨(R u71 Z319 71),Z4114,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1114,(R Z5183 u84 84),Z1114,Z1114⟩,⟨Z2204,(R (R Z5651 u32 32) u96 96),Z2204,Z2204⟩,⟨(R u121 Z3056 121),(R Z7128 u28 28),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z500,(R Z4474 u100 100),Z500,Z500⟩,⟨Z1375,Z5296,Z1375,Z1375⟩,⟨Z2411,Z5869,Z2411,Z2411⟩,⟨Z3375,Z7377,Z3375,Z3375⟩⟩,⟨⟨Z680,(R (R Z4787 u90 90) u100 100),Z680,Z680⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z5401 u90 90),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2629,(R (R Z6804 u52 52) u68 68),Z2629,Z2629⟩,⟨Z3645,(R Z7596 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3859,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z917,(R (R (R (R Z5075 u32 32) u84 84) u90 90) u96 96),Z917,Z917⟩,⟨Z2045,(R (R Z5603 u32 32) u96 96),Z2045,Z2045⟩,⟨(R Z2877 u103 103),Z6987,(R Z2877 u103 103),(R Z2877 u103 103)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4185 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1172 71),(R Z5202 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2228,(R Z5692 u100 100),Z2228,Z2228⟩,⟨(R u128 (R u108 Z3114 108) 128),(R Z7165 u52 52),(R u128 (R u108 Z3114 108) 128),(R u128 (R u108 Z3114 108) 128)⟩⟩,⟨⟨Z544,Z4594,Z544,Z544⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z5330 u90 90),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R Z2448 u103 103),(R Z6730 u68 68),(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3425,Z7437,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z722 7),(R Z4838 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1768,(R (R Z5433 u32 32) u96 96),Z1768,Z1768⟩,⟨Z2649,(R (R Z6839 u28 28) u68 68),Z2649,Z2649⟩,⟨Z3675,(R Z7694 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z159,Z3899,Z159,Z159⟩,⟨(R Z966 u84 84),(R (R (R Z5116 u32 32) u84 84) u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2080 u103 103),(R (R Z5619 u32 32) u96 96),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u128 Z2924 128),(R Z7029 u52 52),(R u128 Z2924 128),(R u128 Z2924 128)⟩⟩,⟨⟨(R u1 Z402 1),Z4330,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1230 u84 84) u96 96),Z5230,(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨(R u108 Z2287 108),Z5744,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3256,Z7220,Z3256,Z3256⟩⟩,⟨⟨Z584,Z4670,Z584,Z584⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z5353 u90 90) u100 100),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u128 Z2490 128),(R Z6749 u68 68),(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3475,(R Z7491 u28 28),Z3475,Z3475⟩⟩,⟨⟨Z771,Z4888,Z771,Z771⟩,⟨(R (R (R Z1839 u34 34) u44 44) u52 52),Z5478,(R (R (R Z1839 u34 34) u44 44) u52 52),(R (R (R Z1839 u34 34) u44 44) u52 52)⟩,⟨Z2697,(R Z6869 u68 68),Z2697,Z2697⟩,⟨Z3722,(R Z7748 u28 28),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z272,Z4014,Z272,Z272⟩,⟨(R u85 Z1060 85),(R Z5147 u84 84),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R u121 Z2123 121),(R (R Z5635 u32 32) u96 96),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3018,Z7082,Z3018,Z3018⟩⟩,⟨⟨Z458,(R (R Z4434 u32 32) u96 96),Z458,Z458⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5255 u100 100),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2334,Z5821,Z2334,Z2334⟩,⟨Z3326,(R Z7276 u52 52),Z3326,Z3326⟩⟩,⟨⟨Z638,Z4748,Z638,Z638⟩,⟨Z1595,(R Z5380 u90 90),Z1595,Z1595⟩,⟨(R u121 Z2550 121),(R Z6776 u68 68),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3568,Z7547,Z3568,Z3568⟩⟩,⟨⟨(R Z808 u96 96),(R (R Z4940 u90 90) u100 100),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R (R Z1919 u69 69) u103 103),(R (R Z5519 u32 32) u96 96),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u85 Z2764 85),Z6892,(R u85 Z2764 85),(R u85 Z2764 85)⟩,⟨Z3762,(R Z7780 u52 52),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3826,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z877,(R (R Z4990 u32 32) u96 96),Z877,Z877⟩,⟨(R u7 Z1990 7),(R (R (R Z5591 u32 32) u96 96) u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2853,(R Z6944 u52 52),Z2853,Z2853⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4138 u32 32) u84 84) u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1137 7),(R Z5188 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2210 u44 44),(R Z5661 u100 100),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u121 Z3060 121),(R Z7134 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z518,(R Z4486 u100 100),Z518,Z518⟩,⟨Z1379,Z5308,Z1379,Z1379⟩,⟨Z2423,(R Z6714 u68 68),Z2423,Z2423⟩,⟨Z3384,Z7398,Z3384,Z3384⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z4813 u32 32) u96 96),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u65 Z1703 65),(R Z5410 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2634 u52 52),(R Z6811 u68 68),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3653,Z7613,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3863,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z926,(R (R Z5081 u84 84) u90 90),Z926,Z926⟩,⟨Z2050,(R (R Z5607 u32 32) u96 96),Z2050,Z2050⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6994 u28 28),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4206 u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1183,(R Z5210 u100 100),Z1183,Z1183⟩,⟨Z2234,(R Z5702 u100 100),Z2234,Z2234⟩,⟨Z3211,(R Z7178 u28 28),Z3211,Z3211⟩⟩,⟨⟨Z548,Z4614,Z548,Z548⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z5341 u32 32) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨(R Z2453 u103 103),(R Z6734 u68 68),(R Z2453 u103 103),(R Z2453 u103 103)⟩,⟨Z3434,(R Z7446 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R u71 Z736 71),(R Z4848 u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1779,(R (R Z5437 u32 32) u96 96),Z1779,Z1779⟩,⟨Z2656,(R (R Z6845 u28 28) u68 68),Z2656,Z2656⟩,⟨Z3691,Z7712,Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z163,Z3939,Z163,Z163⟩,⟨Z971,(R (R (R Z5120 u32 32) u84 84) u96 96),Z971,Z971⟩,⟨(R u57 Z2089 57),(R (R Z5623 u32 32) u96 96),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2941 57),Z7046,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4366,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1234 u84 84) u96 96),(R (R Z5238 u32 32) u96 96),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R u108 (R Z2292 u100 100) 108),Z5764,(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨(R u128 (R u126 Z3292 126) 128),Z7243,(R u128 (R u126 Z3292 126) 128),(R u128 (R u126 Z3292 126) 128)⟩⟩,⟨⟨(R Z593 u68 68),Z4691,(R Z593 u68 68),(R Z593 u68 68)⟩,⟨Z1564,(R Z5363 u90 90),Z1564,Z1564⟩,⟨(R u128 Z2500 128),(R (R Z6754 u28 28) u68 68),(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3498,(R Z7512 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R Z782 u32 32),(R Z4904 u84 84),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1871,Z5493,Z1871,Z1871⟩,⟨(R (R Z2716 u84 84) u100 100),(R Z6875 u68 68),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3738,(R Z7753 u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z293,Z4030,Z293,Z293⟩,⟨(R u85 (R Z1070 u69 69) 85),(R Z5156 u84 84),(R u85 (R Z1070 u69 69) 85),(R u85 (R Z1070 u69 69) 85)⟩,⟨Z2131,(R (R Z5639 u32 32) u96 96),Z2131,Z2131⟩,⟨(R u57 Z3022 57),Z7090,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z466,(R (R Z4443 u32 32) u96 96),Z466,Z466⟩,⟨Z1355,Z5261,Z1355,Z1355⟩,⟨(R (R Z2344 u110 110) u125 125),Z5837,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3335,(R Z7292 u52 52),Z3335,Z3335⟩⟩,⟨⟨(R Z647 u69 69),(R Z4754 u84 84),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R Z1601 u96 96),(R Z5386 u90 90),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58),(R Z6780 u68 68),(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58),(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58)⟩,⟨Z3579,(R Z7559 u52 52),Z3579,Z3579⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4953 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1923 u69 69) u103 103),Z5533,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨Z2827,Z6898,Z2827,Z2827⟩,⟨Z3778,Z7822,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3830,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z883,Z5015,Z883,Z883⟩,⟨(R u7 Z1996 7),(R (R (R Z5595 u32 32) u96 96) u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2862,Z6954,Z2862,Z2862⟩⟩,⟨⟨(R u7 Z335 7),(R Z4149 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1149 7),(R Z5193 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 Z2219 108),(R Z5673 u100 100),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7152,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z525,Z4526,Z525,Z525⟩,⟨Z1388,(R Z5316 u90 90),Z1388,Z1388⟩,⟨Z2428,(R Z6718 u68 68),Z2428,Z2428⟩,⟨Z3390,Z7404,Z3390,Z3390⟩⟩,⟨⟨Z705,(R (R Z4829 u32 32) u96 96),Z705,Z705⟩,⟨(R u98 Z1746 98),(R Z5416 u90 90),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨Z2640,(R (R Z6816 u52 52) u68 68),Z2640,Z2640⟩,⟨Z3661,(R Z7621 u52 52),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3875,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z938,(R (R (R Z5089 u32 32) u84 84) u96 96),Z938,Z938⟩,⟨Z2055,(R (R Z5611 u32 32) u96 96),Z2055,Z2055⟩,⟨Z2910,Z7003,Z2910,Z2910⟩⟩,⟨⟨(R Z386 u68 68),(R (R (R Z4263 u32 32) u90 90) u96 96),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨Z1201,Z5219,Z1201,Z1201⟩,⟨(R u108 Z2271 108),(R Z5707 u100 100),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7192 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4638,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1485,(R (R (R Z5345 u32 32) u90 90) u96 96),Z1485,Z1485⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z6739 u68 68),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3443,(R Z7452 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z745 71),Z4862,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1790,(R (R Z5441 u32 32) u96 96),Z1790,Z1790⟩,⟨Z2660,(R Z6851 u68 68),Z2660,Z2660⟩,⟨Z3707,Z7718,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z3978 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R (R Z5125 u32 32) u84 84) u96 96),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u57 Z2097 57),(R (R Z5627 u32 32) u96 96),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7058 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4421 u32 32) u96 96) u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1274 121),(R (R Z5242 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2306,Z5799,Z2306,Z2306⟩,⟨(R u128 (R u126 Z3304 126) 128),(R Z7254 u28 28),(R u128 (R u126 Z3304 126) 128),(R u128 (R u126 Z3304 126) 128)⟩⟩,⟨⟨Z625,Z4719,Z625,Z625⟩,⟨(R Z1574 u32 32),(R Z5371 u90 90),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u57 Z2518 57),(R Z6761 u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3506,(R Z7522 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z788,(R Z4912 u84 84),Z788,Z788⟩,⟨Z1888,(R (R Z5511 u32 32) u96 96),Z1888,Z1888⟩,⟨Z2731,(R (R Z6883 u52 52) u68 68),Z2731,Z2731⟩,⟨Z3753,(R Z7760 u28 28),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4049 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z5170 u84 84),(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨(R (R (R Z2160 u34 34) u44 44) u58 58),(R (R Z5643 u32 32) u96 96),(R (R (R Z2160 u34 34) u44 44) u58 58),(R (R (R Z2160 u34 34) u44 44) u58 58)⟩,⟨(R u57 Z3032 57),Z7102,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z479,(R (R Z4451 u32 32) u96 96),Z479,Z479⟩,⟨(R Z1363 u28 28),Z5270,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2401,Z5847,Z2401,Z2401⟩,⟨Z3351,(R Z7322 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z652,(R Z4763 u84 84),Z652,Z652⟩,⟨Z1605,(R Z5390 u90 90),Z1605,Z1605⟩,⟨(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58),(R Z6786 u68 68),(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58),(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58)⟩,⟨Z3606,Z7583,Z3606,Z3606⟩⟩,⟨⟨(R u85 (R u65 Z843 65) 85),Z4975,(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5544,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2832,Z6910,Z2832,Z2832⟩,⟨Z3786,(R Z7832 u52 52),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3837,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z913 u66 66) u84 84),(R (R Z5061 u84 84) u100 100),(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,⟨Z2036,(R (R Z5599 u32 32) u96 96),Z2036,Z2036⟩,⟨(R Z2872 u103 103),Z6966,(R Z2872 u103 103),(R Z2872 u103 103)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4170 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1165 71),(R Z5198 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 Z2223 108),(R Z5682 u100 100),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u128 (R u108 Z3103 108) 128),Z7157,(R u128 (R u108 Z3103 108) 128),(R u128 (R u108 Z3103 108) 128)⟩⟩,⟨⟨Z538,Z4570,Z538,Z538⟩,⟨Z1392,(R Z5323 u90 90),Z1392,Z1392⟩,⟨Z2439,(R Z6725 u68 68),Z2439,Z2439⟩,⟨Z3417,Z7416,Z3417,Z3417⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4834 u32 32) u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R u98 (R Z1762 u66 66) 98) u100 100),Z5424,(R (R u98 (R Z1762 u66 66) 98) u100 100),(R (R u98 (R Z1762 u66 66) 98) u100 100)⟩,⟨Z2645,(R Z6834 u68 68),Z2645,Z2645⟩,⟨Z3670,(R Z7632 u52 52),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3883,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z943,(R Z5110 u84 84),Z943,Z943⟩,⟨Z2076,(R (R Z5615 u32 32) u96 96),Z2076,Z2076⟩,⟨Z2914,(R Z7020 u52 52),Z2914,Z2914⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4317 u32 32) u96 96),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1207 u32 32),Z5225,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u108 Z2278 108),Z5725,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u128 Z3246 128),(R Z7205 u28 28),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u108 Z576 108),Z4654,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R (R Z5349 u32 32) u90 90) u96 96),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u128 (R u108 Z2486 108) 128),(R Z6745 u68 68),(R u128 (R u108 Z2486 108) 128),(R u128 (R u108 Z2486 108) 128)⟩,⟨Z3469,(R Z7472 u52 52),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z751 71),Z4875,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1814 u100 100) u103 103),Z5461,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2664,(R Z6864 u68 68),Z2664,Z2664⟩,⟨Z3713,(R Z7736 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z268,(R (R Z3999 u32 32) u96 96),Z268,Z268⟩,⟨(R u85 Z1053 85),(R Z5141 u84 84),(R u85 Z1053 85),(R u85 Z1053 85)⟩,⟨(R u121 Z2115 121),(R (R Z5631 u32 32) u96 96),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2961 121),Z7071,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z443,(R (R Z4427 u32 32) u96 96),Z443,Z443⟩,⟨(R u121 Z1280 121),(R (R Z5246 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5815,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3319,Z7260,Z3319,Z3319⟩⟩,⟨⟨Z631,(R (R Z4738 u32 32) u96 96),Z631,Z631⟩,⟨Z1590,(R Z5376 u90 90),Z1590,Z1590⟩,⟨(R u121 Z2542 121),(R Z6766 u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3547,(R (R Z7529 u28 28) u52 52),Z3547,Z3547⟩⟩,⟨⟨Z802,(R Z4918 u84 84),Z802,Z802⟩,⟨Z1902,(R (R Z5515 u32 32) u96 96),Z1902,Z1902⟩,⟨(R (R (R Z2744 u21 21) u54 54) u61 61),Z6887,(R (R (R Z2744 u21 21) u54 54) u61 61),(R (R (R Z2744 u21 21) u54 54) u61 61)⟩,⟨Z3758,(R Z7767 u28 28),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4082,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u30 Z1090 30),(R Z5174 u84 84),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u108 Z2166 108),(R (R Z5647 u32 32) u96 96),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u121 Z3046 121),Z7121,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z491 u66 66) u90 90),(R (R Z4459 u32 32) u96 96),(R (R Z491 u66 66) u90 90),(R (R Z491 u66 66) u90 90)⟩,⟨Z1369,Z5288,Z1369,Z1369⟩,⟨Z2406,Z5852,Z2406,Z2406⟩,⟨Z3357,(R Z7355 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z657,(R (R Z4771 u32 32) u96 96),Z657,Z657⟩,⟨(R u1 Z1675 1),(R Z5396 u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u98 Z2602 98),(R (R Z6791 u52 52) u68 68),(R u98 Z2602 98),(R u98 Z2602 98)⟩,⟨Z3613,(R Z7591 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4982 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1954,Z5558,Z1954,Z1954⟩,⟨Z2838,Z6926,Z2838,Z2838⟩,⟨Z3803,Z7847,Z3803,Z3803⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41221 ok41221)
