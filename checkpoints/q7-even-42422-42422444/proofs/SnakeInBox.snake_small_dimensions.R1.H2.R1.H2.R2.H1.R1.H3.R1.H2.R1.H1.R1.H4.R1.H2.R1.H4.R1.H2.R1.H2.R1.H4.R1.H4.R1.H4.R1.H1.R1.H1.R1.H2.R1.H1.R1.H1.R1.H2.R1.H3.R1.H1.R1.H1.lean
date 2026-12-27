import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s35579 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3449251) (lf 155653) (lf 155653)) (node (lf 1433647) (lf 9150593972437638709312) (lf 1433647) (lf 1433647)) (node (lf 59928820162629) (lf 6272640657369000624136) (lf 59928820162629) (lf 59928820162629)) (lf 15906726061)) (node (node (lf 1695889) (lf 1638472) (lf 1695889) (lf 1695889)) (node (lf 1499191) (lf 8412724221582542372950) (lf 1499191) (lf 1499191)) (node (lf 121510330785941) (lf 882806691430170636) (lf 121510330785941) (lf 121510330785941)) (lf 7986667575)) (node (node (lf 3959676955) (lf 112160655638556) (lf 3959676955) (lf 3959676955)) (node (lf 106115691405487) (lf 1130525562193559572) (lf 106115691405487) (lf 106115691405487)) (node (lf 9150593986187843240136) (lf 107764488110112) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 3260687)) (node (node (lf 1400995) (lf 102266795671606) (lf 1400995) (lf 1400995)) (node (lf 8412670172896167502018) (lf 138001998348358) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 876643) (lf 972885284000301124) (lf 876643) (lf 876643)) (lf 3195211))) (node (node (node (lf 4630585349) (lf 102265050841116) (lf 4630585349) (lf 4630585349)) (node (lf 12819226795) (lf 8634031099575349706824) (lf 12819226795) (lf 12819226795)) (node (lf 1062970472097415308) (lf 891813890416492552) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 131957436268718)) (node (node (lf 9731940489) (lf 123159664394326) (lf 9731940489) (lf 9731940489)) (node (lf 105015642742935) (lf 136354743648356) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232641372183) (lf 7969687075554907602964) (lf 52232641372183) (lf 52232641372183)) (lf 1153058410315055288)) (node (node (lf 18143888187405) (lf 7084387488397454164012) (lf 18143888187405) (lf 18143888187405)) (node (lf 1441187618913386528) (lf 1130496975293464602) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 761941) (lf 882806693175001126) (lf 761941) (lf 761941)) (lf 3391773)) (node (node (lf 1368103) (lf 8265105215404137693238) (lf 1368103) (lf 1368103)) (node (lf 117661167575234) (lf 1130522266879852612) (lf 117661167575234) (lf 117661167575234)) (node (lf 1941733) (lf 7969876249829001691198) (lf 1941733) (lf 1941733)) (lf 3490133))) (node (node (node (lf 9664798852) (lf 116559775957036) (lf 9664798852) (lf 9664798852)) (node (lf 7583703057) (lf 8634031101774372962380) (lf 7583703057) (lf 7583703057)) (node (lf 16040714439) (lf 7969885227341442498568) (lf 16040714439) (lf 16040714439)) (lf 141303419363505)) (node (node (lf 14161207443) (lf 2031736) (lf 14161207443) (lf 14161207443)) (node (lf 34638576115739) (lf 138001058430984) (lf 34638576115739) (lf 34638576115739)) (node (lf 135804653068439) (lf 101165136347158) (lf 135804653068439) (lf 135804653068439)) (lf 17249018049)) (node (node (lf 990878240020267148) (lf 7822338316140471222316) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 13624713411) (lf 138002265882656) (lf 13624713411) (lf 13624713411)) (node (lf 1826911) (lf 999890383050244134) (lf 1826911) (lf 1826911)) (lf 3522861)) (node (node (lf 58827831877675) (lf 7822338323837052616762) (lf 58827831877675) (lf 58827831877675)) (node (lf 13490512069) (lf 1130534363252768862) (lf 13490512069) (lf 13490512069)) (lf 136355549839560) (lf 3473761))) (node (node (node (lf 95118293049477) (lf 128655343566906) (lf 95118293049477) (lf 95118293049477)) (node (lf 3959873587) (lf 131955086458956) (lf 3959873587) (lf 3959873587)) (node (lf 712787) (lf 7453151215494289850380) (lf 712787) (lf 712787)) (lf 2056419)) (node (node (lf 1252030385236402194) (lf 7084387479601361141788) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 4362575917) (lf 1130500272888872972) (lf 4362575917) (lf 4362575917)) (node (lf 66526963769429) (lf 972862187813208090) (lf 66526963769429) (lf 66526963769429)) (lf 3514795)) (node (node (lf 12819095703) (lf 8634085127377715462188) (lf 12819095703) (lf 12819095703)) (node (lf 97926681115943860034904068) (lf 138001058709546) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 53332689952801) (lf 7453367408067613327408) (lf 53332689952801) (lf 53332689952801)) (lf 3440961)) (node (node (lf 1053944578930204834) (lf 9150485886046581620800) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 12175328513094859710530) (lf 5682272789415183171592) (lf 12175328513094859710530) (lf 12175328513094859710530)) (lf 9224444022773874507946) (lf 3285391)))) (node (node (node (node (lf 548899) (lf 3187075) (lf 548899) (lf 548899)) (node (lf 7449485359) (lf 125357211287616) (lf 7449485359) (lf 7449485359)) (node (lf 100344827939107644646129676) (lf 7453232278088559411208) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 15906676941)) (node (node (lf 113261375897744) (lf 125358016593996) (lf 113261375897744) (lf 113261375897744)) (node (lf 11437260579116744491030) (lf 125358687682646) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 119311307415701) (lf 972878683977744396) (lf 119311307415701) (lf 119311307415701)) (lf 136356019486902)) (node (node (lf 102814874558611) (lf 116558702215196) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015911309487) (lf 1130494776001740822) (lf 105015911309487) (lf 105015911309487)) (node (lf 1117015867454570696) (lf 118759604551712) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3195157)) (node (node (lf 12013854883) (lf 7527172402059630149686) (lf 12013854883) (lf 12013854883)) (node (lf 8412670172895966150788) (lf 138003608961118) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15772442819) (lf 972886383511928902) (lf 15772442819) (lf 15772442819)) (lf 3440973))) (node (node (node (lf 9463472261) (lf 116558702215196) (lf 9463472261) (lf 9463472261)) (node (lf 16040583343) (lf 9150548940839411433544) (lf 16040583343) (lf 16040583343)) (node (lf 6376005711) (lf 999900281473581064) (lf 6376005711) (lf 6376005711)) (lf 131407344681134)) (node (node (lf 1204243) (lf 125359358771296) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925158) (lf 137999850315814) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441748119) (lf 972858889278324756) (lf 119311441748119) (lf 119311441748119)) (lf 892989)) (node (node (lf 51129505521677) (lf 7379562415175108132908) (lf 51129505521677) (lf 51129505521677)) (node (lf 141300197695665) (lf 1130511268944838682) (lf 141300197695665) (lf 141300197695665)) (node (lf 6510321741) (lf 972878685722574886) (lf 6510321741) (lf 6510321741)) (lf 3244321)) (node (node (lf 450599) (lf 123157516910646) (lf 450599) (lf 450599)) (node (lf 44535120453701) (lf 138001997496390) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449665575) (lf 972881979022901310) (lf 7449665575) (lf 7449665575)) (lf 3277145))) (node (node (node (lf 13422952585) (lf 131952938975276) (lf 13422952585) (lf 13422952585)) (node (lf 132504104607919) (lf 8265105227498765598796) (lf 132504104607919) (lf 132504104607919)) (node (lf 53331750395977) (lf 999873890375827464) (lf 53331750395977) (lf 53331750395977)) (lf 958563)) (node (node (lf 1220629) (lf 7527046286976412385308) (lf 1220629) (lf 1220629)) (node (lf 11584834534455804051482) (lf 1130514566271811592) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 9076798002144061571222) (lf 7305703369191469744150) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1157561459784024256)) (node (node (lf 2214846487) (lf 8633995055385167888428) (lf 2214846487) (lf 2214846487)) (node (lf 14161600707) (lf 1130496976098770982) (lf 14161600707) (lf 14161600707)) (node (lf 12913153249393488019486) (lf 855785096081817648) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3522871)) (node (node (lf 10994736881380318609451) (lf 8265096210403906191418) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 13490512009) (lf 6124949611188743929864) (lf 13490512009) (lf 13490512009)) (lf 61030076604459) (lf 3391845))) (node (node (node (lf 774704907479523460) (lf 116561118134336) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1466531) (lf 9150548947436481200212) (lf 1466531) (lf 1466531)) (node (lf 14295916691) (lf 8781316788803793485836) (lf 14295916691) (lf 14295916691)) (lf 1859763)) (node (node (lf 10256777044239291965458) (lf 102265050841116) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1564735) (lf 1130514566540247052) (lf 1564735) (lf 1564735)) (node (lf 12691900407449987498056) (lf 891813891624452122) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3227913)) (node (node (lf 35736342749213) (lf 8855464070661142249516) (lf 35736342749213) (lf 35736342749213)) (node (lf 117111747289283) (lf 1130514568553513002) (lf 117111747289283) (lf 117111747289283)) (node (lf 12986944727638820388896) (lf 8191246178216592326704) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3547567)) (node (node (lf 11068532865974057410602) (lf 8412634137495366893632) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 129206509461699) (lf 7305586267904576503816) (lf 129206509461699) (lf 129206509461699)) (lf 7315742797) (lf 3408241)))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 1597573) (lf 1597573)) (node (lf 4228243495) (lf 131954281152576) (lf 4228243495) (lf 4228243495)) (node (lf 130305886871693) (lf 6494019600652427411464) (lf 130305886871693) (lf 130305886871693)) (lf 7584211051)) (node (node (lf 3288473613) (lf 1671244) (lf 3288473613) (lf 3288473613)) (node (lf 101717107957911) (lf 125359358771296) (lf 101717107957911) (lf 101717107957911)) (node (lf 972894631594852500) (lf 909804095912099852) (lf 972894631594852500) (lf 972894631594852500)) (lf 1693419988264583256)) (node (node (lf 102265051635858) (lf 8855464061865049227292) (lf 102265051635858) (lf 102265051635858)) (node (lf 864796144299262110) (lf 1130507970141470742) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6376022043) (lf 999903577189629984) (lf 6376022043) (lf 6376022043)) (lf 3211543)) (node (node (lf 1417379) (lf 7896125297933001785398) (lf 1417379) (lf 1417379)) (node (lf 5839069255) (lf 1130514569895690302) (lf 5839069255) (lf 5839069255)) (node (lf 59930162520133) (lf 999910180299456586) (lf 59930162520133) (lf 59930162520133)) (lf 3211601))) (node (node (node (lf 10000375941) (lf 128653330300956) (lf 10000375941) (lf 10000375941)) (node (lf 4362477615) (lf 125357748158536) (lf 4362477615) (lf 4362477615)) (node (lf 7449731147) (lf 855758701360300040) (lf 7449731147) (lf 7449731147)) (lf 62129722499121)) (node (node (lf 5570207763) (lf 1835104) (lf 5570207763) (lf 5570207763)) (node (lf 9076653868811560468630) (lf 1130480481410842632) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804250415303) (lf 891813891221798932) (lf 135804250415303) (lf 135804250415303)) (lf 2056429)) (node (node (lf 85837127663781805736230924) (lf 9150449846254446313516) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 140750441922736) (lf 1130525562596212762) (lf 140750441922736) (lf 140750441922736)) (node (lf 6241755165) (lf 7305793449980110340134) (lf 6241755165) (lf 6241755165)) (lf 3457321)) (node (node (lf 12215181474) (lf 136351656640566) (lf 12215181474) (lf 12215181474)) (node (lf 44535120453641) (lf 138002265931850) (lf 44535120453641) (lf 44535120453641)) (node (lf 16712081637) (lf 8781623061066245931070) (lf 16712081637) (lf 16712081637)) (lf 3440987))) (node (node (node (lf 42334217805837) (lf 125356540198966) (lf 42334217805837) (lf 42334217805837)) (node (lf 132504104607889) (lf 123158993305676) (lf 132504104607889) (lf 132504104607889)) (node (lf 101553310987325458780586000) (lf 666609712812425228) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 974899)) (node (node (lf 117108525670547) (lf 9150359765465805717532) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015911211163) (lf 1130534357481406472) (lf 105015911211163) (lf 105015911211163)) (node (lf 1777753) (lf 7305793441184017317910) (lf 1777753) (lf 1777753)) (lf 3219847)) (node (node (lf 4228112411) (lf 7896161321232462676012) (lf 4228112411) (lf 4228112411)) (node (lf 8338874188302428700867) (lf 1130507971215212582) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1008928926440472734) (lf 101166881570864) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3309885)) (node (node (lf 102815948431523) (lf 117660227125306) (lf 102815948431523) (lf 102815948431523)) (node (lf 14564270217) (lf 630578719991365640) (lf 14564270217) (lf 14564270217)) (lf 131407411962059) (lf 3539301))) (node (node (node (lf 918828892453707908) (lf 1572928) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12282388627) (lf 123159530176596) (lf 12282388627) (lf 12282388627)) (node (lf 1744981) (lf 7969687071156861091852) (lf 1744981) (lf 1744981)) (lf 958565)) (node (node (lf 100066162565266) (lf 9150449837458353291292) (lf 100066162565266) (lf 100066162565266)) (node (lf 35738356211759) (lf 1130485979774369812) (lf 35738356211759) (lf 35738356211759)) (node (lf 136903762043093) (lf 101166210138144) (lf 136903762043093) (lf 136903762043093)) (lf 3178765)) (node (node (lf 10625756950164884652048) (lf 9150638997438796218412) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 125907840344261) (lf 138001058758704) (lf 125907840344261) (lf 125907840344261)) (node (lf 123709958095064) (lf 999895880608383024) (lf 123709958095064) (lf 123709958095064)) (lf 3342661)) (node (node (lf 11879686315) (lf 8265096213702441074752) (lf 11879686315) (lf 11879686315)) (node (lf 128656686547147) (lf 6125012661583527231496) (lf 128656686547147) (lf 128656686547147)) (lf 7584194605) (lf 3359091)))) (node (node (node (node (lf 106663500726404) (lf 3539325) (lf 106663500726404) (lf 106663500726404)) (node (lf 11879702695) (lf 9150503904843137646664) (lf 11879702695) (lf 11879702695)) (node (lf 990904631520952460) (lf 792708306576998408) (lf 990904631520952460) (lf 990904631520952460)) (lf 13503521126143666798638)) (node (node (lf 5435957257) (lf 128657088397396) (lf 5435957257) (lf 5435957257)) (node (lf 101717107859607) (lf 136354475212896) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232775721031) (lf 8191327223218675843084) (lf 52232775721031) (lf 52232775721031)) (lf 16712130745)) (node (node (lf 18143888236557) (lf 131951865233436) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738356260897) (lf 1130525562327777302) (lf 35738356260897) (lf 35738356260897)) (node (lf 1558297154291384346) (lf 999917870841004064) (lf 1558297154291384346) (lf 1558297154291384346)) (lf 3162395)) (node (node (lf 1876141) (lf 9150503894947532996662) (lf 1876141) (lf 1876141)) (node (lf 118211393167559) (lf 1130534361105285182) (lf 118211393167559) (lf 118211393167559)) (node (lf 1603345246266892356) (lf 1071975470918910040) (lf 1603345246266892356) (lf 1603345246266892356)) (lf 3375445))) (node (node (node (lf 13221666949) (lf 102266124582956) (lf 13221666949) (lf 13221666949)) (node (lf 7583703085) (lf 136352864600136) (lf 7583703085) (lf 7583703085)) (node (lf 13893198023) (lf 7453367386077380771848) (lf 13893198023) (lf 13893198023)) (lf 16175194349)) (node (node (lf 12013707411) (lf 131957099724906) (lf 12013707411) (lf 12013707411)) (node (lf 16711688377) (lf 137997836353544) (lf 16711688377) (lf 16711688377)) (node (lf 122609976631447) (lf 909808493958610964) (lf 122609976631447) (lf 122609976631447)) (lf 1941725)) (node (node (lf 121506572181645) (lf 8265042159511796252716) (lf 121506572181645) (lf 121506572181645)) (node (lf 5033730115) (lf 138000520839200) (lf 5033730115) (lf 5033730115)) (node (lf 14832804045) (lf 891803991053746214) (lf 14832804045) (lf 14832804045)) (lf 3260715)) (node (node (lf 19864616998) (lf 105565599039546) (lf 19864616998) (lf 19864616998)) (node (lf 48933166948361) (lf 138003205521488) (lf 48933166948361) (lf 48933166948361)) (node (lf 16644964580) (lf 8781560015069509140550) (lf 16644964580) (lf 16644964580)) (lf 3318163))) (node (node (node (lf 9887797121271134814221) (lf 112162668904506) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 8855301943827497320592) (lf 125358016593996) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 101553901350691461164236816) (lf 828743704692031500) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 2056439)) (node (node (lf 14295474325) (lf 7527091322972686172188) (lf 14295474325) (lf 14295474325)) (node (lf 1126002723126591642) (lf 137998104789004) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 53332287348809) (lf 972859988790345750) (lf 53332287348809) (lf 53332287348809)) (lf 3318163)) (node (node (lf 6375858207) (lf 8855392013067104190508) (lf 6375858207) (lf 6375858207)) (node (lf 55531042054213) (lf 137999850012710) (lf 55531042054213) (lf 55531042054213)) (node (lf 122609909481630) (lf 7453340386469849055280) (lf 122609909481630) (lf 122609909481630)) (lf 3309887)) (node (node (lf 129205167022243) (lf 131953878499386) (lf 129205167022243) (lf 129205167022243)) (node (lf 58829040083011) (lf 7231790284410349322248) (lf 58829040083011) (lf 58829040083011)) (lf 9224444023324234498250) (lf 3391851))) (node (node (node (lf 647199) (lf 123158724870216) (lf 647199) (lf 647199)) (node (lf 12416606357) (lf 8855491114249139077204) (lf 12416606357) (lf 12416606357)) (node (lf 102762974726248130400632852) (lf 972854491231813644) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8121147479)) (node (node (lf 963870386419851410) (lf 7822338307344378200092) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 11732417495893935505438) (lf 1130496974890811412) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 123709622493385) (lf 855780690384781344) (lf 123709622493385) (lf 123709622493385)) (lf 3326221)) (node (node (lf 2886000675) (lf 7084387493895012302902) (lf 2886000675) (lf 2886000675)) (node (lf 125907571875973) (lf 138000521101360) (lf 125907571875973) (lf 125907571875973)) (node (lf 140752589652184) (lf 999903583229689918) (lf 140752589652184) (lf 140752589652184)) (lf 3260743)) (node (node (lf 15906250925) (lf 116561118134336) (lf 15906250925) (lf 15906250925)) (node (lf 44535388921925) (lf 882780298318970888) (lf 44535388921925) (lf 44535388921925)) (lf 110016382146554406048989228) (lf 3252619))))) (node (node (node (node (node (lf 548869) (lf 3473785) (lf 548869) (lf 548869)) (node (lf 3288719403) (lf 123158187999296) (lf 3288719403) (lf 3288719403)) (node (lf 44535388872717) (lf 828753600028393480) (lf 44535388872717) (lf 44535388872717)) (lf 16175177957)) (node (node (lf 1433759) (lf 116561923440716) (lf 1433759) (lf 1433759)) (node (lf 34638307680295) (lf 8634085150467459645526) (lf 34638307680295) (lf 34638307680295)) (node (lf 117112149942421) (lf 891813890684928012) (lf 117112149942421) (lf 117112149942421)) (lf 16712130775)) (node (node (lf 3959644179) (lf 8265096193911231774748) (lf 3959644179) (lf 3959644179)) (node (lf 106115691405471) (lf 1130534358286712852) (lf 106115691405471) (lf 106115691405471)) (node (lf 1008925627905638600) (lf 108863999754272) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3293455)) (node (node (lf 1466531) (lf 7379562420672666271798) (lf 1466531) (lf 1466531)) (node (lf 7822338331541218279556) (lf 138002266783818) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15772459235) (lf 999906881764573252) (lf 15772459235) (lf 15772459235)) (lf 3244363))) (node (node (node (lf 1409392645) (lf 105563585773596) (lf 1409392645) (lf 1409392645)) (node (lf 16040452267) (lf 9150539933640156676168) (lf 16040452267) (lf 16040452267)) (node (lf 1695823) (lf 909828288926007304) (lf 1695823) (lf 1695823)) (lf 1080995317913600174)) (node (node (lf 11879456909) (lf 125358687682646) (lf 11879456909) (lf 11879456909)) (node (lf 135802505322663) (lf 131957099724906) (lf 135802505322663) (lf 135802505322663)) (node (lf 103367511432038939215151126) (lf 747678904554356756) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2056427)) (node (node (lf 33537319477269) (lf 8412553061706957799468) (lf 33537319477269) (lf 33537319477269)) (node (lf 106115691389105) (lf 1130500273828397082) (lf 106115691389105) (lf 106115691389105)) (node (lf 761933) (lf 891813892429758502) (lf 761933) (lf 761933)) (lf 3490077)) (node (node (lf 3691307043) (lf 8412679167994082541622) (lf 3691307043) (lf 3691307043)) (node (lf 117661570236615) (lf 1130525565414785092) (lf 117661570236615) (lf 117661570236615)) (node (lf 1876165) (lf 8781532989073698357310) (lf 1876165) (lf 1876165)) (lf 3490135))) (node (node (node (lf 109960827576452) (lf 117659287601196) (lf 109960827576452) (lf 109960827576452)) (node (lf 91882494649641645491191824) (lf 8855392030659290234956) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 16040845519) (lf 909801896888844296) (lf 16040845519) (lf 16040845519)) (lf 16175177905)) (node (node (lf 12013756563) (lf 6862963500321660567580) (lf 12013756563) (lf 12013756563)) (node (lf 34638576050203) (lf 1130507969201946632) (lf 34638576050203) (lf 34638576050203)) (node (lf 135804116066455) (lf 855766396733489174) (lf 135804116066455) (lf 135804116066455)) (lf 17248952545)) (node (node (lf 120956816359564) (lf 7896125292435443646508) (lf 120956816359564) (lf 120956816359564)) (node (lf 14161584323) (lf 16844980256) (lf 14161584323) (lf 14161584323)) (node (lf 6510338135) (lf 828759099868315690) (lf 6510338135) (lf 6510338135)) (lf 3309873)) (node (node (lf 58827831894059) (lf 7896125300132025040954) (lf 58827831894059) (lf 58827831894059)) (node (lf 110514274869385) (lf 5460866824533992112136) (lf 110514274869385) (lf 110514274869385)) (lf 1925227) (lf 3490145))) (node (node (node (lf 112710479093893) (lf 131953878499386) (lf 112710479093893) (lf 112710479093893)) (node (lf 3691405347) (lf 136353133035596) (lf 3691405347) (lf 3691405347)) (node (lf 5839151123) (lf 666609716033650700) (lf 5839151123) (lf 5839151123)) (lf 2056403)) (node (node (lf 1252047977422446610) (lf 7527109337371195686940) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 4362575901) (lf 138001058463756) (lf 4362575901) (lf 4362575901)) (node (lf 66526426865737) (lf 828753601236353050) (lf 66526426865737) (lf 66526426865737)) (lf 3547567)) (node (node (lf 14966579351) (lf 8855446056262632734764) (lf 14966579351) (lf 14966579351)) (node (lf 112713432342723) (lf 1130507971483648042) (lf 112713432342723) (lf 112713432342723)) (node (lf 53332287299617) (lf 882802289357127728) (lf 53332287299617) (lf 53332287299617)) (lf 3473729)) (node (node (lf 1053944579064422562) (lf 109964048269376) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 113813212455107) (lf 675614713043927048) (lf 113813212455107) (lf 113813212455107)) (lf 1941613) (lf 3309935)))) (node (node (node (node (lf 1161964990027153412) (lf 3219847) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 3154468903) (lf 8855491103254022799424) (lf 3154468903) (lf 3154468903)) (node (lf 100344827939109294114897932) (lf 747672310303211528) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 15906480301)) (node (node (lf 1187857) (lf 128656551526476) (lf 1187857) (lf 1187857)) (node (lf 11437512784544503578662) (lf 128657222615126) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 121510330671253) (lf 999900281742016524) (lf 121510330671253) (lf 121510330671253)) (lf 2039929)) (node (node (lf 837756402579759250) (lf 117658213859356) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 105015911309471) (lf 1130496975025029142) (lf 105015911309471) (lf 105015911309471)) (node (lf 1117015867454554312) (lf 122058139484192) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3227925)) (node (node (lf 15235080355) (lf 7896107283534492270646) (lf 15235080355) (lf 15235080355)) (node (lf 8412670172896167501956) (lf 138004682702958) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15772442787) (lf 999907981276201030) (lf 15772442787) (lf 15772442787)) (lf 3457357))) (node (node (node (lf 10000343173) (lf 117658213859356) (lf 10000343173) (lf 10000343173)) (node (lf 8781505959783715651750) (lf 117661166649416) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7449747535) (lf 1071957875511640072) (lf 7449747535) (lf 7449747535)) (lf 1974385)) (node (node (lf 1543675923) (lf 128657893703776) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925142) (lf 138000118751274) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610110881991) (lf 828753600833699860) (lf 122610110881991) (lf 122610110881991)) (lf 761917)) (node (node (lf 85837127663781805736280084) (lf 7822284272944942678060) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 106115624272048) (lf 1130512368456482842) (lf 106115624272048) (lf 106115624272048)) (node (lf 6510321693) (lf 999900283486847014) (lf 6510321693) (lf 6510321693)) (lf 3277089)) (node (node (lf 100617059360931) (lf 125356540198966) (lf 100617059360931) (lf 100617059360931)) (node (lf 48933166964805) (lf 1130522267014070342) (lf 48933166964805) (lf 48933166964805)) (node (lf 1612353545167454278) (lf 999903577189777470) (lf 1612353545167454278) (lf 1612353545167454278)) (lf 3342681))) (node (node (node (lf 109960827576452) (lf 136350985551916) (lf 109960827576452) (lf 109960827576452)) (node (lf 106114751766673) (lf 117661435084876) (lf 106114751766673) (lf 106114751766673)) (node (lf 62127843418185) (lf 8191327221019652587528) (lf 62127843418185) (lf 62127843418185)) (lf 958547)) (node (node (lf 1243008891726479364) (lf 7822194192156302082076) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 11584825526706189451290) (lf 137997836746760) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 9076770979996205891734) (lf 8191147084731138834454) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3162371)) (node (node (lf 4228128799) (lf 8855355984270085161004) (lf 4228128799) (lf 4228128799)) (node (lf 15235342531) (lf 1130500274633703462) (lf 15235342531) (lf 15235342531)) (node (lf 123710025162959) (lf 882806693846089776) (lf 123710025162959) (lf 123710025162959)) (lf 3359035)) (node (node (lf 10994736881380318601250) (lf 8412670162993851039802) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 14564270277) (lf 7231754255613330292744) (lf 14564270277) (lf 14564270277)) (lf 13355938164705535475786) (lf 3424613))) (node (node (node (lf 918820095555379332) (lf 123158187999296) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1466515) (lf 117661971955796) (lf 1466515) (lf 1466515)) (node (lf 14430134467) (lf 6125012663782550487052) (lf 14430134467) (lf 14430134467)) (lf 1728691)) (node (node (lf 118208171532435) (lf 7379562406379015110684) (lf 118208171532435) (lf 118208171532435)) (node (lf 35738356244535) (lf 137998105182220) (lf 35738356244535) (lf 35738356244535)) (node (lf 12691900407449987481672) (lf 101165405175834) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 3260681)) (node (node (lf 53330676293661) (lf 9150611975841031946284) (lf 53330676293661) (lf 53330676293661)) (node (lf 125907840311491) (lf 138000118448170) (lf 125907840311491) (lf 125907840311491)) (node (lf 123710025212121) (lf 909823887121399856) (lf 123710025212121) (lf 123710025212121)) (lf 3178821)) (node (node (lf 90673421238059478307651596) (lf 9150503900445091135552) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1053955576194228418) (lf 675614716265152520) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 7315742765) (lf 3441009)))) (node (node (node (node (lf 1335443) (lf 3441021) (lf 1335443) (lf 1335443)) (node (lf 7449468967) (lf 136352327729216) (lf 7449468967) (lf 7449468967)) (node (lf 121509793800333) (lf 828755799051681800) (lf 121509793800333) (lf 121509793800333)) (lf 7584210991)) (node (node (lf 5435957261) (lf 117661971955796) (lf 5435957261) (lf 5435957261)) (node (lf 105015777091751) (lf 8855491120846208843872) (lf 105015777091751) (lf 105015777091751)) (node (lf 990909030104334484) (lf 8781559983183671934988) (lf 990909030104334484) (lf 990909030104334484)) (lf 206716307144792)) (node (node (lf 102265185853586) (lf 125354795368476) (lf 102265185853586) (lf 102265185853586)) (node (lf 864796144030826654) (lf 1130512368188047382) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6375956507) (lf 891820483057057824) (lf 6375956507) (lf 6375956507)) (lf 3227927)) (node (node (lf 15369347235) (lf 8265060179407863906358) (lf 15369347235) (lf 15369347235)) (node (lf 12027664488512367419458) (lf 138001460625470) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 13134604257418382426180) (lf 118759604551760) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3244369))) (node (node (node (lf 1155205) (lf 131951865233436) (lf 1155205) (lf 1155205)) (node (lf 7583703087) (lf 9150639012831959007304) (lf 7583703087) (lf 7583703087)) (node (lf 6375989319) (lf 7969849198544423469064) (lf 6375989319) (lf 6375989319)) (lf 1657386792662171728)) (node (node (lf 1812127763) (lf 128658162139236) (lf 1812127763) (lf 1812127763)) (node (lf 12953526455) (lf 1130484879457419272) (lf 12953526455) (lf 12953526455)) (node (lf 119311441649815) (lf 101165002522644) (lf 119311441649815) (lf 119311441649815)) (lf 2056413)) (node (node (lf 86322065875085) (lf 105564659515436) (lf 86322065875085) (lf 86322065875085)) (node (lf 140750441873584) (lf 1130534358689366042) (lf 140750441873584) (lf 140750441873584)) (node (lf 15101305045) (lf 7453367402570055188518) (lf 15101305045) (lf 15101305045)) (lf 3522857)) (node (node (lf 12215238823) (lf 7379562422871689527354) (lf 12215238823) (lf 12215238823)) (node (lf 48933166964745) (lf 1130522267282505802) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175112393) (lf 891820483728162884) (lf 16175112393) (lf 16175112393)) (lf 3473755))) (node (node (node (lf 9887652997286160605188) (lf 1490998) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 864788446912544912) (lf 8634103159368411021388) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 101553901283135817486237712) (lf 6124985642184786214924) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 811091)) (node (node (lf 14295408787) (lf 94568469331996) (lf 14295408787) (lf 14295408787)) (node (lf 102816351084699) (lf 1130484879725854732) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332287348821) (lf 882787995705966614) (lf 53332287348821) (lf 53332287348821)) (lf 3227907)) (node (node (lf 6375596059) (lf 8265096202707324796972) (lf 6375596059) (lf 6375596059)) (node (lf 1613893) (lf 1130511269750145062) (lf 1613893) (lf 1613893)) (node (lf 123160269340830) (lf 972878686393663536) (lf 123160269340830) (lf 123160269340830)) (lf 3162431)) (node (node (lf 129204227498147) (lf 123157785346106) (lf 129204227498147) (lf 129204227498147)) (node (lf 972888033719779464) (lf 5682263782215928414216) (lf 972888033719779464) (lf 972888033719779464)) (lf 131407411962027) (lf 3359079))) (node (node (node (lf 253969) (lf 112163608428616) (lf 253969) (lf 253969)) (node (lf 12550824099) (lf 8634103163766457532500) (lf 12550824099) (lf 12550824099)) (node (lf 51133264076821) (lf 747674506507845644) (lf 51133264076821) (lf 51133264076821)) (lf 958549)) (node (node (lf 117658348609682) (lf 105563585773596) (lf 117658348609682) (lf 117658348609682)) (node (lf 35738356211743) (lf 1130488178797658132) (lf 35738356211743) (lf 35738356211743)) (node (lf 123709622509769) (lf 91264834125856) (lf 123709622509769) (lf 123709622509769)) (lf 3195149)) (node (node (lf 87046201075363972919820304) (lf 128654404042796) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 112713432342661) (lf 1130507971886301232) (lf 112713432342661) (lf 112713432342661)) (node (lf 1153045214564942040) (lf 8191327243009885143088) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3162439)) (node (node (lf 97318390292621) (lf 8412670166292385923136) (lf 97318390292621) (lf 97318390292621)) (node (lf 128656552321218) (lf 7969687068957837836296) (lf 128656552321218) (lf 128656552321218)) (lf 7315693645) (lf 3391859)))) (node (node (node (node (lf 1089541) (lf 3383707) (lf 1089541) (lf 1089541)) (node (lf 12819243183) (lf 112163608428616) (lf 12819243183) (lf 12819243183)) (node (lf 1062962225558880396) (lf 7969786148149640167432) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 132507192090831)) (node (node (lf 3288604689) (lf 131955623329876) (lf 3288604689) (lf 3288604689)) (node (lf 135802102669479) (lf 8855491123045232099428) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232775720983) (lf 6125012668180596998164) (lf 52232775720983) (lf 52232775720983)) (lf 17249018073)) (node (node (lf 33537319477275) (lf 136349911810076) (lf 33537319477275) (lf 33537319477275)) (node (lf 35738356162593) (lf 1130534358420930582) (lf 35738356162593) (lf 35738356162593)) (node (lf 1558296054108602394) (lf 828755801064947750) (lf 1558296054108602394) (lf 1558296054108602394)) (lf 3195163)) (node (node (lf 15369347205) (lf 112162400469046) (lf 15369347205) (lf 15369347205)) (node (lf 118211393151171) (lf 1130512371275055172) (lf 118211393151171) (lf 118211393151171)) (node (lf 1876195) (lf 1071978769453793374) (lf 1876195) (lf 1876195)) (lf 3391829))) (node (node (node (lf 1613957) (lf 105564659515436) (lf 1613957) (lf 1613957)) (node (lf 62126769446957) (lf 7896161338824648720460) (lf 62126769446957) (lf 62126769446957)) (node (lf 14966972619) (lf 882780299124572168) (lf 14966972619) (lf 14966972619)) (lf 132507192107185)) (node (node (lf 14161191059) (lf 136355146301546) (lf 14161191059) (lf 14161191059)) (node (lf 136352328261814) (lf 1130494775062216712) (lf 136352328261814) (lf 136352328261814)) (node (lf 118211661586583) (lf 8191264177221939052564) (lf 118211661586583) (lf 118211661586583)) (lf 140754267504860)) (node (node (lf 86321998758028) (lf 8633977040986658373676) (lf 86321998758028) (lf 86321998758028)) (node (lf 5033746499) (lf 16845832224) (lf 5033746499) (lf 5033746499)) (node (lf 14832803997) (lf 909818389563260966) (lf 14832803997) (lf 14832803997)) (lf 3309867)) (node (node (lf 19864616968) (lf 7822320309438543102010) (lf 19864616968) (lf 19864616968)) (node (lf 48933703852041) (lf 138003608223824) (lf 48933703852041) (lf 48933703852041)) (node (lf 16107995336) (lf 972886377069412422) (lf 16107995336) (lf 16107995336)) (lf 3375457))) (node (node (node (lf 95118293082253) (lf 116560715481146) (lf 95118293082253) (lf 95118293082253)) (node (lf 1080969475564880016) (lf 8855491109851092566092) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1728595) (lf 7010429357724455305228) (lf 1728595) (lf 1728595)) (lf 2023651)) (node (node (lf 14295408773) (lf 8412535038512355262492) (lf 14295408773) (lf 14295408773)) (node (lf 4362575931) (lf 1130494775330652172) (lf 4362575931) (lf 4362575931)) (node (lf 66526963769431) (lf 747682203089240090) (lf 66526963769431) (lf 66526963769431)) (lf 3350935)) (node (node (lf 10671579287) (lf 9150539918246993887276) (lf 10671579287) (lf 10671579287)) (node (lf 55531042086981) (lf 1130525563401519142) (lf 55531042086981) (lf 55531042086981)) (node (lf 1843297) (lf 8191210149419573297200) (lf 1843297) (lf 1843297)) (lf 3350935)) (node (node (lf 837765199746654370) (lf 136351925076026) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 7181279307) (lf 7305577260705321746440) (lf 7181279307) (lf 7181279307)) (lf 9224444023324234498218) (lf 3441003))) (node (node (node (lf 1216014783430770704) (lf 128656283091016) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 1466517) (lf 128657088397396) (lf 1466517) (lf 1466517)) (node (lf 121510599237843) (lf 828753600296828940) (lf 121510599237843) (lf 121510599237843)) (lf 8121147447)) (node (node (lf 1269787) (lf 8265060165114212745244) (lf 1269787) (lf 1269787)) (node (lf 11732417495893667069982) (lf 1130500273425743892) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 136904298930389) (lf 96762392346656) (lf 136904298930389) (lf 136904298930389)) (lf 3162383)) (node (node (lf 3422904355) (lf 7379535399074901999670) (lf 3422904355) (lf 3422904355)) (node (lf 125908377247941) (lf 1130525564072607792) (lf 125908377247941) (lf 125908377247941)) (node (lf 1859683) (lf 891820490707484740) (lf 1859683) (lf 1859683)) (lf 3342663)) (node (node (lf 130304007577741) (lf 8265105220901695832128) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535388921869) (lf 891787497707929608) (lf 44535388921869) (lf 44535388921869)) (lf 16175177963) (lf 3375481))))) (node (node (node (node (node (lf 286739) (lf 3506553) (lf 286739) (lf 286739)) (node (lf 3288719399) (lf 8634103152771341254720) (lf 3288719399) (lf 3288719399)) (node (lf 100344827939109294114947140) (lf 7231871349203642138632) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16175177933)) (node (node (lf 1695903) (lf 117661435084876) (lf 1695903) (lf 1695903)) (node (lf 34638307581975) (lf 9150593984532266614870) (lf 34638307581975) (lf 34638307581975)) (node (lf 121510599237829) (lf 909828289194442764) (lf 121510599237829) (lf 121510599237829)) (lf 16712130743)) (node (node (lf 10404224882845128286226) (lf 8634031075386093895708) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 106115691372719) (lf 1130488178931875862) (lf 106115691372719) (lf 106115691372719)) (node (lf 1117015867454570708) (lf 111063023042592) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3326223)) (node (node (lf 1859747) (lf 8412580088802280210486) (lf 1859747) (lf 1859747)) (node (lf 8412634141899923931268) (lf 16845832272) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369789635) (lf 909835988728627270) (lf 15369789635) (lf 15369789635)) (lf 3375437))) (node (node (node (lf 4630618117) (lf 109961632350236) (lf 4630618117) (lf 4630618117)) (node (lf 12819226791) (lf 116561655005256) (lf 12819226791) (lf 12819226791)) (node (lf 5436465227) (lf 101164197216264) (lf 5436465227) (lf 5436465227)) (lf 1080995317913600174)) (node (node (lf 11879456905) (lf 136353804124246) (lf 11879456905) (lf 11879456905)) (node (lf 135802505322647) (lf 136355146301546) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610110882003) (lf 101165002129428) (lf 122610110882003) (lf 122610110882003)) (lf 2056379)) (node (node (lf 51129505521685) (lf 8633913990591875072044) (lf 51129505521685) (lf 51129505521685)) (node (lf 141300197744825) (lf 138001058578458) (lf 141300197744825) (lf 141300197744825)) (node (lf 761885) (lf 909828290939273254) (lf 761885) (lf 761885)) (lf 3178785)) (node (node (lf 3691372583) (lf 117659958689846) (lf 3691372583) (lf 3691372583)) (node (lf 117661570228418) (lf 1130534361507938372) (lf 117661570228418) (lf 117661570228418)) (node (lf 7449894983) (lf 891817185193279550) (lf 7449894983) (lf 7449894983)) (lf 3178841))) (node (node (node (lf 109960827576452) (lf 123156845821996) (lf 109960827576452) (lf 109960827576452)) (node (lf 106114751783085) (lf 9150539935839179931724) (lf 106114751783085) (lf 106114751783085)) (node (lf 1071978770998051014) (lf 7969903241739952013320) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 17248952497)) (node (node (lf 14161240211) (lf 7084324429206577840156) (lf 14161240211) (lf 14161240211)) (node (lf 32439015923739) (lf 1130511267736879112) (lf 32439015923739) (lf 32439015923739)) (node (lf 9076798002144061571270) (lf 999881586956828694) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 17248952513)) (node (node (lf 1302559) (lf 8265060173910305767468) (lf 1302559) (lf 1302559)) (node (lf 15235326147) (lf 138003608223776) (lf 15235326147) (lf 15235326147)) (node (lf 6510338127) (lf 999900283755282474) (lf 6510338127) (lf 6510338127)) (lf 3359031)) (node (node (lf 10994520702001000833058) (lf 8412634134196832010298) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 14564270279) (lf 5682227753418909384712) (lf 14564270279) (lf 14564270279)) (lf 61030211084331) (lf 3514795))) (node (node (node (lf 112711552835717) (lf 1523770) (lf 112711552835717) (lf 112711552835717)) (node (lf 1499315) (lf 8265105231896812109908) (lf 1499315) (lf 1499315)) (node (lf 14430150867) (lf 7969660049559096819724) (lf 14430150867) (lf 14430150867)) (lf 2056371)) (node (node (lf 1252047979033059346) (lf 8412553052910864777244) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 4094009373) (lf 1130507969470382092) (lf 4094009373) (lf 4094009373)) (node (lf 66526963769417) (lf 828759098794573850) (lf 66526963769417) (lf 66526963769417)) (lf 3178761)) (node (node (lf 14966841503) (lf 123156845821996) (lf 14966841503) (lf 14966841503)) (node (lf 117111478853827) (lf 1130511270018580522) (lf 117111478853827) (lf 117111478853827)) (node (lf 12986944728738600517712) (lf 7969876242132420296752) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3506497)) (node (node (lf 1417261) (lf 7896125303430559924288) (lf 1417261) (lf 1417261)) (node (lf 129206509478091) (lf 828744803935240200) (lf 129206509478091) (lf 129206509478091)) (lf 7584194667) (lf 3342703)))) (node (node (node (node (lf 1204357) (lf 3375485) (lf 1204357) (lf 1204357)) (node (lf 4228243499) (lf 9150639008433912496192) (lf 4228243499) (lf 4228243499)) (node (lf 112713566560397) (lf 7969741112153366380552) (lf 112713566560397) (lf 112713566560397)) (lf 8855504637150434525356)) (node (node (lf 1140957193) (lf 131955086458956) (lf 1140957193) (lf 1140957193)) (node (lf 11437512780695877238806) (lf 131955757547606) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 990910679573217476) (lf 7453340366678639755276) (lf 990910679573217476) (lf 990910679573217476)) (lf 1693419988264583256)) (node (node (lf 86871888846994) (lf 8634085118581622439964) (lf 86871888846994) (lf 86871888846994)) (node (lf 864796144299327662) (lf 1130500273559961622) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 6376103963) (lf 104458973855776) (lf 6376103963) (lf 6376103963)) (lf 3277077)) (node (node (lf 12013887651) (lf 109963377180726) (lf 12013887651) (lf 12013887651)) (node (lf 1630279) (lf 1130511271360757822) (lf 1630279) (lf 1630279)) (node (lf 1053967672365564066) (lf 1071965575314260038) (lf 1053967672365564066) (lf 1053967672365564066)) (lf 3490125))) (node (node (node (lf 1122437) (lf 123155772080156) (lf 1122437) (lf 1122437)) (node (lf 1450033) (lf 9150593976835685220424) (lf 1450033) (lf 1450033)) (node (lf 5302214727) (lf 7231979435594699227144) (lf 5302214727) (lf 5302214727)) (lf 62129856946257)) (node (node (lf 1812111379) (lf 131956428636256) (lf 1812111379) (lf 1812111379)) (node (lf 9076626847213796245654) (lf 138001460928574) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804653084887) (lf 7969741118750436147220) (lf 135804653084887) (lf 135804653084887)) (lf 1711431637323710524)) (node (node (lf 85837127663781805736280076) (lf 8412580083304722071596) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1153027620231119024) (lf 1130514567479771162) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6241820749) (lf 1071957877524906022) (lf 6241820749) (lf 6241820749)) (lf 3326241)) (node (node (lf 100067236438178) (lf 128655075131446) (lf 100067236438178) (lf 100067236438178)) (node (lf 40136939708425) (lf 1130525565549002822) (lf 40136939708425) (lf 40136939708425)) (node (lf 1612353545167454246) (lf 1071961172301447230) (lf 1612353545167454246) (lf 1612353545167454246)) (lf 3359067))) (node (node (node (lf 1155085) (lf 1409068) (lf 1155085) (lf 1155085)) (node (lf 132504104607917) (lf 8412724216084984234060) (lf 132504104607917) (lf 132504104607917)) (node (lf 62128917192781) (lf 5534689831825006821388) (lf 62128917192781) (lf 62128917192781)) (lf 974947)) (node (node (lf 10182981046450943836164) (lf 8412490002516081475612) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105015911276715) (lf 1130522262853320712) (lf 105015911276715) (lf 105015911276715)) (node (lf 9076798002144061472918) (lf 1071957876451164182) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3187075)) (node (node (lf 6375612447) (lf 9150503889449974857772) (lf 6375612447) (lf 6375612447)) (node (lf 14161633475) (lf 101166210785318) (lf 14161633475) (lf 14161633475)) (node (lf 123710025162911) (lf 891813893100847152) (lf 123710025162911) (lf 123710025162911)) (lf 3391803)) (node (node (lf 102816082665643) (lf 116560715481146) (lf 102816082665643) (lf 102816082665643)) (node (lf 119310502109321) (lf 7305541231908302716936) (lf 119310502109321) (lf 119310502109321)) (lf 13355938164705535475754) (lf 3457381))) (node (node (node (lf 918828891648401540) (lf 125357211287616) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12550856883) (lf 8634085149367948017748) (lf 12550856883) (lf 12550856883)) (node (lf 14430134419) (lf 828747003226963980) (lf 14430134419) (lf 14430134419)) (lf 1126035161941164210)) (node (node (lf 118209782145171) (lf 8412580074508629049372) (lf 118209782145171) (lf 118209782145171)) (node (lf 35738356244527) (lf 1130525561656688652) (lf 35738356244527) (lf 35738356244527)) (node (lf 123709622509781) (lf 999900282681540634) (lf 123709622509781) (lf 123709622509781)) (lf 3293449)) (node (node (lf 53330676293649) (lf 125355869110316) (lf 53330676293649) (lf 53330676293649)) (node (lf 125908377182403) (lf 1130525563669954602) (lf 125908377182403) (lf 125908377182403)) (node (lf 141302345490649) (lf 7969903263730184568880) (lf 141302345490649) (lf 141302345490649)) (lf 3195205)) (node (node (lf 11068532865973856059404) (lf 112163071557696) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 113263389532354) (lf 7969669054559328321544) (lf 113263389532354) (lf 113263389532354)) (lf 7584194661) (lf 3457393)))) (node (node (node (node (lf 1597587) (lf 3473789) (lf 1597587) (lf 1597587)) (node (lf 7449600047) (lf 8265060189303468556360) (lf 7449600047) (lf 7449600047)) (node (lf 130305886822541) (lf 828759097586614280) (lf 130305886822541) (lf 130305886822541)) (lf 7449960527)) (node (node (lf 2214731785) (lf 123159530176596) (lf 2214731785) (lf 2214731785)) (node (lf 105015777091735) (lf 128657893703776) (lf 105015777091735) (lf 105015777091735)) (node (lf 990910679573102740) (lf 972854491232206860) (lf 990910679573102740) (lf 990910679573102740)) (lf 17249018103)) (node (node (lf 1286173) (lf 8855491083462813499420) (lf 1286173) (lf 1286173)) (node (lf 860289795624386718) (lf 1130514567211335702) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 5570650139) (lf 107757508788256) (lf 5570650139) (lf 5570650139)) (lf 3277079)) (node (node (lf 1876131) (lf 8412634131997808754742) (lf 1876131) (lf 1876131)) (node (lf 113812943986883) (lf 1130522266477199422) (lf 113812943986883) (lf 113812943986883)) (node (lf 1603345246266892386) (lf 122058139484240) (lf 1603345246266892386) (lf 1603345246266892386)) (lf 3260753))) (node (node (node (lf 13221601413) (lf 136349911810076) (lf 13221601413) (lf 13221601413)) (node (lf 62126769446959) (lf 128656283091016) (lf 62126769446959) (lf 62126769446959)) (node (lf 7449731143) (lf 8781505937789120135176) (lf 7449731143) (lf 7449731143)) (lf 1657386792662171696)) (node (node (lf 10134659219) (lf 131956697071716) (lf 10134659219) (lf 10134659219)) (node (lf 16711622839) (lf 1130485978969063432) (lf 16711622839) (lf 16711622839)) (node (lf 135804250415255) (lf 999900282278887444) (lf 135804250415255) (lf 135804250415255)) (lf 2105581)) (node (node (lf 121506572230805) (lf 7527172396562072010796) (lf 121506572230805) (lf 121506572230805)) (node (lf 1597507) (lf 137999849668640) (lf 1597507) (lf 1597507)) (node (lf 15101305037) (lf 882796791798988838) (lf 15101305037) (lf 15101305037)) (lf 3162411)) (node (node (lf 100067236438178) (lf 8412580091001303466042) (lf 100067236438178) (lf 100067236438178)) (node (lf 48933703852101) (lf 1130525565817438282) (lf 48933703852101) (lf 48933703852101)) (node (lf 16711983305) (lf 7969885260326791331908) (lf 16711983305) (lf 16711983305)) (lf 3490139))) (node (node (node (lf 9887797112474236461060) (lf 105565599039546) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1080969475564880044) (lf 8855464088253328293964) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 101553901350691461298487312) (lf 6272559594774731063308) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 679987)) (node (node (lf 10537312389) (lf 6863008536317934354460) (lf 10537312389) (lf 10537312389)) (node (lf 1126004372998078634) (lf 1130485979237498892) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 48934106603593) (lf 7969876227838769135638) (lf 48934106603593) (lf 48934106603593)) (lf 3252619)) (node (node (lf 4228112407) (lf 8412670155297269645356) (lf 4228112407) (lf 4228112407)) (node (lf 46734412161093) (lf 1130512369261789222) (lf 46734412161093) (lf 46734412161093)) (node (lf 123160269275294) (lf 999900284157935664) (lf 123160269275294) (lf 123160269275294)) (lf 3244351)) (node (node (lf 129205167038635) (lf 125356808634426) (lf 129205167038635) (lf 129205167038635)) (node (lf 1663051) (lf 666607513789169672) (lf 1663051) (lf 1663051)) (lf 131407411765419) (lf 3457383))) (node (node (node (lf 385041) (lf 116561655005256) (lf 385041) (lf 385041)) (node (lf 12550824083) (lf 9150611997831264501844) (lf 12550824083) (lf 12550824083)) (node (lf 48933972254741) (lf 101164465258508) (lf 48933972254741) (lf 48933972254741)) (lf 2023543)) (node (node (lf 117659959222418) (lf 9150485866255372320796) (lf 117659959222418) (lf 117659959222418)) (node (lf 34638576148527) (lf 137998641659924) (lf 34638576148527) (lf 34638576148527)) (node (lf 136904298930391) (lf 101166478606368) (lf 136904298930391) (lf 136904298930391)) (lf 3244301)) (node (node (lf 10625756967207516225552) (lf 131952938975276) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 125908377215173) (lf 1130512369932877872) (lf 125908377215173) (lf 125908377215173)) (node (lf 140752589668572) (lf 104465953325118) (lf 140752589668572) (lf 140752589668572)) (lf 3211591)) (node (node (lf 11611234445) (lf 8855392024062220468288) (lf 11611234445) (lf 11611234445)) (node (lf 128656686538946) (lf 747672307484590088) (lf 128656686538946) (lf 128656686538946)) (lf 7315693613) (lf 3473779)))) (node (node (node (node (lf 872488965) (lf 94568469331996) (lf 872488965) (lf 872488965)) (node (lf 16040468655) (lf 7896161336625625464904) (lf 16040468655) (lf 16040468655)) (node (lf 1062970472097464460) (lf 855785093397463048) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 132507192090799)) (node (node (lf 5436088337) (lf 136353669906516) (lf 5436088337) (lf 5436088337)) (node (lf 135802102669463) (lf 128658162139236) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106488855) (lf 828747003763834900) (lf 48934106488855) (lf 48934106488855)) (lf 17249018041)) (node (node (lf 15944730714125) (lf 7379517379178834346028) (lf 15944730714125) (lf 15944730714125)) (node (lf 1441187619047702576) (lf 137999044313114) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1810525) (lf 828759099599880230) (lf 1810525) (lf 1810525)) (lf 3244315)) (node (node (lf 1876101) (lf 8412670160794827784246) (lf 1876101) (lf 1876101)) (node (lf 963883583378350274) (lf 1130514570298343492) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 15369789637) (lf 7305793463174249873470) (lf 15369789637) (lf 15369789637)) (lf 3424597))) (node (node (node (lf 1122313) (lf 109962706092076) (lf 1122313) (lf 1122313)) (node (lf 4362477585) (lf 8265096220299510841420) (lf 4362477585) (lf 4362477585)) (node (lf 16040714443) (lf 7969876220142187741192) (lf 16040714443) (lf 16040714443)) (lf 17248952559)) (node (node (lf 10403111059) (lf 1917034) (lf 10403111059) (lf 10403111059)) (node (lf 1531963) (lf 1130496974085505032) (lf 1531963) (lf 1531963)) (node (lf 135804653068487) (lf 693636808134836246) (lf 135804653068487) (lf 135804653068487)) (lf 17249018097)) (node (node (lf 120956816408724) (lf 9150485875051465343020) (lf 120956816408724) (lf 120956816408724)) (node (lf 5570617411) (lf 138001460477984) (lf 5570617411) (lf 5570617411)) (node (lf 14832738461) (lf 7969903258232626429990) (lf 14832738461) (lf 14832738461)) (lf 3391789)) (node (node (lf 1400875) (lf 8633977048683239768122) (lf 1400875) (lf 1400875)) (node (lf 12101460473106039095364) (lf 138004682096720) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16644866248) (lf 999907975236288582) (lf 16644866248) (lf 16644866248)) (lf 3408225))) (node (node (node (lf 112710479126669) (lf 123157785346106) (lf 112710479126669) (lf 112710479126669)) (node (lf 1080969475564863632) (lf 9150639015030982262860) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 5839167571) (lf 7231790286609372577804) (lf 5839167571) (lf 5839167571)) (lf 2023635)) (node (node (lf 954848892909928580) (lf 9150404801462079504412) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4094124077) (lf 1130496974353940492) (lf 4094124077) (lf 4094124077)) (node (lf 66526426882121) (lf 101165404782618) (lf 66526426882121) (lf 66526426882121)) (lf 3449251)) (node (node (lf 12819095707) (lf 116559775957036) (lf 12819095707) (lf 12819095707)) (node (lf 97926090784102505085681668) (lf 1130534359494672422) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 53332690018385) (lf 8781505959779352690736) (lf 53332690018385) (lf 53332690018385)) (lf 3375425)) (node (node (lf 1053937981860438178) (lf 7822320312737077985344) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 7181295691) (lf 666607517010395144) (lf 7181295691) (lf 7181295691)) (lf 9224444023324234301610) (lf 3457387))) (node (node (node (lf 1302673) (lf 131954818023496) (lf 1302673) (lf 1302673)) (node (lf 1515669) (lf 131955623329876) (lf 1515669) (lf 1515669)) (node (lf 119311307530389) (lf 747674509326467084) (lf 119311307530389) (lf 119311307530389)) (lf 974935)) (node (node (lf 1946378259) (lf 8633995046589074866204) (lf 1946378259) (lf 1946378259)) (node (lf 11732412989545260630046) (lf 1130507970007253012) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 136903762026697) (lf 999895880608120864) (lf 136903762026697) (lf 136903762026697)) (lf 3211535)) (node (node (lf 6644129827) (lf 7527109351664846848054) (lf 6644129827) (lf 6644129827)) (node (lf 117111747289221) (lf 1130534360165761072) (lf 117111747289221) (lf 117111747289221)) (node (lf 827491) (lf 909834889216999492) (lf 827491) (lf 827491)) (lf 3490121)) (node (node (lf 15906218125) (lf 117660629778496) (lf 15906218125) (lf 15906218125)) (node (lf 42336231399437) (lf 74772159660040) (lf 42336231399437) (lf 42336231399437)) (lf 15906726117) (lf 3408249))))) (node (node (node (node (node (lf 548883) (lf 3539321) (lf 548883) (lf 548883)) (node (lf 4228259887) (lf 8855464081656258527296) (lf 4228259887) (lf 4228259887)) (node (lf 100344827939109294114947084) (lf 7305658325498614562824) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16175177901)) (node (node (lf 1695919) (lf 123158993305676) (lf 1695919) (lf 1695919)) (node (lf 65425170161703) (lf 123159664394326) (lf 65425170161703) (lf 65425170161703)) (node (lf 121510599237781) (lf 101164465651724) (lf 121510599237781) (lf 121510599237781)) (lf 16577650871)) (node (node (lf 102815008792731) (lf 9150539909450900865052) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115691372703) (lf 137998775877654) (lf 106115691372703) (lf 106115691372703)) (node (lf 1117012018962530504) (lf 12348686368) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3178773)) (node (node (lf 11476983971) (lf 105565330604086) (lf 11476983971) (lf 11476983971)) (node (lf 8412670170696942895236) (lf 138003206307928) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369789603) (lf 108863999836230) (lf 15369789603) (lf 15369789603)) (lf 3391821))) (node (node (node (lf 4630683653) (lf 112160655638556) (lf 4630683653) (lf 4630683653)) (node (lf 16040452263) (lf 8265105225299742343240) (lf 16040452263) (lf 16040452263)) (node (lf 5436465223) (lf 972878683709308936) (lf 5436465223) (lf 5436465223)) (lf 131957436039342)) (node (node (lf 96766755176584) (lf 1753174) (lf 96766755176584) (lf 96766755176584)) (node (lf 7010591510958326464662) (lf 136355548954736) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441748167) (lf 855765297221861396) (lf 119311441748167) (lf 119311441748167)) (lf 893021)) (node (node (lf 33537319477261) (lf 102266124582956) (lf 33537319477261) (lf 33537319477261)) (node (lf 141300197744817) (lf 1130507970409906202) (lf 141300197744817) (lf 141300197744817)) (node (lf 6510321749) (lf 101166210482214) (lf 6510321749) (lf 6510321749)) (lf 3211553)) (node (node (lf 385063) (lf 8412724203990356328502) (lf 385063) (lf 385063)) (node (lf 1646665) (lf 1130514570432561222) (lf 1646665) (lf 1646665)) (node (lf 7986864199) (lf 909831583702794302) (lf 7986864199) (lf 7986864199)) (lf 3227993))) (node (node (node (lf 13422895236) (lf 125355869110316) (lf 13422895236) (lf 13422895236)) (node (lf 132503030849709) (lf 116561923440716) (lf 132503030849709) (lf 132503030849709)) (node (lf 62128917192783) (lf 972852292208951304) (lf 62128917192783) (lf 62128917192783)) (lf 1153054011731837104)) (node (node (lf 7748434236364146507923) (lf 7379472334386467536924) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11584834534455804051498) (lf 1130512367248523272) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 8191327264458147414166) (lf 828753600967917590) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 17248821441)) (node (node (lf 2214846491) (lf 8412634126500250615852) (lf 2214846491) (lf 2214846491)) (node (lf 13624729795) (lf 138004682096672) (lf 13624729795) (lf 13624729795)) (node (lf 6510338079) (lf 8781505956480817807402) (lf 6510338079) (lf 6510338079)) (lf 3408183)) (node (node (lf 10994736874783114616866) (lf 112162668904506) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 119310502125705) (lf 630578716770140168) (lf 119310502125705) (lf 119310502125705)) (lf 61030076801067) (lf 3375461))) (node (node (node (lf 112711552966797) (lf 109964048269376) (lf 112711552966797) (lf 112711552966797)) (node (lf 1532083) (lf 8855401042256591503444) (lf 1532083) (lf 1532083)) (node (lf 14295916739) (lf 8191020978444014092300) (lf 14295916739) (lf 14295916739)) (lf 1859795)) (node (node (lf 1252047979033116695) (lf 8633913981795782049820) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 11658630518499585654812) (lf 1130512367516958732) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 12691792317210438565960) (lf 7010555466210603302938) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3211529)) (node (node (lf 999903581552459926) (lf 8634103141776224976940) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 125907571876035) (lf 1130512369530224682) (lf 125907571876035) (lf 125907571876035)) (node (lf 12986944728738600517664) (lf 891809488611885104) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3522881)) (node (node (lf 26941055131661) (lf 8265060184905422045248) (lf 26941055131661) (lf 26941055131661)) (node (lf 129206375243971) (lf 7231799291609604079624) (lf 129206375243971) (lf 129206375243971)) (lf 7315742821) (lf 3375473)))) (node (node (node (node (lf 1335429) (lf 3391869) (lf 1335429) (lf 1335429)) (node (lf 7449468971) (lf 128655746220096) (lf 7449468971) (lf 7449468971)) (node (lf 121509793849485) (lf 8781397851398063046664) (lf 121509793849485) (lf 121509793849485)) (lf 1957999)) (node (node (lf 2214731789) (lf 136353133035596) (lf 2214731789) (lf 2214731789)) (node (lf 11437512784544503480342) (lf 136353804124246) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 990910679573217428) (lf 855760900383555596) (lf 990910679573217428) (lf 990910679573217428)) (lf 206716307161204)) (node (node (lf 102265185861787) (lf 123155772080156) (lf 102265185861787) (lf 102265185861787)) (node (lf 864796144299327646) (lf 138001058545686) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 6241738779) (lf 972881979022753824) (lf 6241738779) (lf 6241738779)) (lf 3162391)) (node (node (lf 15235113123) (lf 7822338321638029361206) (lf 15235113123) (lf 15235113123)) (node (lf 47834058006599) (lf 1130512370872401982) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876069) (lf 111063023091786) (lf 1876069) (lf 1876069)) (lf 3178833))) (node (node (node (lf 13221568645) (lf 125354795368476) (lf 13221568645) (lf 13221568645)) (node (lf 35737416622125) (lf 123158724870216) (lf 35737416622125) (lf 35737416622125)) (node (lf 6375989323) (lf 7305766411889671651336) (lf 6375989323) (lf 6375989323)) (lf 62129856716849)) (node (node (lf 3422724115) (lf 136354475212896) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651826838) (lf 138002266234954) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610110881943) (lf 7969786154746709934100) (lf 122610110881943) (lf 122610110881943)) (lf 2105595)) (node (node (lf 85837127663780156267462668) (lf 8633941012189639344172) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 140750441922744) (lf 137999044706330) (lf 140750441922744) (lf 140750441922744)) (node (lf 6241820701) (lf 7231979452087373643814) (lf 6241820701) (lf 6241820701)) (lf 3408169)) (node (node (lf 11678310562) (lf 131953610063926) (lf 11678310562) (lf 11678310562)) (node (lf 48933703852103) (lf 1130534361642156102) (lf 48933703852103) (lf 48933703852103)) (node (lf 1612353544361918502) (lf 8191327250706466537534) (lf 1612353544361918502) (lf 1612353544361918502)) (lf 3391835))) (node (node (node (lf 24740152582149) (lf 112162400469046) (lf 24740152582149) (lf 24740152582149)) (node (lf 132503030833297) (lf 8634085144969901506636) (lf 132503030833297) (lf 132503030833297)) (node (lf 62128917192777) (lf 5682263784414951669772) (lf 62128917192777) (lf 62128917192777)) (lf 974931)) (node (node (lf 10537312403) (lf 8633850931400998748188) (lf 10537312403) (lf 10537312403)) (node (lf 105015911276699) (lf 1130525561388253192) (lf 105015911276699) (lf 105015911276699)) (node (lf 9076798001593970114710) (lf 8781505945485701529622) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3195139)) (node (node (lf 2080595991) (lf 112161729380396) (lf 2080595991) (lf 2080595991)) (node (lf 15235375299) (lf 138001058676774) (lf 15235375299) (lf 15235375299)) (node (lf 123160269340878) (lf 909828291610361904) (lf 123160269340878) (lf 123160269340878)) (lf 3195197)) (node (node (lf 129204361732267) (lf 8265105217603160948794) (lf 129204361732267) (lf 129204361732267)) (node (lf 13490495625) (lf 7453115184498247565320) (lf 13490495625) (lf 13490495625)) (lf 13355929156955920744490) (lf 3506533))) (node (node (node (lf 918828892453732493) (lf 128655746220096) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12282388643) (lf 9150593983432754987092) (lf 12282388643) (lf 12282388643)) (node (lf 963886882651390098) (lf 7010456379322219577356) (lf 963886882651390098) (lf 963886882651390098)) (lf 991349)) (node (node (lf 118209782210711) (lf 8633941003393546321948) (lf 118209782210711) (lf 118209782210711)) (node (lf 35738356244511) (lf 1130534357749841932) (lf 35738356244511) (lf 35738356244511)) (node (lf 119311441764553) (lf 8191327230915257237530) (lf 119311441764553) (lf 119311441764553)) (lf 3326217)) (node (node (lf 10625612834976808796176) (lf 8855491092258906521644) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 117111747322053) (lf 1130534359763107882) (lf 117111747322053) (lf 117111747322053)) (node (lf 1153045214564942040) (lf 972874282441506864) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3227973)) (node (node (lf 11068532865974057410572) (lf 7896161332227578953792) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 1053955576194228418) (lf 693629111553441800) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 7584194637) (lf 3482023)))) (node (node (node (node (lf 1597603) (lf 3506557) (lf 1597603) (lf 1597603)) (node (lf 11879702699) (lf 8633995070778330677320) (lf 11879702699) (lf 11879702699)) (node (lf 1062970472097464516) (lf 7231916385199915925512) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 7449960495)) (node (node (lf 3288473609) (lf 125358553464916) (lf 3288473609) (lf 3288473609)) (node (lf 135802505339063) (lf 131956428636256) (lf 135802505339063) (lf 135802505339063)) (node (lf 1761367) (lf 1071933684510752780) (lf 1761367) (lf 1761367)) (lf 16712130777)) (node (node (lf 18143888236565) (lf 128653330300956) (lf 18143888236565) (lf 18143888236565)) (node (lf 1581121) (lf 137998776270870) (lf 1581121) (lf 1581121)) (node (lf 1558297154291384394) (lf 108857020432416) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 3326231)) (node (node (lf 1417349) (lf 8855355989767643299894) (lf 1417349) (lf 1417349)) (node (lf 118210990497987) (lf 1130525565012131902) (lf 118210990497987) (lf 118210990497987)) (node (lf 1603345245797105732) (lf 999917876880851032) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3342673))) (node (node (node (lf 1220741) (lf 1277980) (lf 1220741) (lf 1220741)) (node (lf 4362477613) (lf 131954818023496) (lf 4362477613) (lf 4362477613)) (node (lf 7449862223) (lf 7305793433487435923464) (lf 7449862223) (lf 7449862223)) (lf 1657386792527724592)) (node (node (lf 10403094675) (lf 1867876) (lf 10403094675) (lf 10403094675)) (node (lf 136902151184567) (lf 1130488177992351752) (lf 136902151184567) (lf 136902151184567)) (node (lf 122609976631495) (lf 8781505944386189901844) (lf 122609976631495) (lf 122609976631495)) (lf 2105565)) (node (node (lf 121506572230797) (lf 7822320301741961707564) (lf 121506572230797) (lf 121506572230797)) (node (lf 4765294659) (lf 138000118136864) (lf 4765294659) (lf 4765294659)) (node (lf 15101304989) (lf 7969876236634862157862) (lf 15101304989) (lf 15101304989)) (lf 3195179)) (node (node (lf 3288653833) (lf 8633941019886220738618) (lf 3288653833) (lf 3288653833)) (node (lf 44535120437257) (lf 1130534361910591562) (lf 44535120437257) (lf 44535120437257)) (node (lf 16712081609) (lf 972885277557784644) (lf 16712081609) (lf 16712081609)) (lf 3277151))) (node (node (node (lf 9887797121270329483268) (lf 109963645616186) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1080961229026328720) (lf 9150611993433217990732) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 101553901350691461298454544) (lf 6493920523659648335884) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 13651122103079349665842)) (node (node (lf 117108525670533) (lf 7084369465202851627036) (lf 117108525670533) (lf 117108525670533)) (node (lf 1126004372998078618) (lf 1130488178260787212) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 66526426882133) (lf 891795194960723990) (lf 66526426882133) (lf 66526426882133)) (lf 3260675)) (node (node (lf 6375596055) (lf 8634031084182186917932) (lf 6375596055) (lf 6375596055)) (node (lf 55530505183301) (lf 1130514568285077542) (lf 55530505183301) (lf 55530505183301)) (node (lf 1008928926440472734) (lf 1071957878195994672) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3277119)) (node (node (lf 129205167055019) (lf 128655343566906) (lf 129205167055019) (lf 129205167055019)) (node (lf 5167996995) (lf 828743704423596040) (lf 5167996995) (lf 5167996995)) (lf 129207851638955) (lf 3359083))) (node (node (node (lf 647185) (lf 117661166649416) (lf 647185) (lf 647185)) (node (lf 1515699) (lf 125358553464916) (lf 1515699) (lf 1515699)) (node (lf 102762974726248130400632900) (lf 855760899175350284) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 991351)) (node (node (lf 117659959279767) (lf 109961632350236) (lf 117659959279767) (lf 117659959279767)) (node (lf 96111964126363120197550110) (lf 1130494775867523092) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 136903762043081) (lf 101166881308704) (lf 136903762043081) (lf 136903762043081)) (lf 3260685)) (node (node (lf 1335331) (lf 136350985551916) (lf 1335331) (lf 1335331)) (node (lf 117111478853765) (lf 1130514568956166192) (lf 117111478853765) (lf 117111478853765)) (node (lf 140752589668568) (lf 972881985465417790) (lf 140752589668568) (lf 140752589668568)) (lf 3227975)) (node (node (lf 11879686285) (lf 9150539929242110165056) (lf 11879686285) (lf 11879686285)) (node (lf 1679437) (lf 101164196823048) (lf 1679437) (lf 1679437)) (lf 7315497005) (lf 3506547)))) (node (node (node (node (lf 1409359877) (lf 100066027552796) (lf 1409359877) (lf 1409359877)) (node (lf 11745452199) (lf 8265096218100487585864) (lf 11745452199) (lf 11745452199)) (node (lf 8707854107422429315212) (lf 882806691161735176) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 131957436268750)) (node (node (lf 5436219409) (lf 1736788) (lf 5436219409) (lf 5436219409)) (node (lf 105015642841239) (lf 131956697071716) (lf 105015642841239) (lf 105015642841239)) (node (lf 47834326425623) (lf 7010456383720266088468) (lf 47834326425623) (lf 47834326425623)) (lf 16711884985)) (node (node (lf 33537051025421) (lf 100067101294636) (lf 33537051025421) (lf 33537051025421)) (node (lf 1441187619047702560) (lf 1130494776270176282) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 794717) (lf 855785095410728998) (lf 794717) (lf 794717)) (lf 3277083)) (node (node (lf 125355869618308) (lf 116560447045686) (lf 125355869618308) (lf 125355869618308)) (node (lf 113263121064130) (lf 138001863278660) (lf 113263121064130) (lf 113263121064130)) (node (lf 15906676933) (lf 882809985938522174) (lf 15906676933) (lf 15906676933)) (lf 3473749))) (node (node (node (lf 1188989885118226436) (lf 112161729380396) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 7583834161) (lf 8412670172889455689804) (lf 7583834161) (lf 7583834161)) (node (lf 14966972615) (lf 891787498379329544) (lf 14966972615) (lf 14966972615)) (lf 16175194289)) (node (node (lf 12013723795) (lf 1966192) (lf 12013723795) (lf 12013723795)) (node (lf 33539064422427) (lf 1130500272620437512) (lf 33539064422427) (lf 33539064422427)) (node (lf 122609976533143) (lf 7010456384819777716246) (lf 122609976533143) (lf 122609976533143)) (lf 17249018081)) (node (node (lf 120956816408716) (lf 109962706092076) (lf 120956816408716) (lf 120956816408716)) (node (lf 13356277955) (lf 138001997414432) (lf 13356277955) (lf 13356277955)) (node (lf 1008927826794610844) (lf 972868784883367974) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3457325)) (node (node (lf 58827026571307) (lf 109963645616186) (lf 58827026571307) (lf 58827026571307)) (node (lf 119310502125765) (lf 1130534362850115672) (lf 119310502125765) (lf 119310502125765)) (node (lf 16644964552) (lf 8191327255104513048646) (lf 16644964552) (lf 16644964552)) (lf 3440993))) (node (node (node (lf 112711552868493) (lf 125356808634426) (lf 112711552868493) (lf 112711552868493)) (node (lf 1466419) (lf 128656551526476) (lf 1466419) (lf 1466419)) (node (lf 696403) (lf 7305577262904345001996) (lf 696403) (lf 696403)) (lf 2023603)) (node (node (lf 1237015) (lf 100066027552796) (lf 1237015) (lf 1237015)) (node (lf 4094124061) (lf 792710508083281932) (lf 4094124061) (lf 4094124061)) (node (lf 53332287332425) (lf 855768595756744730) (lf 53332287332425) (lf 53332287332425)) (lf 3482023)) (node (node (lf 14966579355) (lf 117659287601196) (lf 14966579355) (lf 14966579355)) (node (lf 97926681079912863791333380) (lf 1130500274902138922) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332690018337) (lf 7305793455477668479024) (lf 53332690018337) (lf 53332690018337)) (lf 3408193)) (node (node (lf 1053944579064430763) (lf 8265042170506912530496) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 7181262915) (lf 7969660047360073564168) (lf 7181262915) (lf 7181262915)) (lf 9224435015574619766954) (lf 3178861))) (node (node (node (lf 1433745) (lf 136352864600136) (lf 1433745) (lf 1433745)) (node (lf 12349489300) (lf 136353669906516) (lf 12349489300) (lf 12349489300)) (node (lf 121510330785989) (lf 792710505600253964) (lf 121510330785989) (lf 121510330785989)) (lf 974903)) (node (node (lf 3959660571) (lf 9150503880653881835548) (lf 3959660571) (lf 3959660571)) (node (lf 106115691405495) (lf 1130514567077117972) (lf 106115691405495) (lf 106115691405495)) (node (lf 136904298930377) (lf 104465953177632) (lf 136904298930377) (lf 136904298930377)) (lf 3244303)) (node (node (lf 1368227) (lf 8633913996089433210934) (lf 1368227) (lf 1368227)) (node (lf 125908377182341) (lf 138001461477438) (lf 125908377182341) (lf 125908377182341)) (node (lf 7181475939) (lf 107764488208452) (lf 7181475939) (lf 7181475939)) (lf 3162443)) (node (node (lf 1062946280693907596) (lf 8412724209487914467392) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 51132727140421) (lf 972852292208558088) (lf 51132727140421) (lf 51132727140421)) (lf 15906726093) (lf 3424633))))))
set_option maxRecDepth 524288 in
private def p35579 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c0f14f038442078a780c4bf0ab13bfe3518431086a3bf65bb8e2716e92dc67138bac961f2c3c7678e991ce62dc45b04efb8e26038277cc0a901663ab45904ef581663bb25b8cb71061e2c3c7398ecf1dea2b8a774c09f08563ba23a1c74300f53bae7758ef788562b2a77ac1e71de71ac43578647170a18bc4ba4b719ce62dc276bc02b008139ce11282931cf52c3e112817f1dae089418786af0d4a3abc739814502ca05840ae8333061a0a045874ef19db201ea776ceed00f53bbe3fc8712961f2dc474f8b0e9db31c4c3fc86fe961f2c3c5608209012e2c9476c80b31ddb1c0470d80e09ce7089435786a51ce53bae1048ee115963ba603d862f0e871c0c12186d98db21d0a773cee51662055c5824ee5829e054c58c4ee38b922c52770c09f012e2b2a76fc8090e1d3b7603d8e8f9d1e1b9276dc4a101d13b665c4843700f53b5e14981ac9d5f1abc352807d1ce53aae18b816e9d271a94191829306193a1626280f2861f3a4c74281f716fa00cc757830f1d562d72187c22502fe0c3c0d64ed5829e0382768c22505593a8e0db8b7c9d272bbc7428ecf168e023c10d86b31da22dbc76a8ea302ca05840ae8bc116362ccc09f811901663a2474986a31d6a01ec1058b5d035a0a0407087110da21c6c08281c3122d3a8e7428ecf04361a947514ed59d0a3b3c10d86a51daa3a8e75183109dab004c7568b33002e1a8c042816507ea2f042898bb69da7202c38d4ed19d0a07c4767c6b10d4a1a8c0ff82211d993abe74286b10d4a1a8c03e807f0622092c75781ff1d9b06040f14eaf9d0a1a9403e807f0622092c5be8e810d5e02841998eaf15a13b2e40487729d93109c0a9807b0df61bfc36686d50f1e1ddc228854307253b1e38d8ec590161bf2742ce8517153b0e39281709d6b02cc75a4ebf81363afa73ac6af0d4a39d2760c6a50622022418b84231d7f05bc03d8ebd9d1e1c9275dc6a5021d3ae635786a5061a0c5410d83329d6f01f41294eb58df61bfc36686d50e4a1c4c759c1711d63150c0714eaf852606dc5ae4ead82ba39ba754c0b501e13a167568ea905663a1474c8b6f0d661a94188807d02ba094c5be81e715de09f4019813d00d13ab6754829316ba3a1474c8b6f00fe086c5be81e715de00cc755c041036e2b42754ce851d322dbc35986a5061a3a0418b8323168e2df4749809b03ce2bbc13e803300d22c0c0208115027a2b440ae8e6f003e02a4753c16f01963a963938ea190161c22742c6a51d423a945c582b31d0a0c52752cea10d4a0c44742c07f044a086c5ae8e8516f93a8635186630cb205940b0815d17822c6c5998513176e389c7508bae9d470c8c5c54ea1899e12844af4e998d4a1a8c74c4e9f805201023ecc8110fb13a7614a80f09d371a947484e998442077a74bc00d0026067a74ac3cd008d3a4e0a286a5028e05245998b1b1d2302f40894e8f90121bea746c115022e04645818aef1d1700c40344e898d4610cc2178e87975e389c5db4e85836e2b44741c02d00813a063528e7f80fa01fc18a4e7d844a39ee0bf81ac9cf3089473bc17f035d1fb631a86df8dbe1fb273ac07f014a39ce19983109ce31acc3318375091939be35281129cdb10fc2ac4e6b8cc619641cf83a1087e1322187c29317150c361878083061939a635286a3045218a4733c085062139961b787498a721232371c6e30e91062e27886a0831306240c5866c8dc31b844024e6380ba1082730c6770d1904ae07f812a9c97392c3a546dd8ffe1b743b0831c9cbf099413f4e5d8d0a0ad435042b78d0a1b0415b86a09cb7385c00c4e59847e25a272bc1810066067a729c46509e2394a72ac4650a76394e06c848e8ebb1d743a2c81b0e8939462b2879b10221ef23cec8010f39393e01b819e8f331e643d6c81b0f5939363d68e4b90361fea724c3311c8f094412480888c7318e435d4e45802600542c64e418a7a3902721c18f04460772720c05d027d38fe11081da9c7b1ab440986dd0f96165271dc21f03b938e629c860906f6105a3dfc7ff10021efa71bc00d002a0e0a71ac18303020b62719c2d705b238c60c08e2f84420772716c4bf096e031a715c0a5008138a61e88046899b0d1c2664e2788720d1c1fa42d98d4a0b62712c07d01021552711c43f02c6388625f85508ea720243a94e1f8006000421383af093a0e4c0718e1d8ef2386e3f087149c3319c42cc86ad0f9620044094e17830606143364e1588720e72709c6a3159e384621d83f49c1f1a0c2a74e0d88860222705c0bb08dd382629a841c9c0f196c33384c89c0b109422a4e03816a0372700c535084137fe35186a513ad37f605280449bf70f3c0224df990121e3a6fbc21d0c4d133621c83ec898f133432e84c69beb1abc35985788aa72b242898ace8a9f154c042854e9be711ac2368dee9be31ab418e880f10221d7a6f7c19d032a00626f6c6631bd714f435d4de98a460f6c2f48de78a2e1ab43d68de5903620326f1c22303bd3786337868f0b2a377e3fe87c990221f226eec1e91bb71ab439f87ef102937663058dd78a6a1aea6eac52307b6146a6e9c51f0a31374605d80c50279373e062810c8d2719bc27286928d2319bc33d86909b9b119c23480189b9717c411d86369b93098417582db058d371e28f85431b8b118428b4dc3847617c40f44dc1835206e2346c66f0d19) (ReplayFast.packedGroup 6 0x3fee351842f08662c547138b129ff304540884ff7885e01ea7c0cb73050a2c32755c1151d3605145838eab1f013fce10586a30e0201ec30a86291fe53fd60a48ebb0d4a044c05b86b30286028c054811504160384387871510121f84392870102e201ec2ad84230c2a02242aa821d1fe73a245e04ff18d4a3fbe10d8f689fdb04147db8eef0e393fae4d689b69fd302d413f473b8f721cea7f3c63f0c413f9635186a51d9a2d7a7f1c2951f053f7e7ef8b329f7b06047de4fe182c612bc0794fdf85862dba7eec3f516ed1dbe3fc876e9fb718fc12d4fd98d461a940f981de9faf09f45a74fd58d46108c7a18b5d1fa708747e8c63f0c493f3e20189009e3f3c7c03d4fcd8dfa01ea763c2c300f63b1c0824fcb80f6115c6fc86fa9f93007c04a8117007e3f1e38480ca9f8b025459a4fc3815a02ac58f8e9b16113f065af82c316e53efe08a811915c73c945714fbd8d461a947d24fbb811a014c01f8fb99e961bd27dbc0b301c13ed628f84610a8614627d9c54315213ec6352815d04360c427d7c1b91f5b1cc44014f899f1201ea7d5c6b30d4a0864129807d0146043c7d4ce6f016e050a7d3c2e1046e0c82505c2370472282a7d2c21703c53e5e35186a51f2d1d36408874c9f4702540a4816f01c23e8677787289f3f1f8439c4f9d85660aaa7cdc7970eb61be27ccc0a303ee094a792c0a303ee3c923b0c7ff0ec11b6e36d87969f2f061c10f81e29f2b08640d64f938d1e3e4635687fd1022203a398c7ef0e613e3e1d88e8f80f63a3c01f4f8d801a00a47c5c14302213e263f087009f0f01f476b46e18dc21e827c2c2191cf51efe3df85669f031acc041807d1f02094a7c1c6a506460c327b0c6651ec13e060fb81429eff1b345a547af90221eba7bec23f06393dee35188bc8fff20043ff4f798e0601ea7bbcb271d362c427bac0c904fd3dce74d8b248f3720443cd4f7183c62d8a4d6c317135a37fa7b7c6a30d4a26b44db4f6d86462c924d6c6a3135a0bac5074f6b972210c45cc4f678d461a947b34f6982ba0c527b3c1e103be004c0418e6e9d37056c74d4f658d4a3d9257ec6a5003a007c5728afd1ecb02dc09981108e131c2440586e69ec33ce413f4ef3964217245964de59ec20c3c6f28ef29ceb01f473a4ef3845a3bca7b0cde504523d845a781b71eb22b022a9c553156d3d8e22683db17613d8635282291ec20c546f28e990d460a843108629035e18ac211844300263ab477386a506220c5c5b08b850406027c3a14f6184521a8c04286289ebf02cc7a04ef9840608145a44ef78886155276dcb6d16ce3be40ab8eda9bcb08b46f286cd1dee09f47af4f45886610bc7a24f5f84521acc09e8f5f05263a040d6800f00d22b5c4694f5f8d6604f459a8b1f15ee045c40e4f5d8d4a058414a83149def08b436682290d4a057477b4f39816e3ab2579c07d1d152b5e79c8af315a6045c56b4af3824204645794f3995ea2c7408e8ad89bcb3ce46f282291eb300b43518041010218a274ec1611d393ce679c8ead036e3d6455b4f5b84fa2aca7acc6b30d4a20e407f881d1eaf09f409e4f398cca198c79c816102ba09f40634f399bca08a43528ef69bcb1b446f28f39028a39bc05b800d0d4a043c3598f4702853d4e5a0814916293ce60a28f39001a3a747984f399e620a5474080409bcb1a8c4b986d1028a0c3c74c86a51eaa37947a980871def3bdc18a4f319e622c140a38b069bcb1b440a28e9b1e72051c6f24f55828a2cdc0a3814916423a6c5854f538b9206dc0a286a3156a2b240a783f5156e005473746d1845a1b42762c07b1d8a1cda39ac8090e691b46368802d0da21a94020807d00fe3a0477bc2b3062138a60168e289dd3389c5d846d1861e1b340db8ef7061e1b3477481b7013608247a98abd00f61bf4368873704121ac43578f5704723d5456485c90c8e1a8c45c4f5587aa3d527abc179038e17247aac5a90da93d4e35286a30442077c0fa8ece9ea31a8c5b48e2716cd3ba6366830f1dd237927a7c0e116153ba610486a5005a010403e807f01420c447678ad916860c5c74c8ee903ce2cda7a6c7291e971fe43744f39836e2ada6f2c1b715711b563518ac91c4e2b1a366c30f04122c3c3528de50daa058414a830d062a0c5c04380f11d362c7c59a81471e861a8c00a80b507ea2bdc5ab811700f6144c37d8b5b0d9a1554392855b02e51b565878de516121b540a48b348dab2c3c584830f1e86082403d86fb0dfe1b3436a87250e262cd479c86a501c2038c1408497061a0c5c0ba855b0a9e150c5ad4f498b922d5a7a3c0a100813d165ab8e2716a93d0e2158b589e8301ec76c80e89e7302a40598f389e7f125c250855916b53cf604f807a8e97206c3a54f3b8682108279ccead163d3cde04283149e6b1a8c799ce2717513cc60a4814f163926b635189ac9e5f2d5c2d48ba69e5b202c3794f2b8d462c7c59685a91c4e2caa6f2c09f16b11fc632b86ad1bca1fc2794cba91e022eea793cae71e022bb2792c03300d13c8e40587369e0310fc7804f21828e046403d80551e3f1bec40486f09e3b00d40364f1b805201a278cc0431e2f1acc014802b02813c562188435174d1dee3bd86db80f61b6c3824f138daa3c4637f807a9e1f1fe43bb4f0d83ea077a785c43b0ab13c262d48b749e0f1abc35286650cb20ab4199830c9e0b)) (q (ReplayFast.packedGroup 6 0x37c352831705da0a041868f3b050a39ec5ca8f7115e33fb400e8ae51e4a2bc27f6c1a1164e02cc06f8167012a051404286b30d5e1a8c01f86e510121b2c387800b01c60cd424b83f50a9e2e442bc833906762e345c78fd5877e0e727b8c0830d461a940bb81791ee12e5606f81a102ce2e4c1d883bb1faa2e3c2558b949fab0e9c04283b1076e2e3c5c68fc5867e0e7273dc6b3034204fc3528281061a037c0db8e7b1f013f0e38e871b0ff2202c389872701c605c47d5c4971e8b156c2a74f3b862e1a941768281061a2d44580c2eb10c90bb618b8095034205141768615163e3edc387871510121f843788701160201ec0d08b1f062e025403e808304622d2c792825315b60794778c01d1f552c067a28b5b02ca2d4418d8fd5169518560d0808500fa020c35986b10d462c040db861516463dec7de825b0c7e2ccc79d8ef28c2b05140db80951f6e1c543f0870115ea05147db87150fc23bc404a807d0106096c30a82130c7e3bea7d5c11900a51856380814500f6021404186a30d4a18a477d861513ae03fc48b4efb9f7a2dba778c1451f6e1c543f087390e020254042807d01061a8c0bc820b00f6094c31481e5038e07147f98615058605945cc4b01812a05140418b011f6e1c543f08701036e3e6457ac145010a020c3518fe5041601ec77f862916f90bb618b82ed0d66068409f814516023edc0db87130ff21c74059811501062bd408285131cf63f945bd81bd02ca3f0273dc0831f312c060d08083036e2c0257ac6b3034204fc08a80df028a020c0db8b0115ea02cc7f64b019f322c8a57ac6b3034204fc09e8083036e2bd47cc8b7695eb021404186a30d4a0fc40338f9903be09f47838fc085db1acc0d0813f022a025406f8145010a1a8c58f80b31f6e1c3c38a871310121f843fc86e50e021c7408282ed16ae389c1f8840d16aa2d645a983b1135b008401f42ed828a199432c851316b605941588b51135a0bb41ee807a8343051404186a30d4a05740af81a11ffe39ec57a8fc516a22d6c59a901b20322d247b381e303ca004c088811516020c6c5a590071fb21f8456d86f700a52c0680d8fc502de3e8c3958fc30fc22bdc37b8f6500a62b6a57ac08501061a8c58090171f2e39ec7ff815d028a3bc45b18b37012a3eac03d86ff15ea1fe40008efa9f573e5c04280830d4608543148b6e95eb3ffc7cb8b37012a05745b18b011cf6051403e80830d4a1bec37f88090ff21bc4392871301c23fe40548317063604445af811504a62bd40f280529de3400473d8fff02ba05147d5800115fa03841068ef09f57020c3528fab0222403e00981ae9f5700f47d5900f02ba3eac8108115160239ec7bd814500f61c0457a87e120221d5c0f381c105fa2dca810c20d04062dca7d5cb0102ba051404280830d463eac8008af500f6083410786291731273e2b084a1139d2bd673d8fff028a1bfc38087f90fc21c4c07080ab200e2b647b28af49f5704540ae86b30d5e01340a1901103ca3eac80fc27d065d40460468b011cf63ffc0ae8145010a014c7dd86f50de60e9c3fc880b0e261bf4073807b092e128410683a3171d2c067cb8e7b1ffe057c0ae814500fa020c3528b97168a2db404a820d202201ec37d86ff10121fe437887250e263fe40708317063602a400080ab16f604445808253022a3d940f2805315d940460af86a3203e2ed47138bad084e2eea73dc1a102be0a048088e7b16b5407e04280830d4610c43148bc0a023068404186a30d4a404480c901d9d9a2d2280cc1a11e8a05745a88fc51ef6051404280830d46083403d86ff0ff21ddc80c8b570b9218a45ae501b803a007c56d8f6515ed40660d08f451ffe02143518e2707ea2d5419a834109420e4c1d68b529e8b1a8c7a25017886e18a47445015842a2dba809c4a113a140461408e7b810639ea7ffce9b03422c247fec0831ced3fee2b084569d570bec315831704b50f66351862883433dec0af815d1d36051433286590d4a068415881a91ffa2c1c5888b19012a08447fd8fff1d5601ec56a86fb0dfa0074404880b0de21b3c7de8b0b02f20f64088811500a607044c04fff9d363ff40db8b0c9ffb00f47fe8fff201f02547708b389fff3ff40d48f7b02be05140428083036e2dec59c8fe51ffe3fca805c4371d113ffe3f090069ffb020c03e8ffd04b640040d48e9b02ba199432c81a105623dec0af8145010a3ffc7f987e1201e3e64805500f82be4034803863f1781403631f8b46a01740047bd8083010a05140af81a91d360574332865903420ac47ff8ff30fc21acc35886a30b92402c79d8bb4a01706a435185a9200e40265a08e27167d401e3958715028a1a9407080e70152150c088811502e13ffe35986af200e400a7fed00103523a6c0ae86650cb2068415883171ffa3ffc801815f0d661abc803cfbd16da2dac2ba8561135140163f08756a0073ef459b5001812a02645a14fff842206a47bd815f028a02140418ff30fc21d5c17d4ff9828a1a947fc4ffd83523dec0af815d028a021404186a5167a02547de8b631fe61f8438a872b1ff303840b780a91ff13af603d8ebd02e93cee1f88f3b07e92bc60db8f8087b33a6c58380850d46005405480b707ea002c5788b1507b2048402a4eab9d36057c58c8ffb02ba2c441088b07012a051403d86fb10121c947b28eab1e49) (ReplayFast.packedGroup 6 0x40f421e80890c4a094475750418a2640d4351903d087a0fc41fa83f7066a410410082291d922e4a820c6a30a2640f481fc43d0c5140f65c882291eba2e0a81ac6a30d4a0b0c81a9031202940ee35286a32073088c0f18017087a0fd281ac2c32067144c0b386b30d621a8c3529033087a0fc41fa83f7002e0cd41a08421206a3b245b590378446078a764c09907623b2281ac6a30d4a0804103808903c6028c5af50338d461a945b4903184463b32817cbc109422c6a809c6a5202540b62158f34a0573a4c5b050298e0a01ea813c2c3204b1a8c3528f8295eb2bd458c50239782144c743501da03a083410783d9173140767cb8b6307b23f9280cc425177940367f2900ca02f0b0c35288649d0f1a8c74343198d462e3c5cb8e27063140567a890118a262db2806cb63041e2e62804c28105f9401e1d8803ea00715844e94fff8366094c140831705ed3fe600781ae9fe7198c2a08659071a133c35289d10a26128458a4fed9ef63bcc5994fe5841a40527eec28103593f5e21a842717793f2e2b08fca9f873a4c5c44fbf9e961e4a7c1c5c913ad3dc617287f09e770834161800907be072a78ac2c313713c1e2508f4082cf059c0bf81671deb020c0d74ef19e2a2ebc2168bb69d13046418d88f296e31bec03d4af386360b0c490438fa042081c5b14167810a1a8c041862902cd06861d8845682cf059c0b081a105db0bb4109821516a10bb65ae821117310686800816702c20e3c04186a30d4a0bb45ae8b4717322f040d08ae39d9a2dba0d0c1a116660514744807b0dfa202c39b871b010a01f435182c302f207140f28e8d020a001c2898bb71c4e0fc41fa8baf07ee0d045d283ad1d922ef2176d00102ce05841c781a10d462b8c5ad8b9716620bb45b682c315e610c421a8af796e22ed2579c2ed16da05e40a286a300f61bf44058737039617245da8e270b522eb2571caf315c63bc457b8ef50a262d5a77ac083036e3f92778c1a11d692b8e57981a115c63ad658f81b716452bce0d08eb51ef63ef45798b209d6b2b8c80184372002051403d8ae315ee1bec40486f101061a8c352851316d2077c7ec81e51de22ba273dc51316d12bde04280830d461a941ea83f5002e078c5a485a91ea12b8e80086a302ce058421b814500f61c043f0875715c6389c57b8b35172b16a459f4af7871e059c35786b30aea1a8c0428161086e051403d87010fc21d5c57183f107ee389c37d88090f1e1a9457b82c313a6158479a8b8d8b522d6257bcb93171e15841d8845095c7051457182870633144c5c842878d461a9416182f905fa275c18c85130a2214342e385c516ae2abc141c28705061fc2571c5131681059e0b38b0915c62c6c0db875516192b8e0b38b09071e2c640d08b0515c62bd62898b1495c71a8c71386d38b522c4a1c7c1670342199432c86a502ca058c1588b11160a2c240db8b0d1f7a2c2c16181a91301059e332865901be059c1c786d305d20ac45714af18d4610c421a900895c7068458e81b7050a1a9459c90030fe70b0c4c046d382ce1b4c59e4755810a1a8c0418fd08da7059c3aa8b45071e068458e814500fa020c0db8b3b1672400c7c183230da51d560b28b3c8da70a0412d90010416403421b8ef48d9b0364249461590221fcc32b438f82ce2cd2176c083034b1a8c0d1c6a51d99059e1768167034606941c782811f062d3a1c7c2ed02ce068c0b28b5b03422c7c04a81451f6e1c3c404872502ea15845ac41a582ce0bb40d180df010a020c3518b4b1e0e18a436641a382ca02540d08145010a1a8c1c786150eaa1ca439587f90fc21b4c389870115c606dc0d281a316462dec059807b001610bc19a8fdc95c702540a2800101c606dc0d28b7b00f61284214842f1e6a2dda3aac615012a05140ba8165036e2dec2b08b788c2b0e3c14081651f062e240d08b25012a05147de8fbf16c23ad4105807b085210bc2198f3517050e3e0b28095034205140428083036e0e3c7bd8b231f7a2c847f987e10e562c940b78323022a18521c7c145036e02540598fb71f461c5408a81190fc218543808af506462b8a0b3c2ed03420e3c0b381b70eaa2c9c5b980b31f46045408c8f2515c91d560a2838f02ce06dc17680830d5e1a8c352821115e2077c57b80b31f6e3e8c389811502321fe430a875506620bdc1618f2515b92bde0d086a301061a940ef807d1ef62c8c59082570c7e2bda578c167071e06dc17681a1010a020c35986a315e23dec5918fbd03ee2c8409f8615049a189457bcb3315e717247954af1828a08440598fb71f461c4c3fc875501fe0bda0b3c38f01be06840b382ed028a2c7c5a880b31f6e2bc47d1871315b6045408b87f915ee1d5457981f516920834374c2c305ed0e3e06f81a102ce0bb41c78b1f16a21ba408b8fd715ed1ba60d08b1f012a051404186a30d4a1ba4161901c95e3068458f82ed012a051404186a30d4a04640b786e90e560b0c3f08b490dee077c0f2801d00a51ba60598fc302090e3e06f81a102ce02540a2808501061acc3578285164e3dc40598af1022a04f409f8e7b02de00c419887290e563f643fc87e116c61b4c37487130e021e5410580e300f6125c2a7855b171a00fc00583a7071e0cd41ce8b8e971b01f40418021171a07dc036825707ee10343158b931c0a2e42578c2851ee2037c5ca8af085db))) (q (q (ReplayFast.packedGroup 6 0x275c59f85118d460ec43088aac8a1b054c107850d0a2203fc16282bf17323d765c98e9317092e6610c807b0df6202439286a31c4e059c820807b0df620243c786ff0ff21ddc35183b10b4e16943f88aad88ae114c2a183f707260cd41f947f18cb21abc35186110c5a28d43f8866f0ce62ab45528a7b1d2613f43504ae38102096a17ecba305060b0457182fd15561a8c7138b99043640fc2d48f5c97332e8c55583190b522d4217ec6a3010e0fd41a0833507e20fdc1008e272016054c16182fd00f6026479a87f5971a2ef217ec20102a61a8c35287010fc21d5c3fa82fd13ae184482581a916b11fd638087e10eae1fd45ae4ae3a0022e8c5cc86a30506389c571903f155616a45a88f5d9efe2d3a571cba32016054c1608b991556083c03d86fb10121e3c35182831c4e1acc35786a515c6413c4eb86111eba2cfe59f85752005413e0a9820f00f603fc8278aea97032e3c18883231701413e37d88090e4a059c2d49041a082158459f4aeb82ce1a945a88aeb062141063528b8f06220c5c0b98b3e97332e8c35182831c4e0b040a982c3041a2e64820809915c54106805807b0df61c0440487e10f1e1d5c82082fca08b0d040518420a0831a8c713900b208a16a48208b58a08b06a45aa50418d461a944eb86111ebb16a41d88ffb16692e665cc8f1381322ef25cccb5d041a402c03d87010fc21d5c3fac1a905f90b0635182831c4e059c32c86a50cc60b043fa8f97202a2d8c112831506220a0415083171616133c59b80b309423e8c07f89d08feb0b043fa8b990442085c76dcb511d9306dc5b94b99834a1fd2575c323169d2b8e5ac85a917512aae1878b988feb0b0435182831c4e2e8c805815316de2d245b182130fea2bac7898aaa8feb2e8c5b78b490426405414186a3010e0fc41fa83f7066a1fd2555c71302ce1a9418a82811db62c2c7ae8b6085830a0c35182c1010e08041f883f507ee0cd45718f9715552b8e14186a30582021c1fa80170d4a2b8c10b8ec903c13ede04b809916f13b265d186a305060fd41a083f11d5e1acc35786b10d461a94210864700ce3b2407f89d70c222762764c6a320813abe7518b5c95c70a0c35182c1010e0fd419a83f107ee0804555d0150feb3b245b542c185062e8c5758ae31f2e40547cb8fe50a22144c3518b6b0582020482242c19f2e2dac1d8900b02a63f9403d87010fc21d5c37d88090f1e2dbc35786b10d4a0b043fa86471d5e2d7a3facf971fca3eda160cf9716d60ec480581531fca01ec38087e10eae1bec404878f16de2aac35786b10d460b042d285a70cae1fd43f787dd1f6e191c5af862f1546114c2f485ce9f6f1a8c0d981af0502005c17d83f3062e0fdc12d862b08a52bae04b808d01322dac5bc8fd915d52b8e5d186a30d4a2b8c7668fb6a09b007402b50419232184448b4fb7a02a3b962d48b4895c71a8c3528ae2850f3cbc5db42839746144c805815317620264141820100f61c043f087571f6e2da41438b91044a086c81942878a262ec45db86af0d621a94161828704323b92143c513050e2eda7dbcf97042e40ca141c513176202645d18bb70a1a1444805815302ce1a940d28b69041e01ec37e86ff0e02202c3fc87e10e6e1c4c3ab82831fe62e4418a82811f6d3fce16185c69dcb191c5bb8eaf8c5e27622e3cbb10d661abc352857520062d02141c1670d4a2d5c1418b911d5e0c42141cb5702f2083c5578153058607140e582f905fa17ac17085c705053abe0db8b8306462dda143c153041e144c1438b4097473fcc5d1843d1d5e0f625d1cff317463abe10e822716f606dc5ad4ba387b23fcc5da8bbb010211045d6904d172e06945b68ba320823b925d1c6a502ce0c441d88ff3176a026475786a30c4218ac5d1820316f62e261918b889747109403d86fb0dfa2024405878f0e6e2e8a7dbc2a11f6e2bd2826cff308822eb41d88081084a026475786a302a206945b6820d00f61bec37e880910161e3c39b86210c562e8e22983f707b60fe41fd81c917462bb40f28f1ca08b0fc41fa83f7066a3b227f9cff3044e087410080870a261a8c8198e2707e20fd41fb83352089412e0a9809908523b2403d8b9b0df60edc40490498f1e114a822d045208f2d640db8b78a08b3b2481fcb55207b06dc5ba5033a0622dda7f9c6a31fe618a25cfc3ad173d40c60db8b569fe73abc8188513088210f45d3903d1fe540c6351903f20620834822851302a63abc3518af5176202cc04c842900f61bf4405871b0e6e04143148081206a40cc0e24af383ce2bca822ceaf0d4640c4106903f0d4618a42898bb10132054c214807b0dfe1fe43bb86fd10161cdc38d8167010211045d383b1206a071481981050152001c821c393092e03ca81ac17702f206bc5ab5033822a1acc35881e5206601a40378035082d40ce35986b10d4a10745748051138d40c62899031207640cc7a850318d461a947668b689d5f03fc0818eaf206a410c1149031172d410e58c81670d4a40c45cb831506220a0418b8fa3168940d681a86a3208610f41f883f507ee0cd4822820104522e4c7648318a08b1a8c81f9043a06a144c757810301fe059c3528af5172208a418a831105020c5c7d18b409d5f3abc8188b97045241067ae8b88a0631a8c35282c320622db2757c6a5206a410418c822902ce0c447ae85130d46) (ReplayFast.packedGroup 6 0x3cbc5b08f7107ae3b925b0c6b30d6201341fd841d0d4a271a379c00901fa108c04381670d4a03fc79a86f31ee20f5c5b1831106462d827b8cfbd15b93cd607e843b16cb3ef45b446f3803a0cec1fd80550dea1bcc3fc880b0eee1e445b24ea3850a2e7e2e4897e801340040044b5384320222004c0fd00120f5421d8b53173e3a8c79a8f3b8d4610ac7ec8e869d471a8c07e843b1c4e2d5475182fd20793a8e1ea8ea2973f2d4c07e800908761a8c21a8427177a3f6421d82fd208d2e6e1d983ad17412d4e07e8167001210ec2aa855b0ab2125c35183f506820cd41f883f71c4e2d4c106815100f61bec37f88090ff21e3c3bb8b9f17363cd4757c3b708a12ede35183f506820fc435882190112028c7004b9f96ca2e7c1c9400996a60b0c07e81670012108c7bf8eaf174e3c0479d8eab176e10ac5d84f3b962a0ba433286590d4a2d5c1588f29850a2602757cb5300120b0c1ee8dfe95530c6c4db42c19e9a05d2004cb53041a054407e816700f61bfc3fc871300120b048138ba71e0210fc8288b14858300245a9820d02a201ec37f87f90e2603f40b3817b0ab2125c1608eab20a62aa40d08ba71e022c52755c6a31fb10b060b3817b0ab2125c1608aaf8166038a554c0fd02ce05ec2aa855b0ab2125c5a9820d02a201ec37f87f90e261bf440587370df620243c782c30a821a8c829817903960f6c0d082c10c3e18ac70285c59e522c5a160cbaf1e022c6a0d0c151058105ee21f8443175d00265a9820d02a201ec37f87f90eee1bf440582c301fa15040b381a1204e2abc0bd8559092e0724004839283930ec45d840098e6e1c6c0038009067a04140e581c50a4a0b942e28de682f72d4c106815100f61bf440587370342409c0bd860f0586021c5d89035038a07940e48bad16ed0726040808702a201ec38087e10eae3ffa0bec55b08ad05ee0d0860f071a2d4c106815100f61bf440587810e6e1c6c14382c3041a054428a850f1e7617241f081cb039217dc002817902fa05ec2d3810515523dc20d0c0fd0d4606847558bb708863f62755cb53041a054403d86ff0ff21ddc37e880b0e6e03f40b38f3b1d56021c1138559092e400c1c941a1834240cc5a9820d02a201ec37f87f90eee1bf440587370df620243c782c301fa3cec757904683432d4c106815100f61bec404878f01fa059c3518fab04323aac5db84430c4a15543158bb10ab60682755cb53041a054403d86ff0ff21ddc37e880b0e6e1bec404878f058603f40b38f3b1d560ec45b2839307ee0f6c1fd84971ff207242ac81e50102110c0368aee9f5703f43518fab176e110c7e94fab96a608340a8807b0dfe1fe43bb86fd10161cdc37d88090f1e0b0c07e8f3b1d5e3aac10e8bbc9d5f059c1d88b6507260f6c24b81cb0ab205e42218b5c9d571a8c5cc862917792e662218bbc96cb0ec41c98fab08a12d4e0a880fd17320f545a98b6520763f5c751d02d1d0d2d961ea8f51084e2daa5a9c1670876156424b86a307ea0d0419a80171c4e0ba43528b651f2e40ec0f182ed042e01ec37f87f90eee3abc81f8393075a16a45a94b6582ce10ec2aa855b0d460fd41a0833507e20fdc1ea8f5116ca41341d6877310121e3c2288b6a97332e64751842b08622ec2751cb99042a054407e816700f61bec37f870110121fe43f0878f0eee1c4c3ab8ea31f2e2da47558b671e0210fc8288b0a9d573e5c19d904d1d562dac5af862f0762115c7d58392a09b059c2ac849707260ec45b54eab84320cec7cb821501022dac1d88393092e153c2ad81b308ae0a047554ea3973203f47518fbd209a03f40a8821500f61bfc3fc8713209e414e0b38b551e0210fc58490518ab202cc24b80e2a09f085403d86ff0ff21c4c1748167034a021c2ac8497207a3c040db8f8101ce2c32826c21502a2412e819807b0dfe1fe43bb8167067616a40d280870ab2125c1c983b116b1410635986af087e405e2ac8555201312ac2bc4ea3842a05440b38b490b522d9c780843f20122c2a5ccc0fd17322dbc7cb8b5d1df63a8a804c55901660a1424b8f40a0070ec45de4f0d810e3c325ccc6a308862e647ecc2270c512e66221850d17323f0e5a481b716bd3dfe216842717612e8e103821116952e663518b3f844618a2286c44305fb1a8c7e942c181660a0e1428f4081fb2e8c14180fd05822cfc5cb82fd0a192cfe59f815105862f045cc8b7b17762eb635786b10d4a18bc32389d897331a8c7138bc1175a10d4107807b17321c043f08757043240240d94b9997822eb45c4c5a916b50b061418b6d1f2e2d6c7de82c081fb0a0c07e8b3f812a2d121ebc2171fb103f65d18283176a03f45cb83d70a1b2d6c7e18b0e87af0a0c17ec2c102ce1a9410d8b89062103f65d18283178203f47cb902716d903f65d18283178210c40a8821500f61bf4405873716b603f45b685c9058605e40e540fd85062d6c5d18bc10862054410a807b01fa0b060db8b7a81fb1bf440586cf0df6202437882830d461a9410b8fd903be078c57681e502ee0074826805307ae03f40054283a0020b045d1828305fa405c555820f2016054c03d86fb0dfe1c0c40487f90f721e3c3bb87e30a1a2c3c5b9831917262ab631785110c3114365d1900b02a60b0414182fd202e2aac107807b0dfe1fe43bb86fb10121e3c2868f5d0d46389c35986af0d4a)) (q (ReplayFast.packedGroup 6 0x2eb635986a51eb92e660048fec9703093c0048f7b0d462eb45cc8efd1de63e5c7f28f0717022dac2e48e929e0f3c1474d86a502ce044c00980a91732108c7ca828120022eec7838b169e672c2c7d18b369e0b00245974ef380122eb45cc8efd010e093c0b386a30d4a0bb47798b2f1d36044c00980a903c63ccc8008ed89733021c0048f7b02ce1a8c3528b9908762cbc5d881130b92004c0f18b6a9de7093c3fa8bad810e093c0b386a5175a3c14779900f02253c160048bad1e0a3bf412782ed1fb13c160438f7b02ce05ec820843b1e0a17245d34fd98132108c04381670d461a947798e9b0226004c05481e31db2389c5aa8b131faf0a147764ed988463dec76c807b0dfe1fe43898fa50b922d5c5c48b149f4b2c6c5c48b5c9db3108c5a48b0b050a01ec76c8f4e9de700247bd86a316562ccc7138fbd1de52eb6043824f02ce1a947d28113002606bc141c6a5010e1a8c0b381130026078c0548e9b1ef60a0c21d8bad1fa7055458d8b151f5717245854bad9fca02642118f7b1dca01ec37f87f90e262eb42d48b1b17130a1407042839d360e3435280870d46059c089801303c602a400a842300123bf422283f307ee0a0c288cb8917810a0e7f283b101323dec03d86fb0dfe20243fc878f0eee1144288854316360a0c5ae4ee59dca2dba7d2c099084600247bd8b33042a3e847cb8ef308763bf4598807b0df61bfc40487f90f1e1ddc2884fa180122ccc2d48b1e9eff08445a44f5d9d76044c05b8f5d01113dc625080e29df300242218efd087a108c0b386a51df22cb45da8b571d36044c58a80a91ebf0a147834f5d8146050a7a4c03f07263cd676586e49dff00240b386a30d4a2c9c77f8b62849f08741274f058012059c35186a516562d9c77fcf0502253be67bd83db1df13bf60aa815916323a6c5984ef987621a8c03d86fb0c42202431590489dd31da43b383209db72ddc2178b7a95ef1a8c57b4e939dd22ea26ffceff16f92ede24b8558975b3d245ae4b8d8d463bf25c2cb7b09422c325b0c2ed16c20c3a5c1cef904162d2a5c0cbbd08822ea2575c44317751fc67d081748f0305440a98b96849f1a8c7f3417d90161e0207ec3b101f9040e127808882032d241eb8ada81fb0e341c983350676143c1434009a002002408080fd02ce040c2aa85590d661abc8048ba88013040c004817d1d562aac21587f1161e2dcc1048aea8fe3002408180fd02ce15642aa810102fa3aac555842b1f2e125c35986af0d4a08645c0831505020a843f8857909562d9c589820f1ebd2e06004810302fa3aac555842b203a2baa0bec10101fa059c08185550ab2002435986af02fa2aac2158b831702402481f4b8385da2baa5c0c5550ab21acc33286590d5e1a9410d8311062a15e419184af05592bae08080fd02ce040c2ac849700122e3c7808b110166053c4dec07b1db2038a0bec10305fa05f4382c6a3057f08a4314417d80123b6a080c10300120afc080817d1d562c3c5c9451580f61bec37f88090ff21b943bb83eb807e000c1c9417d82020afc8234101857e03f40b381030aaa156c0048427076205f47cb8eab15562c3c5b18b73041e18bc22b87970eb61c1403d8101175905f61d88427057e03f40b381030aaa156c2ac8497001214545558b611ee2040403d817d07d514561ec82291db50afe00482bf0a2a3d723f8c0fb0d4a051c7988b3d05420c5228ac2bf0432059c07e81030aaa2edc7cb8559092e0024352842707b22aac28a8b9116d20c541078b4105020a840a38f5f16291456004810301fa059c2ac84970aaa156c15f821907620f6455584270d661abc35186a506760e4c3b9877710121fe43c786ff08a20fec1ed851500f604044de86f389e615e228acf97041e2b740518b52857f040c00482fd15560afc5c6450f8d460fd215fc00902060bf4555843501fa059c2aa855b0ab2125c1d882bf07d616a4287820f00f6051c59a450f871a1a8c3528f2f0b520fd45a480171f490fae21a838d0d461bec37f88090ff21e3c3bb845107260fdc19a83eb1e5d0afe1d8800902060bf4555843501fa059c2aa855b0ab2125c19d83930ee61ddc40487f90f1e1bfc22883db1bfe040403d820104262baa081c00901fa10fc2218103171e0afc5ba8b0f058b06dc5aa42bf82ce021c352800901fa10fc5c08103801203f4221810317260afc5bc8b0f036e2d6215fc167010e1a94004810317260c441918b848207002407e8443155610ec35786b10d461bcc0818647057e2c3c5c88b730b9218bc55142bf81fa110c081800915561bcc107843b08461a8c35290330b9205f403d810113ad05f637f87f90eee1bec404878f07620cec1c985a9092e2d2c2a7862f02f9040e00480fd08763cd40818b911d262e0a081c103001203f42218aab204a1bca081cf3501fa10ec043800902ce1a9407f8103057e2e4418a831105020a8418b8b411f462c5215fc423001203f42218aab0de6083c080807b0dfe1fe43bb86fb10121e3c15f82c51e6a0ec428a850f06760e4c2d285a7092e153c2ad87f108ad3cd600480fd08862aac04385a915d51bce07e844300121bcc79a8f97161e2d8a79ac0fd08861bcc0048aab0876108c7e18f3502023dc62d48bad16953cd68258b618412084c5a546f380121bcc7cb902b16c51bce00480fd08862aac21d843f0de6) (q (ReplayFast.packedGroup 6 0x133c37d862f10122a343c7854308a90b163518e2702ce1964352866307b20b1475d81131f6e005405480b707ea0fcc211843b07ee133c28886cf0e0701ec37d86ff10121fe43c787130de22c5c7b88bba8de30ec431784528d9f2c0c5de801f1f1d144608a8f7b16f62c345c28afb16be2de4809801f076207047dd895f00ce2b82162c00902ce2c8c5828b33012e10d403d86fb0dfe1c0c40487f90f721e3c3bb87e3058a143c19a834116520eb41c984970942156459843d98012059c74d8b231666025c21a807b0df61bfc38188090ff21ee43c787770fc60b142878015066a0d0459483ad20850b160048b33086a2c8c04b843b165e2ab45984283887a3aaa07ec0e50d46014c71383d501fa0b145c640fd81ca014c07e86a31c4e059c33286590d4a198c3838e9b02260ac400a83f5050610ec58b8b591776133c14281c98942269207ec00902ce10f428780151cde3ad2029cf7b01fa014c7cb8b991d363f4c07e80531f2e2e643528167022602dc0548015002603947db8e9b1fca07241ec8ba7162a2bfc00f851100f6108c79d8bb08a231bec37f88090ff21b94389803f01c603841d38497050214421ecc0fd00a63e5c5cc86a502ce044c05b80a9002a004c0728fb71d363f940e483d90d9e01ea1eccf7b1f2e2c2437d86ff10121fe4372871307b217245b38af91e9e007c140803f01c60e9c24b8511835a021c1ce43d98dfe1fe438986fb10121b945818baf003e00fc07183a7092e0e82029c0e50e0e3a6c5a980e50392014c8188b8c80a703f417680e503921c1c74d8fb70d4a059c089801301520f6428880530d9f10c480c40539ece07943528167022602a475d81151f6e3a6c03d86fb0dfe20243fc86f10e261b3c0db901b00a607d456d46cf961a2e245a545118d4a059c08980b70152005475d81151d363b8c5d28510839303f40728f7b0d9e3e5c5cc8e9b1f6e2bf47e98b990d4a059c08980b71fca0e34778870f15fe007c03d86fb10121b940e4803e8e1f3f9403d86fb10121c943728f7b0d4a059c08980b71d76045438785c9168e2d5618d816e96133eac58d4afd96ee2d7c2e48b7c8d9f03943838e9b16a6039407e82ed0e0e1a940b381130152004c32c8e9b1f6e0e3433183d90d9e15642aa84cb09e622041d887f48d9f03f417680e50e0e3a6c7db86a502ce044c00980a907b20e34778807b0dfe1fe43898b8101fa039417687071d361a940b3811301523edc1c68ef1036e3e045868b851e810f6635186a5010e078c76c40fd81fa3aac07287071d362d4c07280fd0e0e3a6c0b38fb70d4a044c0548ba307b2156424b8afd16122d5c07187150fc21c04367807a95fb03f40b383d90ab2125c07287071d363edc352811301522e8c0db8b771f022c347a0842516f11b3e0728425208d0f6607280fd07b21c1c74d81670d4a044c00a86cf15fa2d52367c0e501fa0f643838e9b02ce3edc3528113015200545d181b70d9d2bf632c8663073e0e941e284c88d9f03945ba8f81161a3b6c7a0849707490f6607e8eab01fa2bf474d8b5301ca3edc1ec82230d9e40ca5a9c15502962c1a367c33b085a2e8c3528167022602a474d807b0dfa1bfc40587f90d9e1c4c7e18b5317032c2479f80e296a71a940b38113016e02a40bc800b003e06dc57d4afd81fa3aac072870780123ad207ec0e50012059c35186a5010e108c221844120023bf407e8e9b0226004c05481e3071e1c1c5ba8b1300f61bfc3fc8713036e03847ee8b548e0f0394352808702ce03f40898013035e1c1a1c7d021071e2d7a387d00115f22dac00f90068e0f039482380e5174640040438ef881fb00242218efd2002110421180870d462c8c5978b311656081c1d8807b0df61884404862b0f1e3fec58e40e580123dec0b386a30d4a093c0728b271eee2aac0898afd002a03f410785c91722389c1fa8b8f084610ec8008b93172e0ec40ab8e8e81fb039477f821716c5039612781670d661ac43518b8101ca3e5c10c8bad17320fc41fa904516a503965c0800902ce1a8c35280fd01ca389c1fa8b2b002a044a072c0fd049e0bb45c08f7b02ce199432c86a51d263a6c75d8113175a0ac408a8015015202dc10b8ef30ab2125c5d28bbf0b922d5c5d38b1515fe12ac142801f1766039438788090e0e033423a8f0517392efe74d8b69161605547714ba582ce156458d8b03175e055400f84ab1f4a2efc38788090e0e033423a8ba51e0b0f041cf4ef3842e1a9474d80091ef63bf42888ee31ea22d5c58a82851302070448f82470c2226ba771c6a502ce044c0548e9b1ef610c42e48b4916160a1407087150fc21c0403d8095166d14460048efd0d4a059c08980a91d362f047d2900b0e2a1f843808f1300f503f61278b810012059c35185111702059c07e85590aaa0e341278f7b0cb2198c7498e9b175a132c10b84f320023b8c44083b1039217245b54ee382ce3a6c7bd8b1b16de2d745a382851fe93a4e7de8b9881fb093c5c0800902ce1a8c07e851187aa0fd400a8e6f1e562cca07ec24f071a0bb45c08f7b02ce3bc407e8f05175a085c77285110b923cba288c6a502ce044c0548e9b00123bf458d902f16ba0a147898f4081fb093c1c68ef100123bf41768b811ef6059c35280991f423a6c0898bad0152085c772851100f61bfc3fc87770e2603f47d284a11dc5) (ReplayFast.packedGroup 6 0x2b445ae8b1b177a2ebc5a38fdf050a02cc04e897f1e820f6c1c8897d12f60f3c20b40e98d661ac420e813f063203a45ac8adb166a0fec08c890081d31ac4359841d02f603a218cc6a516ba2c6c5de8aef1df60a141fd82c312f90726024808505fa020c35186a502c603942e280531cf62db20e1c3c90089014e02981e282f70a1436940e98b522ea457383fb1335014e052805281cb00242a940499f7a0122029c00f0081013e78f8056809301240278fed02a2053c3c08b5115562c4478085a9171d013e0278b270a1a3bf2027c50d0f01012635986af00a6070c7f681c90092013c0729017071a0c62072c43f07b1013e332865905621a94161804f16ae3ca458a404f8cca196415880e5071a0b0c18780a5009e1dcc14290271635013e16186a30d4a25fc1ee8513161217241ef80b316ba2f040bd81790ab2125c0d080e90e2a1c4c3f087f90dae1ce438e800b038a041400d804f03ca04540348aee8093070c38181c3050e07240e18fed0586199432c805305621714187870d014a196433185550ab2132c27980488e1b0b0c187870d0e1e1dce8138b5c8e1f0a1458985a916351c3604086b30d621a8c352897f07b625f420e8417005237ea187c0090d461a9455d8ab51d462b420e4c1c31fda059c1c690412029070e332865900a60ac4004821d03862c9c55b80a5061e2c7c58282850cb2198c2868b2b099e072459841c3843a014c35181c3088218a20e1c0e50a1a070c383cb910e0b144c5cb41c38a1a0bf42118af50e0a02cc5ab8ba7176a070c7af47058846144c57a8b5b168a2bac0598285013a3bb2187c4410111014e029824f1fda0c3c3828f01071a0c64780838d1fda0b0c38390270b8e2bda383cf01071a408a382c703050e1acc35785c50aaa156425785788b8b0b0c35186a51f06144c5e0430f80a6093c1ec8f01050e093c029830f07b23c042a080e50b8a1c0e5a886cf971e16a455545c581be1b3c3fa85c48d9f0b0c813842301022d745a38179013a01ec37e880b0e361cdc0e281cb03ca0f6c7468105000202b47908b0315de00c47a343d987b22e447f98bb487b3144c5cb902717810c3e0048abb15a2154c162cf010b522b1a0e1cbb1013a2d020dfc00915720274565405396d2014c59090111e02059e7728b66809700bc025405385fa110c02940fd80523d1a072c0e5041a082c5a840e59efe2d8a039c21d1fb5014e5b4901116410026352816700a60024072822506220c5418b8281054203f40df8f3100e610ec5d641bf81fa03940df805281fb014c07281670d4a089418a82931ec2014c07281670d4a089418a82a11f2e002477385111731039602981670d461a9407e80e5022600541fa808708760c4418a8317050201ca07ec05302ce1a8c35280e50226004c78180e51d36014c07e81c3061d0a0e06587e10e19070e0048f7b1eaa17247a940fd80a6059c352822906220c5418b828100e6110c38240738d4a059c08980a91d76045474d800900e63e8c0ab8b4480e72c1c0a68b188013014c004900100e603f40dfc283161d03f60298009200201cc0b386a5044a0c54150828106220c5c7cb81bf1d76044c07e8bad022a02a421e8f33041e0c3a0dfc16700a6400436780738012059c35186a500e60394089801507ea021c211843d16c20b12004d00100a60f640b386a5044a0c54150829306223e5c357870306661a940048167022602a475d811500a63ce418a828106220c5c7bd86b30d5e2eb47998143041e070c0df830f1072110c033824d0aea21644318f6310b90026352805302ce0c440048f7b0d462e64590820303862c8c3838e470c491c1e5978b1d160a1acc32c86af0d4a198c22184411662133c2ba89cf16551c0e02983d902ce1a94112831505260c443578703066603f63528167022602a40098ebb022a014c112831505422eb404084231d8201ec07e8b068e07014c1ec81670d9f1a9411283150526002459243d980a6199432c83d90d9e3a6c7db86f19f623fc419182ac8d9f02540048b1c87b3014c0b386650cb21a8c35283d904020c4418a831705021b3c74d8ebb02260ab408a801301520c8c0f18b831e651b3e352805302ce08041888009163e08147b68b2287b3014c0b386a30d4a039408980131e060f6403980531ef61b3c1878afd036e3d0a367c3d908461c1402943d99ef601cc02980e5058a08841148afd061e3f0c2e49030858b1a940b3811301523aec08a8e9b00a60c4418a8317050201ec37d86ff10121fe4392871302de038458340e58e0e01ce029800902ce199432c86a504360c4418a83231ee60ab2029c00902ce1a8c35280e500a62c9c5b98f771d36044c7db8013002a02a40398b911c4e0fd41f98b8f010e108c21e843b07ee078c8068aab172e055c38140738012014c7bb8b270d4a059c08980a9002603947db8f7b00e62d447cb8b63071e17245558227058a0f640ab8b970a23110c75543d981fa01ea162c4231d5503f637f87f90e263f74070407381ca3b24029c0e50012059c35180531c4e03f47cb838f05060b1403980791dfa10ec2ac850f07e22d4c24b833506820fdc74d84af16462cac5998b9b07262cbc3b98df90de10b163518e2707aa00240b386590d5e1ac43528663058a3a1c5c68b2b012e3a6c089801507ea0fcc211843b07ee01ec5d4864715ee))))) (q (q (q (ReplayFast.packedGroup 6 0x10c7cb80531fda089c0048f59156d039611381ae80a7014c5c880431f2e2d8c0728aab0b922cf40048ac301fa0bb2072ceab08861c12029c6af00a60cc40218f970d4a03945bb8b4116d20c6c78a410182fe067a072c04300a61abc19880e51f2e068c0e282c3034a040402086b30d5e01f404085590aaa15e42798046838b1abc35886470aa62d7a080d0110a260b0c5bd8b45063604020d2c6b30d621a8c352802b00523c5c0178ad7083e239c1ed88e28347010c0bdc2271ced03967cb8009157e039428886ce80a7014c00480e91585014e0bd804300a603a47cb800915a2409c55e405380a6010c10c86a308863f420bdc00901d22b22029c0e901c9012676281ca8087010c5968049164e2e8c59186af06622c7418d805302f62ccc59186af0d62191c17e8b2e82f72c9c58f8f7b07ba05ec04d814b00f61c043f0875706361a8c352874303ca068c6f18b2083473dec0e081a905ed05ee22186a30c56187a029c04900862c9c357833116462c7418d8b31163a002455b8b2d1ef61acc35786b1165e15d42b083db13ce03f420e4043808601245c88b3d028e05ec7b5870716fe2dcc59e8b5115561abc19886b10d461a9432381a31d9a020c04380528347026c102807b0dfa202c39b86a316c605e42e48a0b038d05ee5bf817b0e090686016804482f7110c35783310d461714029c6b30cca196435785550ab215e427a84af05620aea021c05300922e8c33286590d5e0cc4021817b16ae2ddc5a0831b013606845da81630562072458a417b8086020c024805302f6058c0d286650cb20ac4357833117461a8c35281a3038a2cd459b8b47160e0a1418c41c582a20c6c04d8f6f07ba2c2403d87010fc21d5c0e285c9169207261428986838b05445ae8b6f050a1ba20d1c6a30d4a2bf47e08fea82f701240e2817a82031a8c35289b70a2617245e040438d5e0124198805317460024359810115922ddc5a0831b013614340d08bb500862d043598ae9027e1b4a0d0cb4102a21a94805807b13721bec07f88090e4a05cc2b08bb082031abc024833100a604040d181c50392068400480fd157106865d1831b03422d7435786b10c8e0bf45ac41a18d661abc115804302a2026c218831b00120f5c2ac849703420b1455a43d780121a8c352808703be0794775422b80121acc3578ad1008700a405080430d461a9478641c98a822e8c359813f034a021c2aa85590ab6125c0e48b35168e2bc456c809103422c1c7808b948393054418d809b04562b6c08c81c8845705440e4811915de10c40d08ad50b523c9a0e4c6a307b1071602481c501fa03920e2c6af06621acc09f81c50a262d120e2c31b0a261b4c57641a397462d2c59c8dff16fa144c5bd83df15c2023c0d280870ab2125c0d08b0d1e023c22080c6af00920cc40298ba302a21ac411581a303921b3c08080a1011210fc323855305861c3c1eb86fd10161cdc0e281790ee5071605080290d661ac40e281e500da37ec20b455396de2cdc5b5831b05fb18bc50841018092014c357833103461acc35886a503fe04fc38185530092014c357833103461acc09f87030392199432c810102f22e8c0a8843f0e1a202c37e82fd0e1f1fd45d4470d85861cdc81381c503ce2bba381cb371d122b72369c11911e51b3e00486a30d4a2b4455e8ab90b920b0c55441a38d461a9457e8fc113ad014e35180530446068a029c6a300a6171e04285c5810618a22a9cb3515e62b6a029c04900a614365b482c316ee1abc1988b4106361a944dc43df801203f455f43d982e623bc39583dd1f110c3e380807a83931abc024833101ca03f435886a503fe40440bd8513168a2bcc576417b8a262dea029c1c90092014c35986af02f602840148513061e2d6a1ebc4251e790726024805317461acc357817b014200a40e4830f8886010e2aa85590af213cc02141c98142054480882c302f20c3c37e880b0e361cdc0e281e51e36072408a810501662bd2187c2fd16f22d0c5dd809b1fed0bf6212807b013e027459c41c98052028435986590d62198c78d806d027a3c6420b80b5079a0f0c742417b8d5e012419886b30cca1964358841d027e05ec22181018aaa15642bc84af056204020bdc17b0d5e1acc2ba8b5f15ba2cdc5b68b6b07f60c6c2b089e680a72e8c0a8800915762b2c55e8abf013e109403d87010fc21d5c0a880090d661abc55c80e50636110c2aa85590dd215e414284af15690126024800901d22ada024c04900a60722176cb9317221acc35886a315ca107409f83fb050f046447e41c980122b0c0b3c07d1d0503a60168e2a80a7199432c80e916ae059c07480091592012404186a30d4a058c0e482c300a62da20e4c5c7176903a67de80490cca19640e482b1050e03a4187807d020200a40e142878eaa01220b3c2b1162a2d9414286a50fe5040635986b10d4a107409f828705860404176828516b22cd40b38ada85db1a945838b1702ce2b52143cb6b166e2d2456e8b0b07f6046414288d882f70b0c28986a515da2d145dd816782320fec47141018d461a944bf83db12f903a602480e916a2021417e86ce81d3012404282fd050e012404282fd05da19640a2866503920ac4074804d07ae05ec0b3870f204e04020b3c6a30d4a059c18cc2c3173d0c3e0048abd05860c3a0bdcef100121acc35886a30d4a) (ReplayFast.packedGroup 6 0x1aea5b3c51f0acd2d963cd87c90b26194c23b4b6386f6124a5b0c687099d2d7e34382aa96bb0dd45adc46509212d661ba849496af1b0c2bc4b538e361e5c2e74b5188ca123a5a5c1d505b12d2636186ba968f160c2ec4b458d8e0cba391c7230e712d0e3de856496831e84402868c967b1e7423c4b3986e2108259bc22106212cd636286ba8b0f161c2c280188207091c0814b1b8a422c6a3b0c761063d2cce3ff8690966307542ed4b2f9f221a32596c1d505a92cae0ea8b2984ce0b52593c18103b92c963ff87da825b0b8c0b5812c96473ed4590c7b1163f1ffc3464b1d8d8e1aea58dc45f0a352c6611082d11ed12c5e218877e962b39040444b13867e3f52588c03500d52c3e1f883f506823802586cf2d0ee90bde103831b05ed013e04883fd004a013a585c53702852c26014806a8aef056c05e810a8ae315dc35b8570960f030c133810a960b02943864b0382b603c257fc15517112bf60cf826904fd273e19f84bf139d015e04980250806015a505c5fd14152bee01683d100892be60b285568633162c18c4af7802a0e922c6c58d0cd92bd629d86ba95e70d2c1a4866c95e308347634049841a0b0c0244aef88ca1232576c3290d752bae22f851695d30f1c0224ae784ae1b141974ae5887e0e92570c42b19252b76214877e95b705840444ad9803a0edc201803f15ab3ee402a4ad18dde1d6422b4acf82c603c21c4c5a307112b362ff85de8ebb1d7418e4acb801a0102564cedf1d852b1e10e8252958b087431f82569587083c7884ac18c0a1aea55fc5390d752af6161820d03461cd455e800503952af6161815102092aee1818088955705945554ab989de11947324ab78ac6114255ac33707252ace30d808895630d141c34aad88862032555c2291c192aa621f84bf0745282e2c185de93cf17ec2ef49cf887e0e724dbc1650ab125fe31585ba92fb100c02a497b879e011a471c69f057523662b1817090c701fc03e831083fb07f435d483985660c5240dc33f0705206600b8384902f166c0cf48159c2e067a409c77f1d8520463bf9048901f11d4066480d8452189a3aacf790eaa1862405c44110130cfc1cf480182c23aa23fcc22906211fde19f83c1070d1fd63c784508fe717fc35d47a38f46195a3f7c6f50e16032a3f2c33f070d1f8e39d81c6868b0d141a1866c8fc300cc0fe841500d91f7e0a9877e8fbb08a418947d7879206823eac2af01e51f4e22f835508ed0abe34382a8854f0a9c32f82ae834b08340d247cd81323aba3e5c4291ff51f160568fc88f871a9471947b98292038a2cbc6710b2d11e633984788d1f19bc34744778ce611da3dbc2e11b85166633885988b2719c42c945958ce216523dac8010f951cde40887368f0f20443c3473d90221cf2390c8110e411e9e3fc87a68e171fe4385477f90122dc2365c8090d951da6404877e8ecf1da43b347418ed21d02399c7690e651eae3e287c28f531f143da47a38f8a1e8a3d0c7c50f411e363e2878c8efb1f143be47238f8a1c8a3cbc7ef0fb91e2e3f787d48f031fbc3c547778fde1f323b9c81b0fad1dc640d87d28eb71d6c3f2476d8eb61eaa3acc75b0f2d1d5e3ad877085cf1ee417347558f721f8a3a8c7e10f6d1d3e3f087a88e571f8439546d790161b5a39fc80b0ed91ab640c86ac8e73205c3564737901e1ab238fc80d0d591c6e40a86ac8e33204c35646578fee195a2fcc7df0bf10b9e3a882e68daf1d3c173400b8dae002a365c6cb00151c561618151041a0bda389c0b31da90e3e0a3838e8e1f14ec729418b8d06062a386c03b1bf5176e35185da85af1a9416b45df8d46177a2eec6a30bb9178635185e08bb31a8c2ec42d58d4a0b52029c3d500a51b5600486d48e0f0d1c70a4705805a37f2381c00915a11c060048ace8dff002456646fd80122b2a37dc00915911bc60048ac68dd3002456246d380122afa367c009157917160048aba8aa7002455c451180122ad2286c00915650f7e0048ab087bb002455b43d980122b0a1ebc58506a10e3e056811702090c662c4801885fb1fbc39f42ed8d8e375a162c0b51f0e03c20d2c15105860694082424f8c16105a115c5a3070906960d281ca839318040ff41a59f3e1c7a03dc7b90eb1014e02186650cb2014c74d86f080a701ec02980a50cca3b5c13f407b838a014e7de80e900a6010c352821b06460c440b2807d1fc63cc40048abb159e2af4217820b02f2094c0f281c70e6e202c37e81bf00f5014e7de80528347202438c405381d2002455e85c9049e2b42021c04300a6068c0e240538086002411580430012072402981a51f2e0e3c35783310086068c74d8009157e3b8455a8ab902aa0c6c1628ab301560bb40af8acf085e01ec37d86ff10121fe439287131d6205d2176c0091d362ad475d811502de1ca439587f90fc21c4c38080e300f6125c211842f0ab22b3a162c009157a2afc3588f65156207fc0f38932834b010c00481a50457068c56141a5808600240d281c983462b220d2c04300a607240d1c22b034a1acc0208f4700fa068a115c0b71f0e39ba0e4cf7b07ba2e8c74d800915762afc7708ab5050a055403d86ff0ff21c4c7ad80ab01c107160048ac0834b00ac35986a51f19068e0a18eba80a7010c02980a50d661a940208e9f001a00ac7c540539ef60024564824f15a217247de8abc8087)) (q (ReplayFast.packedGroup 6 0x8fc5b64cb38ffa1a32652ccb3194a158465a4a2989be13842698a28a037137c2698876a033136c4494f1b8d4a3c6a578c15115e101260a880489fab02647ea43eb81320faa80bc09502e139ee2148e7a95ef110457b412b85be04aa4bec09312f92b660498ad88f9702743e54fbb803a3eea75dc5331d753f4601d8fd09f73057c7dc501582be04327d5c0a31f553dde0118f7697a714f45e94bdb8d8a2f6a809c5e71bf13cee05e8f3a86f317941bc4091812e02425c2c52717092c0e05e8b02a02302940e14e138012384a806c6a502220054351810f010a0fd40ae8042968f17f45a34ec78d7e3b1a805c15f1b9d390e2e98e42a013194c28d50078886400e1118088a00310fc2558b129fff11342b24ffb85a20cc20f5cddb03d53fde13682a89feb13bc2464ff38bea2e227f8c17f03612c96592868c851f0a3c2ed4bc18c6e2f047304fed8dca00fa7f5c26705ad3f9e21e82230baa188a7f2c44302ca1552670c90b05be274263ccc7919c217bc2f68a5299c331e454d85f314b531e62f285e90bce295253cc9570be229e2638cc7118f233827f1c533091d3f7e34383a09fbb184451a4fdb85b207c43e14fd98d0e12fc1564e6d896e39b23f5c7eb0c693f561dd856308ad2c260508b089fa700ac7014fd183e23f262d18fc38302067a5bcc15f16f104ae292812a9f831b143234fbd85b20c5271dc1871c753ee621d85549f6f17fc2c483e70bb13ec6129860704b5188629b86c31ec1187e30f80870c413eae0f98fa5806a01a27d1c0a515f53e860d08047010200441ce45938be6164a7cfc6771bf93e5e29e81429f2b14e42494f938a42117c23b4f8b8ffa148422f8f8a8dbb1b747304bb1976215a27c7c149013626f27c6c32306253e2e3cd847698e3048408b8c709f1318246f54f878cba19ac1584f839b3636442e48d449f03055c7b84f7782423dda7bfc1f500d13dde04780549ee71a1c1584bfb8a16142429c846509252fe65fc8bfd07522fea5f5c3a917d5301e6038c050752302a7b7cded0a7a124a7b6c8031cc13dae36d84549ed307046e446e18dc239826bdcf6918420ee46bd4f6987660eac60f4f67875a36027b2c6790d193d8e0b585689ec3181c35d4f5f8b4217027aec0530df53a7e62183fd17a134562908e9e9a27344c1d88d14834b05e40d24f5b8afe179c2ca4f598cce196c2654f558d8a3c127a9c53916a12f561d68d7e96c7119429c8b6297a7182c03384208d9b14ec3664bc7978a2f545e1811917a52f165e28bc7023a2fba5e2c121022e2f127a8cf4f18412f6e126833297b32f6c1d48bd89e9f0ec41db8d7a9e8f2c3402a4f4388ba11da79fc73f06b93cf60f8825287d71bac3bc83b107d50bde0a582f69e77056c25980f29e670cdc1d583929e6314ec2464f1380523c4a74ac02f1d293cbe00880171e57373424847838ede1e0a794c441073d3c9e040807f0c513c862068f1f86820fb278dc0691bd601b278cc1571ef13c5e2358f15869e19b2789c0a100893c363b08e609e1302dc0894f078cda10f42e8834f07dd1e5e3cb87b29e0b1a9435d4f0188ca3bfe343866c9de717cc7794efd8056011a77dc4fd1cc93be629b85749de70d5c2c94ef18d7204fc09e803100d93bae38d878108150de630885810b950d9e1b3837900313b9e1708ee5846e07ba771c1a91db7346c69285c91a591fae3da87ea9db314d436387f29dab19cc6ed44f789ee3a8a766c25706653b26335827e9d8f13d47514ec58f4211da32bc7a10cad3b0e30186ba9d8314f420e4c9d994a327408c8c589d7713e42464eb58ffa1a3a758c53309da2d42163c66f058d3abe2fb8b2e9d5719bc7c94e9f88be11e23f6c7ed0e35329e2bf859498ef189c2ee42c785ba0b1a637cc6f1d3e329c08e8c768e8f1d343a34c6f98de337a371c6e3100d3a8e34186a0967b2cf438c4b6b96d611da64fc66f165d31be64f812118dd3a7e08b811918b531e608e8c789d27087c747c187035d3a3610c8e768e9710fc1cf42c78bd6070438f874b058d3a260c6818f0cd91ef66e384db0a861ebc3de85669d0f0cfc7824e85885e1dfa048c09101362f1a73dc55d0a9132361fc84031919394e05181f300d939066c083b71b2538ce22083a29c5717ec2ec4e15842e07c4706c18103b537fe2f68b889bfb16646ef868e9bf711ac25e834b0cd937e62bf85929bc700ec5584dc387f60fe462e4cd58cde325e34882e11f21324e170823b1be1324631a8bc18dbe200a147c5e10bfe0fb2144c2890ca20a3a570cae1192e10c46484bbf803a0fec02a4bbd87760edc66a4ae1884a2b825ddc14f016604125dac21b04a52ece10d831297631eac39c480f804e203a5d7c5c90c312eb61108088975317fc2ed4709877211d4384803e974f0b3c1864ba5815602cc62747098e1203325d1c03b00312e7e125860b00be07fa5cec15b017a03e25cdc4ab173310fc1d14b9788722dba5cac2d11c7d07ee0fd825d814601b212ac25d00fe09525c9c2ff04da0b525c8c53d00ce050a5c7c21b06292e362218df6971315f42ca4b8588ba134c23c4b838ee21f1a5c0c6c10d752df629986ba96f714cc2464b79816e042a5bbc36f09292dd632c86ba96e708841894b718bf61aea5b7c347073d0e2e35e86ba87030e04008838a96db1c6c36f863696d71e8439c4b698d7e) (q (ReplayFast.packedGroup 6 0x99c3d4894589c219dc7308b1f0ffa1ec43cd89451f25194622f86730c1214f41338677163e2d4c3d88651128b0d4c20b87c30fd30f5480447a98a4e19cc304853d142628e44bb84df05c22dac35683530e8210840268ee48e730dfc39c8a710e72251420f8a9912ca280c1708a4e8e730dfc44f837f20661ea422f90ab14be28d439c90e50a2632d23d4c67306fe40cc20f90ab0f52439c4f68a63129e0b8481547a98ce628e4728902a8d2b03ec3e1441f883e1b043528267057209fc3e185a1026a1aea20fc6a504ce06743d4853d214a182434e869504fe166c0ca85a30f8604cc336905b083d1ea645885b106fe1ea44a48a7b1b963ad486c47a986fe43cc07d90330b6219cc4a487a90e7229844a78a5f13da0b843f450f5856a397a3d4c673146a39443d450f384ce1f0a878c4d5114143b626c88929ca3278c170893e8e73117c33983f706aa137c23b8a2d0f4242ac1ed8739141e0b844b94cb586aa112426f8e511f251fa639b87e921da113465a50eda1da43c449a50ef8c2218d26e5c9f912ba372c53e50d9948e29f41bcc3db06f11ea64a487390f521cdc3f490ef21e643d46e590d8a1eb435c4f650f3a1ae2982877d0ef12b92dce16c8b7305ad43c6308904a9b9708ec6e58635089e3f72877c7370fd227e453e90ed8c2243ae11d86348fcf1dc43f350e981f604f2859c181216540ce29090329c93041c72450e788be0f6c872c4df06aa112423b84050f021e7a871c23b0641438607d813aa1bf0d547c94957a1be17dc2f48956a1bf29042f58940a1bb117c6e950db9636298c1ed8aa4a1b3253c86bc45f1ba941361aa8a2ca067147c2918a3ca05714848558737149e1ff48264a4f8a4228bc54284e316d5251652785e90bd62512527ca4f0bee2582542ca5106aa28ba53cc4e109c621e232aca790bca17ac4ac46518caa19448154a6f8be2327a532ce27098928a653884e5144927c611c81e893bb27744f84a23846e0c724eec4e513b9287e55285eb12ed287650f8a29143a288a516c5212065289e85f82d4943f287c5138a2c943f299453784dd143d289e26b84e3144d28b651684d5150929a66948c27036e354a511ca6909b2288a6d5d07105fe041c07982a686ff433c1bf836d0a7603640ca8daaa1ab142424650d38b421aea868c0a304ad433e06c853b0926433623390cb88d237ba864d0bf05ad431e26d84e510ed43160848e2ea18721e426e88a0a18302042a84dab827a042400c4d0d9a1a36ac2b18d109a1b157c2ae8d0c9a1f343c6d485611b5d42fe1398275003142f6043808104ad42ee71383f120a3414426750b98a8637a285bc3db1b0542d611d831ca167085c0ee49a18cf219ec4d04e4385aa390c33650b1819a3a940b850af8e3e1eb46ea50aba15642b62f485eb129d42ae4b985f714bd296e52d85eb0bca25d26c1c5431686371a4a4c9490bd217ac2f2894a92e325c42f485eb129925c64b885f714b9322e6c88d8307fa322a4b1c5e50bd6258a854c46509e21232853c44107394296304908295470ba46f84a5b954617c44b949499292296c2fb896e95370d041f949498bde17c44a4464b88ca192a4b3ca9b0be217b44b34a9b953617d44b74a9d92e617d454e50a38c0e3c1284bc6a5212d192e278864aa14300c40518068a13f38ec16a4e2f85b238bc16b509b8a3e426a84ec6050a723d5284dc52314a1426669381b71849424627290910b29425e1368f00a12b19a416a509386a6124a848cddf0d1941fe2f3907ea11f09b418482d4a11b42345288531121d4236294852b1201422e2918a46947f17a42f38a3e8b9f17ac2e7495188c2254280ec6072039240e28f8525120542262fa87369d8b3b143e74e638a7a398a82cd0590d19421e83583f0a10b137c1ac8476a1071a946f54e4d81f639325b5c45f16d542061ad8b64a0ff17ac496507d80a2322a83dc5350add16ae1c884dd0b561a3283cc7710ff516ae401878b0b5541de2be86771bc12dae3398b6aa0eb19dc3475073806601c278ac34d1e2941b62f3906ca0d7021c040906aa0e309b417f82d6a0df41bc2fa85f3129141be4b385f714a541b62f585e9128d41ae129906691f723ec83588f90a52240a835c52b0a6228f247dc52d0a4e14bc47d5069806601aa522c9070a622912833c43d0c8d41961a3843907dd39367268b1aa0c709b418582d4a0c3117c5a9505f85aa0574086505d8452191a82dc34d018a006282cc7fd0f5e371a82bc08107e941560b588a8a0a702141894df982d620c23edce4d0a351ed63ed87b51bf1414604280f096871ebc5a1504f8bda4102826c4e11cc1412e2278632a093195428d504788d60062804c0fb16353ad63b987e696a7160433b86151d69192e34184c48c931e843e745cf96a6192432585cf0f2e146a5a9c71f16a61eb48044b258cee2c941bc504582b602f408647999b8e1e645c250438f5615a2820c7370ffa398281fcf1707e940f66a88cf70ac23552146c1a90519287626d84e5143940ee00c8275206b11b4336503388be2c6c3cc84769b7f28e454783910a8636fa818c46d01da2d82817cb650ff9204604f88109c83390461347bb8f5a1eea816c6c30ae913fe27f856e8d272014349502b968211da813c03b084140961b98420a04705ac810c7610d2140761268fc09467137c2708a32996b) (ReplayFast.packedGroup 6 0x28e453f84df15313e2e50989f91f16398280dcd771aa60c6c6844cb5996a280a3d9d01b0f653b062a188a69b7b1a243364b6180ce3b02077c0ef16c1365629b8b68817302e405d866c967314f459c4d8b937e271c87d89cc996b27f44f189ed13f2150c65a4d79817e132a6aac3911b79351634f8d7e99db35e46c58d951a5633b46a28d55084e027c024c179009143ee224835509be36da39ac7350e492aee1808abaa1f3180435190f78a6e2c72845c521211543ce019806ca1e314dc26890ef8d8e15e21f1c3e31c112c3e20e83e3961e0f8c70850ed9082138c41e50e59132138c43d50e3913e138c4404893a1c643942718892a1cb21dc871c4d709ba2892669ccd31139436e44f888109aa229a669c87f09aa2292668cb2716512f9e6698be70762334286cc4cb159e1312732c53706de399423385730d6a105c7088570a1af01fc03e8312a18b0cfc1d050bb81b22db285cc67b2055413e338904e8ae714dc2bc44f589ea15ca85ac1eb215f1b0c29b8f04a13f0ae4197495181021562451c45f12a11c7e26d88a283d71c7c13381eaa137107c85d506f8d8a391c199506d8a4642ba82dc60506de105a0f5c1eb1161412e33d86aca07f0da42494ca780760e1454ec017033d1dde3ac872c8d5b15fc2f38de084831ddc2ca41eb994e090406c87c301f607ac356853b0d4a2a74453846509260d4c01d819f1c2e19d46fe502b8bce3b92356c4db0d592d462778b509c7700ec40a4ca784822a7444f8ca703d52a762f38a9c994f22f42708ca69b5718142104a4f8e7a1d7a3d8c2670f62293a0f5c1eb1181293e5c982ff056638ec52786871b552e163628b849edb3e6c22847778eee3db23dac7b50b99329e6538e609fef135c4504ee58d1a329e3fe87c9194d2e16302908296db0aec13f4a1586b60d6450a47338fa21ccc6e04651856a1942527c26d213e3fda3f5c5e7047e1fac65341eb83d622c23d8c01321891e762908a7083d707ac12087b10f39259e2788b508f631a0c36086a504ce0ae438790f304fe13dc09980d5026a0ccc1978f050436190c0cf860d04ae005c0408387207e10623cec1eb04ce0ae4879827f01f6032406c88a71f6a1ec43ce8b85113d0b9e29e8eb483d709040f588b684770d6452341eb847609040f58bc110e20b9c387851f117e22f444f85b7149d0b9e3388891117a213417388a68ca3036413f423b8ce209040f58bc110e208ec38790330e1e19c44268891117a194444f423b848207ac5e0909b109a0b8481580fb04763faa0f5c1eb0e3f090445b41eb8a7a1a9475a81eb117d08ee1748c9283d714f412086a51d6a259c77288710e1e2134133851f0ce20b8411d87370e3e1d7c3d690e3113e2db486e80fb05b204fc0de804d03d52db6338856116d9259e4b385e50bd6179c4b44ee5848222dc87980fb109a19c4772851f20571c7c3d68fb5114d40267da8a8c9dcb0b844384d758ac235d275ac605071517362bf85cc83d70b8411d81ea9ca3160433f86111c9b06a42d64e4381b2050a6e5c43b0aa11e5e58d87970b950b9e23082e6978341b48374b4386b619267c986490b312c8e26484cb087e1552527c89121ce220250fc6a51c851ece87688748daf43c443c46ad8cf22c8a34ac2e916511a4e11b8dc08ca308ec3d9437f88d637ba173c2e121710906458824105ce19441bf889f06e2182429e841709c2099c1ea87c31c9a39822a3c46b072e0d42120c8bd05ce16cc1bf90330ca2227c4a484e10d260c5c45f8241129e08e473088030dbe43ba120c4e108be0f6c22686ad0a8a151c22684e10cde045415e87a91782398411982410ffa3f3436b87368d27099c3378693112213841ed8b248d272524530897514220b8438f87ad0d2a435a328c6930ca22a623d9c2e10e3e37c43d682e9143e435a349c6930f66429436088c08f670dfc3288a7f0ca2099c4b882e714c625dc3d98a4f0b662a9a527c6df1467113411c86368f671ecc34a90da8d5b147c5a185168d270b9c34990a50b6a16cc36446938a3e0b9c1bf90ab0ca2284c4bb8a7f05c219cc38f86ad0f5a1d9c86d80fb1fd616cc17490b5154d19462da82e6883f10ec1f842e79b96293c20f865106fe2a5453d8a3505ce28cc52f83551f261e843494dcb949e107c5524b53847218d2527c41f0ca20dfc4608a4f214a1b1452d82e712ca28bc5388a970472138c7308bc10ffa200c3cd87311f262cce1db81ba928b11ac33642e786fe182485286c5128a296c18b8115057a2ccc22784e50a3e19bc7308bc10ffa200c40282330472090439b86df0f560b9c8258565086e151c7bc4b338d8a22fa4a2c53d04ce25145124a4f883e1944460837f149e29445178a7107b60d542718f93145a1e8407d880520e22c7e34889a8949f42ac1bf9033083e19444608a4f113e439c4484a4fa156099c3528a25127e286c27087a9146e1b1430186bb0f8604d407d827f21ae0acc3d88b3313191ea6226823917811ce61ea84168ca30dfc3d48a710f522a543d4841f0e72148454c8a2f09c619423d4c37f0f5229ec3d4841f06fe147c53f895d144a27e42f584e505c21fa633b8c9e8f53107c39c87a91466149c304853d08be2a9433b8e61163e1ff43d8879b1f2611e41a980c9027a1fa420b4a1f81f63faa3d4c41f0e72149c3d48a1f09c219423d4c6090a7a)))) (q (q (ReplayFast.packedGroup 6 0xd0483383ec965f138488e4a2394fe288c54c48398156038a02ec60300ba1b145978b3310722d2477c8df50a0e15342a58e4720de0cc47e082b304520c52599c6030a76036435d86630b46124a41ccb2f00ba3c4c0ca819900661b1430188390d761a8c0f086cf0a161bfc87e90ed21ca070459981c490b7138442d4b338d8a180c35d827d0b461434374847510b520e6362853d00da01fc03e8081014641bc41c8330965f017478986030d4a099c7aa8b85169214ec09c81370a1609fc7f583231ce6168c5148a2d165e3984500ca0114c52cbe3fe879b150a2a9644f888121f62242516cd37187a06dc6b24a23954a28e48738a62944317240e347d3939a26fc3e989c693bb005c00981131d5a02144ddc50f0085254633386030bb6282c30d8517869a0fb202ec6030b46017429d80d909261254331846516921422280c2ad05520584079405d8c0601743528b49145214021bfc37f054514060cc805d0d4a180c5a485a303d6160c28080fb021204dc35d86450c7a176c5a382d107aa145c6f78fb7126f28e453f904d14c5145e0f58b47172e0f547898e610ffa2014403879b0f561d9c6f78fb72066277c542851719da2202280c60300ba1a945a481eb0b06099c16c8feb04423e64749819d1e2624dc280863d0c363c6c35d90d7027209fc28582970cda0dfc1d18dbe86ff40d41bf493780ba1a9413382d91fd608847cc8e9305d23c4c73088070ece140431e90a513be0b2c42645018c062d2465242cb85c2288a02ec5a31e26180c315819900ba1b0c5a486a3032a078436782cb04fa0712165c6fd0dd21a8c28682cb0dfe0ed423a89bb1442070449b42cb8dd2143401386fd0a6e156c08a8ef9037e04f45cd8e9b0de2144421383a90156115c0658ea10f2107b603e895081df08940d7405d81de37bc0f689dd0332168c301859b0066443c3ce8a290a02017429e841707aa2e5c1fa8e11010e021421e825306220b2c32386af165e3744336867514592cbe88b8976945b28a467a80fb0f3a34bc1518b2f20c1276e4ed82eb136107b601989dd01de06642d1804d0c060fcc03680a310c63c9c32380430d6e166c6f78dd1145207b44ef49dd81de06642d186030d46160c01987d507aa2e5c65a853d07ca37ac31e8645051e06f46f780cf059627743ce89f91426117c73087fd0f5e43a428d42cb819e28a43ce90e91e260b2c39787fd1cc225dc53f8a39145a08dc5998c9685971ebc1658b1b13990b2e3d7874d05b641241654cb580da02041f647d58b06180c88a8b468547099477f41ed8546441c0f68a9914c6147c5008eea83db0b8433b81ed218d0a8e132866d0cea142c6c582db118207b68558e61193e1ff428f873d12ca2a540e081ec834b1f5415340ef9452180c7898199002a168c2c281a5196a14f41518417069a03ba151c6450d76142c37f40ef8f3a140478982a301dd14064998a0f13f2284c4dc82dd0bd619cc82042a3861a39a4132850b0cda0a8c14b8a6881df2e5c1ea853d1e2633fc07785010dfe36fc697c5010f3a33d480d80fb04ee19b433a85cf22122cbe1708b2e8b9f34646d7831b1ae503be3ce853d19ea03ec089815b01de133c830867505c22cbc55291170b9d2cbe337868f165e1ff42f587af163629ea67fcfb919eb04f413e850b203532d600b8011002a3c4c036807f00fa028c79381af0226329632386b7027a09f42858a68834b180c2d181a50a7a0f9c20b41a58d46005c0cc80110c06168c2c280151e260454036807f00fa0204051886303b606bc08985550bb6282c31e83d5172e0d3435d8139034a140453482770cda19d428090331aaa32d46df82e10cde1a3c59788070a2e17dc3b38a51143632947d341a5972e0f5435185c3034a3c5c33a868719ea277e4ef8f8a99eb33d434689db14c626c40d48a0105d634ba67ad0330ffa200c40288070f361cc43d58767150a145c676893f0d262632676cca522023e9c4a74ca58ac2325c18d8d9f18620eb46d24c979832358c1d68d668a2f1ff43cd8a85100a1eac3d790330aca145c22f8a47089228920d2d03304ee099467681a512ca280c54c8a51135219bc2fb8c96834b32940d285611aea277c6bf41a599ea337467f8cf1015a0692542ca71150a3e4a6bad03d063635d26dfc54f1b7d44be83383f0a25b0b842fb8b6aa2570b7417089b8a25337bc88780cf04fd449e00f803ea24b17dc0f75123815644860a489bca23f0cfc88750c78cde0794855898113a6147c64b50c3a18e430a88ec4e513751e7628f879ca2370ab488cc0c10cd939a63578e690c8d445e55281c113b540d63439034a22b177c0c09112a0c3249c4bb897312ba247c130866f20c1444e2ef861d03b544460678018a21f09a413580189aab44246aa5107924e25944bb893321560b6c28f87e884df09bc883510d852219b2885c4b5095219b2876d0ed21f944264b2854312bd35564b2893f12be253c2248d54a20f09c400c51059cd2010a881c64f08ed3bae5528a3914fe3bac4ed5101889215a2775c5e90ce60b6c2248eeaa1cf17a487350ff85d60b6c81040d18a76373400c80d1091d2d2629b8b48945343f453c8a289b17362c4e94f739fca15542a781631ee536fe6df8a98940328e41aa8a7e93bf278c4f6835513f127764ee89e113ee137c50049dd93ba138c27089dea1fb) (ReplayFast.packedGroup 6 0x6a481e51638a721252654c6730a5e1cda64dcc9b18a5328e00880449943319465081191951326e64d8119194531b663a811718d9337608e8cdca2c309f4199429b8a6615e20d9c1b3035e0a6c0c44e899d12076a8afc43b1e3d45767448e3ea2b7081c75e4cbf829632fa8acd00d07b9455e3958174a2ab007401f498b8cf619e44c5514d801a45328a9c015001a17fc2fe8384859309841645151802a04328a7c00d0219453600a83848fe305243f880e08eaf1d5c37c4d0f8d7e15e246cc09d11b134366868d0ea297061c10f81aca29301fc0204957817a255a8a3c439068e0e928a2c10122870994159803704fd450643888b102d620da89fc21d15c637da55bc3af156d159621b842b0ac9128e2fe84a2a27b02d407a513b844e06ca5b3c54316cd44e62128452a26f036472f513588760fb2420c84509c22102899c6a30bfe2e02328c2650ca144c629c8420a25b37342465129a0ce186c2ec511d8c36176a88bc46d099544561598e5ea20f0b7c39b5101849a43f63628330a08319bc29882e3208129967088a64a1f700ec6524f558c0e3d520e6c1d7039a07aa876c6050c160952873c157093620e2799c4331e654386213849d1e65077e216833b0725063e0ef81db031e1762864c55f029a405a863c0bd20291c2600f8708a15f0cdc1d5908988ea0d72251c5830bb5118e05584630945421e2ea83ee9fff14a47ff506f81fe3ed2835c2610515418604a816f1e9a00fa82dc52f193d413660185a918412e0e5c185aea07b0984175828aa07309b45964b318c022cc227fc53509fd0fae21383ea8f7b147c3de45cd8bce173281ac53920b540ce3638ef892071484481501f8baa40e24eec6a513b9106e13982d48833106c35c8418a037052441c49ad876e26b27a4c3eb0762386c3dc800700023d227d4c02d1cb53e2e33890889e3719c439b4eff849609140444eeb8a461c6271bc0391c6e037275bc02b00893abe3e485989cd308fc6f84e0980720e0a6fac26b04fd1d863b0868e9bcb05ac29585669b5f03248704d6d81da34be2658c118e9613225b5c0ed05592a56137903495172a2c2a18a94961f02840364ac78a422daa4edc6690cb60aaa02ec19900b925164ed8a128fa7006408490c88adf1a1c4a2446f9e4e191a1b5c19d22510176697836b09a21f4c02e860308de36bc3618b490d462c3c2b7446f86d611bc02e8603182243f436190af16921a8c0ce9087008e010c1ef8ac71ada1b4a608c36b08de01743018daf0d8642bc5a486a30012067484390e5008e441402186fb07be2cbc3818ac70b9235b46084daf94520daa14ec29d0cd92cce30e89df0c8d07a60e081e886d7180c59986c308de01746d78e011c120dac835850f1bd536be6d78603166642bc361846f00ba2d24843804310c62b1c0d08dd18da635b41ef4dbf86f610826d7cb330c061a8c5a44d3d8a3e360a599cb331a5f1f4c06c805d028532261b6846709252cce3e9805d0c06168c2858421028609f477e8d3c8aab15547dc8aa582ca0b5a0a0c109019e0502542c5270ad129e610b81de94471aec7d4813e9403021c53c49df842e08742ed4951842e076a49bc02f008d1f4e29b853b145214f449b85370a761474511846f1cc21ff43cd866f126e254429e853b0a3a277c85587d305b6410249bc951126e11bc29b853d0a761adc30187d5166628a429e853b0a3a2a144ef8a011b5d2a1629d85370a7a39843fe879b150a142c55249518a6e14ec02e811512a20674023850b0b4628a4644495782b603ca4a8c6b7126e14dc0f58d2f00ba255c0ce804704fa254409d8b29020e075c6aac0a70111255e23782ba926f14f429b853b0a3a017449b8dbf12ae142c3828d549b7f11bc6c5853b0a7a24dc29b805d04fa04ec0898e370a162a944584d8b81063ada6bac2db124d2b1e4318bb4943b3c9c563493788de14dc29e86b300ba07ac2c18705126e086c129808121ae362c136837f12a244a46ba85370a762874285805d022a0d04644cd81184e364c56c8c8892a309b42c1853d0d6609f414b813b0cda0b444a849378a6e14ec237853d03d6160c11686b3165206f40c0821704a602046c582671fd603ec0848135003209fc15d837f1aea28741ea834d0cda19d449b4daf92ee298c8968a7e926f277c6d787fd0d1a24da6d7c73d0f5e36bc6df82e10bee07a26dfcb1b148d36be58d895c9b1700441f68d758c7e2d1a53cc08104a511be02e86030d8a11bc29b8a7888df017423786c50c0614ec53c4d6d9d3237940f386ce92fb00944be4a7994f21aea237c6c500ba180c23786bb0d8a29e2597c18103c129e609f81431e72407a4abd0ed21fa29e44ab8b2e9acf099c13f4d2f8c06186c8338b4688df0664514846e92af0b74337822d19fe43944ab81c11bb92cbe59789c888df11bc29e805d1a5e142c0ce80471aab168c69ecc891b2636047208403143534be29e851d05662194429884d1182224433d82dd0cde3aba67fce1519eb180c2c1863f0bb533b60ae811288df06642374cb59a7a31140db8d6c88df07ac362805d08de282c5a3861b196a09f431f8332996b1b1409d82d11c9111be28585830d8a11bc13e80cf065e0ccc180830304a237bc1f4808888df14f426682670d6604ec13f810702123ee415980f1098e1a24336834d08dd32961a080189667)) (q (ReplayFast.packedGroup 6 0xeec51a4fcb829a3f2a8fcc6e50efe3dc662d814b18a115262b0814d18be109c1e8854918c92e367b88c69171a317a7b8cc5f18ba314431f8713087608748f28bc3084e477c7f38aad18aa316c0a5820d1ee10a7613880c1053947de9028450a023477c6308cb9084a11427fec095007d328e0a68c50971b16a457f4a21841e2882554caa915ff3a346294aa98b522e34634477b8ef60e4a3f6c74b0022404462b8e8f18a2026c1a38c61067e31746318cb9084a38a46328563076a11443c7877f02922aa46264713a3ee1c4c63187ed18be02141db91f88e27318c8ef87ed18be3ff46298ca3085610a42128c6918ce31840b1816502be0d1c6268c5b189e0a1457f8bc30e26386c3758ba59de226b462e4aff98c6328c2128c610852319c3f68c5f15fe31941e3917495ff3ff46298c63194610a4633816518b6058c626828518a2057c5d287ed18be109463091df0ac62bfc3f8871724061d643158459240b0fdc2664ca398c6477c651520380fa020c18b831b04b6315a900c75908a147fe2598c4ca3bf02746284ca38fda317c8ef8bc307921fb462f808500fa328c1cf51dfa3be3ff48fec1a718a5477e3f68c5f010a477c8fcce8718b9477e63181451ee33b744d64afb8b52314a3f6cffd18a61fb4626816118b608440a28c6318a202740b18c671ee22f0c1d88fcb0c5602140418afa9ee33dc48fe51b187522ad27b8cc630fda31340a28ffd18a6314404e816118b608440b18c67010a020c1d38fcb0c562bee2d491de8fdb318c2138ffd18a60514628809d0fda1284633816502be316c5d282111fad1fb66318c51084e02747a48bc30fda319403e8afa8fdb314424e8c63075e109c7fe8c53028a02742b18f710e2e3bbc3ac876d0e5216a422891af09ce13a446c81750bde14b41718f11040a1fb27b8cffd18a646c47b891f8a3f710cc8fd8c5ea3fb01f40d051fb886e10bc6348c61068e3ca28fcc28518b53dc60a2816102ba05946268ba51ee2319a8fbc1671785152624c8f330a921d443bc51f580822f0a8f9c441074903e60b080f8a3e3109419c83e09cf739ec63148118c5e20428f7c31b0efe1c947bc807b05020a6417b8715189a0af46278eed02de02a48f042a18292052c62682a118b5446605f9118a3db0c5c86b51eb897e319a7e5c4291f9547a62158c62a3cf314c7398c58a3cb029404451e1822a042a8eec14b040e1dfa8ecc20d1e212e8e1a28ba29f47476404e84251f46315c74791dd0f263c440a5814d0292051c62d8c67189a313c05e91e1235e3f8463251e18c5e31a48228b0b1fc93e8e8f08c67160a370c62e80a5013a10947d1804118ca003455b87931e1e077c8708497189a478e0b180f2a3c32c146e1809d084a158422887931e1e077c24c8fa318c9477e3138c68a3bb3c3c0ef849723ba05240a38c4d12ae313a8eece8f084a02743bf878f1c5202742128c65156e46bc6e1862b0c5e0f3c0258c6923b701fc04086269d1f0804101820518aa3a3c62951d98752317401783a7008d475e1918c58a3ab175431451d38532316279ec2171e790d3621d834ca3a30f0c02551cf884e318a8e6c09f18c5431e1e180449f2f05240a38c4d189e3e5c86351cb96064726627814718a13bc61e08f289b6f18147784c3da39230f41d88db6a3930ea41d68c46a38f139444a51c59cbe470e01b80dca383211c2fb8888993b17d42f9883e98db31b464e51bf9356282417589d4a37b12c4253866c9603214c58088708d231a444d551bb8afa16ba0b7c09502dd2106420884aa373130c33651b784de2d7a8dac687099146ce29e8416997346cc65c83fd18c546ce20183f918c146c60a4849d01cd46be2138563075e115a8d6c0ab1dd946ae1fc91390b921e440be83e0a2730fe489c4eb3829e386c3958eb2a35302641dd84571f7e00fa7cdcf9b08a52ebe1078baea34f26f43bd91a5800e0e4a8d1c2d902ba0b528d0c15f021d467e33485d31f794676061810aa33706bc1585199933e273417589f89c9727444d282eb13f9231e17082e3118d3726226856888f3117426b847899431a447258dc896fb1b0c5be4c7198e232825abc4f916ad324e27c8fe298e717c46494c0f80a2102a08ec11d18e5300660085c9181d465e08c8170a32b12241c34b7789fa2dda8c9cb9708394646303838aa31f17a429887369ff73fec0ff518d887a0fb2486c51f0a4a24323f6c66f0fd9462e6b3803722f14626172852b0e6d461e0748332901b10f44064ddf9bbe165a8c2c3e50bb1460e055815701c546062f68dfc9e6b3cd40ef517f9e5a3dda3b5cecb0ed53d1e04981df07f63d1a8bec099135945ee33d8760a15f009c8574ec19d8222c28bcc1d503b2067a8bbc5392265393633f8e4c943f0b4c8058a1e9af335e486c517589561c1a1a6c34d07e907a616e81e89a8b35146db4b6596ca32ca40cc00f103135961db8d64a2e714e41bd848c952b2a5400c4aa582be2a92835c1a920d533160a7814702a633125fec0970136027c5fe4be3829e051c5f151718ac205ca67dc099012a33ea8b7c09704060c3a858c0ab029242c28b6c53b22591e0e19c83e10f060d7a587c029161d459e01c848c99bb19ec3474c6da2ce3374636516b8c7e3f9a8b4c53b09253fd62328ff4a2cf04846364c6b8242045c635516582960274814503d8cfe) (q (ReplayFast.packedGroup 6 0x18645d782bd0b8629e462a407b9d1a314c14c8bc300f62b1412b8c69010e080410d82170b52315462f8e8718ba008417d85bb073e2e5c505833518c2318c21882991786477c1db8fdd23550bee14c8bc3074e318c8ef842b048b47e47fe8c5080f73a346298713048a318c03d82fb18be07c462a820b0a9310dc633843f011110de1e08c5d078a31941d382991786328c80842fb9d1a314c63181e50b52109c5548c6905f607c462a42fb98ce477c105817923ae316c0ac861f1ef2170c3f1407b9d1a314c12285bb00f6317c2d48c6903e237dc30f843d141501ee7468c5318c61c4c5cb8089087e01ec2208c6880f7319c630842523be0c5c10991d718b605647bc807b03520bea0c4c189035d0a861048f1085330a6463482a118be0f247948011008d0a8662882a1189a318c8ef843718ae3a3c38a842702920ebc24e91a6853310dc62b8e8f18c6477c62882a1189a0524215862f0a92317c14c8c650db646ba14ccc5f05322bea2a4c3c90a921fb463347159c5231922a4cc6323be10ac1508c4d086e315c7478c5102920f2431785611ed60fdc2a484cd18c1152663189371b8510de3828b0518ba318c62883c918be15247d18c67171a3182150cc630ea23144024871315a60a840a6814b028e319c62d8c4f097e130462f8fa318c210ec7cb83ed02260b3c78b42a18ea20a8462b8b050e2a10dc63384bf17191c566288c611f461c5462f44378542315c21b82a118ae2c1462e80a518a215240d047518092480a38ac2a118ae10de05287d685430a8462f83c90342011c0408011073d0a861508c5d05ef00bc4bd42a1866e0ea42138e8f23be012438980f3092e1dea14cc3d10342011c03f8ff883970f145cd416f82de3a3462b416f841a0a8404a828100921c4c62c91ef02fe108c0b782f7007e072c62e803b05310bde21180490036008462e8299994a3a1c630842d18bd05be18d86e502de1d4c15e82f683970e9c1d683b923f6317c6328b9b18cd05be02487130dca1bac3a9872b0e2a05bc8f08c4e83872b3c63341b181e603c425484b5221906b619f8ef080eb053474240498396317c8e78c510ea206b40248c4d00ea02a489041ad8ea2012462681b1035a314c0e58c5f0532316c0e182291c59070e0248c4d035a314c0e18c5905020a6462d81cb18be12746328713086e06dc3f84299809231340d68c5300ea02a47eb41c38092070c62641ad8532319c80780750432315c8e68049189a089462d8155010e02a40098713176e06b214cc751009231340ab81cb18be128414c49b78baa40da3f8ce29178510de7c68c56849706dc5e141cb98c6012462681b1002a072c1d2804904962f0c8ef8497189a02a407184371c3610ac3758ba518d1092e00a81cb049510de00a81cb074a125c0248c4d053301d405489bc8397012462680750152108c21f8c6718c6055c8ef89bd18c6477c0248c4d084610fc633815700ea1dfc3728015092e126c1d08c65077e0f1c62e89ad1785070e05480751dd906c60a48c50835b3d0414081b0809301240d68c69044e314c006807f043a315c0db91f4835b06b403a81c3086e1d447e641c3817a313c02481c318ae086c62d821718aa0b0c10c8c5302f2021c03a80151e46072c2e185c907ea31820e1c1c318a6316400982990361070e024807f001a06dc2d48bc30386317a125c3c9073d06b605e91c880931c4c12580890092316c0d68c53002a1fc462f839f07922f0c0db89b68fe306b462987f11c5b16a463449b798ae316414a832321ad1fc60d68c5304961fc462a86270c5218fc2ea8c5718c631840db8bc31f4631423f8c0bd017e012462d81bd0e263ef414a8c588c4b0a548e5424b835a314c05e8c4f049631a43128439136d189605e8c4f035a314c1258c6918c2144c633843f136d012605e8c4f0c4a0124125c443087a092c6334049802a18947168751017a313c0d68c53017e03043f886290e262b4c2e18e7b0cda174c0244e7b89821562716c6250ea202f462781ad18a6005405f80c10fe2319c1258c4f07ea170c2ea8049809231523f8cad30fe2319c219842f18be31848f9920723711fc63f891cf18bd1fc625f91f28c4b18943a8d1df18c5189663480bd189e05440d68c5300ea10dc18787510c4a1fc44dbc5a918bd1fc624b80bd189e054425f84b318ce39ec6324625817a313c0d68c530c4a319c2d48c5f228e092a312c01515ca317c0d68afa886f02fc05e8437086a10c46338c5f18c238b48a341ada3a606b203ac0750402403a0d6c0130359092e2898c6080eb0804009871318a6084c102820b18d2315c62a80750496077408186248497314c1058c550422316c12582d1002a003485f8075042631a40098ad30ba61fc463389b708da40ec26080c68fe3314c1058c55042631a42ea8c610422316c904824b98a6081462b8713040201d41088c5b0112082c62a80131c7e092c59b407598a6318c1058c55040a315c1088c5b042631a403a82010152004c3898ad30886319c90583150622078c140827118a20c5c19185d30ac2446c15287f11899482e1098c69087a31842218c67041631541088c5b24130b442898c4ea40f10f42e883f4a3ef1d648fb5205972e2f0c2ae842923be0f0462e89ad0dde1d6490287cca4071c4c07950118aba10a48ef877f0f1e1f349029010946b) (ReplayFast.packedGroup 6 0x1b6e36d8c3707720ed461f4c379b660eec61b46db8db636d2651cf511b0d32463048371082d31a6361907a90df37e44374b658a520d6c2708b6498cf40bc7304c658a523722631c60715e9318662f81ea8b5f1a041c8857d035216ba62fc60b2105317633f906a8f7f1efc7b24c5b8a763fd2187cfb502362d9a141c283061d316680584ca8c6717bc3194b3d8ce62cf262bc6c70ae53156648868e98a714b48404c5189c6437a627c57d1c99313617285f10e3131061718e688db71b6c6dd49f18be227c261cc0ff12312f0e2f385f5125d2ede17280510a62376c0f74bb18b6601723d9c5df0bb2088c31346d78f661b5c44a4baf807246525d2c4cb016a4362112c2ab055a08940c44b9b8436095c03e8b8e971b08940da4b71a2962ca416c822502ba0c4a2cfc59f0b752d8632f86a096bf03fc164437f84ca0dfa58fc5ff210518561308614960b1b0415c84f68eaf00941ae875700a92bfe51c8a2f09b628aa57dc53b02852ba672390fc950f1b144bf49e384fa0ab2470c4271e9119060a481708c77190431d86ba918b1b0484f48c391c2231416d88c291c30b8416e88e08eb710ec3ad47c1995e2f7c0db8cac8f7730ec1fd8c388f5b003c00980dc8f1b100c1fe8da68f131b1c782407789ce1e943d38ecb0e520e4c03c807702e11e1626683d28f030bac4f14723877243247a68ffc8e372364752880e8b9702ec8234461967e0afc16a412b85be1c8c0954409816e0432202c03100d5047e08f88c1080a13c445344058a72224408f8405118213f4440440795e60e82202c8bd0a66147426888b1089242da08fc8bd023e14e41ed8890823f14cc29c8837023e22442f4851d09a2101451784ef150e19e464f853305ca25940cc8ee51521101641b811f110220dc2998539112219bc243851d0d6e1ae426884ef0a9e3b0445384610f7a360c6f48123228211341728cbb117e2134126912e823f14e408f84050bce42ac0cc8a58880b14cc29c8a51090e1474268840514b215fc84884d10cf6266c3f482e3222a27b2202c51d0fd214e41728199129d047e24384d1023e17a4299851d0d6e1ae4202844b152e101c548857f06ae3bcc3e387cf0ee61e342e584090c1e01443238965049a410450144078a6617a43c086770a3a0b9464f44058bd214cc28e871b080a101c1ab805115221e060cc89648e3719bc3c487810ffe1c6c1718a03222a2c7a08fc51d09a211242f4866f0f0a101c08f864f0d1a327c40281272085047e2f4811f17620464836411f824e047c2b487bb1ba91e162f4866f0f121e143c087ff0f5a1f0438d868d0ad2046c3278dd495bb2acc4854ad38d8625fa0f0c01703b607841118fb69567136c33c9058955330546a883b71a952a363038db694f300b40234633889a18ca51ac5391d6926b630286c31bad25fe3518b7092f7187455947f186fa3e523f6c6b708411f8e1328b5f032e03b400c477b85660cba3adc34107e91d4e2a18a8c8ea31c54457889d09a6229239dc15f1b951c5638a8ff711291c5627090188e2703942ed46db987a0edc620462588ca45ca30cc36f22c50bee08482fa8a93183c25145158e160332218c4d7086111de29d90d4886f1424247443188ba0d6c296847685f7033c09e42f98c0207542ef42a1803237341b49168853317fc30581ea84971adc35a8416843f182c5b04159885205643bf41c3814600cc0368f250a7a3e6459a82568363026c15041a780562ba20b7c15d027501ee04e8adc8093187c313843d0bbd006e00d816f23f9006e14c821f003601ec04091e918d218fc6fb401b834e479c00d8c4d00f6022c6318c5102921dfc3728049000206a4776404980f6022c040829900922f0a0d3c01b189a01ec045808105322f0c62d815518c606c46298285034d06c60e181b0848b05fc5d141c38502006c6268c5b02aa01ec045808105322f0c63181a78efe3bb43728001009326b401f8c5d07623a1c62f401b834e314c02481c3003601ec628808b18b20a5462d814b04221dfa0e1cc630ea2109c21491eb18bd069e8e98049809206c4629404980f6314463187510092317c2598c65097e319c00d808b0532481463081a700e9012600d8ecb00f609146288c630ea2125c0458299178601241d884270b52077c6348c6122d631541058515029a070a0d8cf850489006e1228aff0f4a1e3c372807b048a31446318751092e022c14c8bc318b206c463283bb0ac63ff44d684e7003631742388fd10b4631543fb820b18be109c28a86251ee106c66288c630ea20a645e180490e262b4c25984af0d3e06c462f8c670b360ec43e5862b0b71091614c821f814e01ee03d816f18a60a64125416f85322f0c73b821f18aa089462d8ff102de314210bc277174501ee62b8c6300f63cf48ef807b00e631a47468c530b52317c10b8b9718c210c41098299178631540bc85c9048a317419f8e8707421d2c0438a0118ce3ec40f285dd144228d439d8c651e3247fa122c5c9086200841db8cb906721e0c8d5858f12fd085e1d38e8d18a601ec0398c6904260f046318c5d05f21c4c14c8bc30042318c8ef842b0112086c122407b9d1a314c389807b0c5618fc124824d18d2318c10985a918be152410b42f9887e10dc6334217a3be1c4c8f4831701122e5c21f8c6118ce475c62d8159061e40a4802875b05f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44ae81b910f04fd35d68958d75126541fe0b28161098d2ba603f807d01020c545744bc385c60b844694a05978641fc50251b984fe3a5c8e151b786062ca28d8c01100d1432e4f4853111d924ee29d80d91912432c2474935a36224d42f4893aa36317ac2fb8a16a35f07b42ba4c39987227628cecdb50661465e172892ca0471394811519585760daa668c083060633428b5c2db05c2248a6bbc30d237e35da0e0c1c11941459e05a91e2a2ab124477285330a11452605c80dca25f00cc01b81429adb11b46b648b9917217ac424479f810601f412b42fd8cb60ac20f4c1e905fa1e7a68cd09f092533be27084d71491326664c8cef02323462389ce930e2544a67608d969adb1a1c6b647f982ba1fe2834d06903fd44860698dee9ccb37bc2c2837e8433161473241b3843206ca88dc2e105c6233286fc6a51359248649682dd1369225e45484e1112d03461b280d09187230c86f82df05ca248288cc0170022067a0c7c18f0bb93e761328f9ca22745147f4cfe90559430603e90c0a22319b4359848ea21b124487ec11f09250c2e7ae8db486130c241858088a1d70aa4156830915b53fa613282951fd203ca84fc0db213d429e19f90a6a1bf0b8c46150d5a2ce123a85bc8a709b622c284ac2a9212a0ab23b9c51f0ee53a3e3518e8e976f17dc5db509f81a6006284ac30701e5424605a82aca10f05ac3b9508585c632a2841c0b701b9092e1f3824aa103099c0cb8b4b021224a272bc4ed1cad3f8e2c88614937f03646598fe2936714843e849838d9237aa3c0c9bf130626fc3c089b2937f26fc175898c9fef2bcc1cf498983522622631c2510c8d1efe63187be9d3f14ac75547bf8a763fda3b9c4db0f7d17363e387730b99363e2498d7d88d2119c643c197190b064400c4bcf990e2f3c1fd83f919012f3e6be840319091eee3dd8e9f07f2100c5e74c87990e363c1fe8d7ea0f703646b3506d84ee3d22659c0d919653b160ae813c996719ac5b64b679d2e04325b2c0a300dd1cce7f982370e652cc60b58b6692530c6459848eb8576359a3dfc5430f7d231e46388eb05ca24a2327c42908a1164e296835b16ca19343278ec50b25314e6298cb28e831d047ad47d18cf63aaa3a0c7410fa104be028812ea0d719dc755505d83aa425417c5059863219b2823c16b10f115260de8548a08717ec32350418c0a380281fc3690e9140ee168810e8987130c1d247f589421fd281bc0d5222140be05a80f2a053446407947bb8f762f2a80cc3ad1a6907ee0fd8142a0230cdc1ae500f8a66141a59ec45d1679401630482eca0073abc3fe4ff98d8a3b0a614cbf7185215846124ff792fe07aa7ebc60516693ed636383329a2f0eb468b4fb18d6e191a7d2c42707253e8e036813a9f33180435d4f978cee17943088c5496cb17cc5b24f8d829a05c2764c0d91d9245a27bcc6c30c8d3dd67ba8d149ee714948834b578a662d5a7b8c1d905b13d462958c9e9e9b168c2e04f4980762bf27a0c5d90bbe088c74447e7810e0c5231ace510fce18d2799c53b09291b8e175906b0dc641d278cc5c91a9d1d063a081e880eb158403a4f17846e2842779c1ed0ae13bc63358a9499bf05fc66f4a758ce219cc53a4eed81fa10626fbc6791bed3b966e68492952b15bc54a4d69893a126c6b4474386361d0a6dcc427085610946dc4cdf805a337a768c4430ab1382e215862f08ad337e8a481ae99872d2c7ed44f58d7e13d265fc5830f65120e2418e0a97df0be421e8b3097c7373c3364be197c62fbc0a48be0997b18042c581d30bb505460a8814f0292055466f4151997a051c0a88cc2997b32fc65e41c983aa0722586c43d210d1fd66e18b0d00ad01d6212809d00ea1fd2767c15d059e4672716ce2d11d13ad62a18a2a9ccb39947034a45948a14bc29688fe902310ac4084ea5861a42fc5b94ae7810601f40b08ae71b1533b6676813a9cdf359c72f830c94af080c788450f82be10ec73780150a1d107620e8fa5082d25ae7528a570bee25aa752c5f50be625323aec43d1e3d1d1e175875d20790b26164874720793a4627886249d1f09bc00c858b1e011b8621287828a4f1b8429343118622086c82e4e859212138c47b4e7b8bde17b452c4e6981da031a732c74b1eb1396e1378e5a8fef00ec2d187f69c5b38b44794e5b8d0e3b448db4e5788ca2dea724c52b220d0b2617582c89c5b0bac46f48ab911217b4446420d8422083468d486f90de22aa07cc0bf01f137e62fd91f30bb137de33d89a4958314e45604d3d889a34f261fc147187d37a62f890ea98a717cc6294c61963e318208fc53b023d1c8e01087229bb705240734dd7813a46ba293c527210907a62f581e89bab19dc8dd4dd18bf644a259cc6091671372e27c8e64825b14ac0964dc987f247c26e1c427236136ee0fa8e569b6f14e481f4db59d9e37425bbc53916ed33ee04b8cfa9b6702348aa4da789323cca5aec4ef16b913fe35f84fe9b07056c7484cd38d8a39222aac43b0aa932ee2fd91129973110c7b947a98bee1ea22d5c6790b552d0e2f98b42966717ec59948939126334a379c5350de51ed62f387b4995f17642ef8441200532b601b8e5a987f023c8cb4aaf829e2aba0e1c1f7038530f601a8341081a0e1261dc15f016e04d40864327864e1aea61bc2230baa2c9a36dc6db187a0ecc1d783ab1875) (ReplayFast.packedGroup 6 0x451c1e947f184e607443e8c2d92346102234ac7f104fd04be45e8853025e2184438889f109a0b842f589b28c8b0e5c1e9462583d62722097c8610cf604bc268866f105621ac4908bc30d1e1ffc3228625215a21a43e846458cf61a3c3fe8bc309a219bc45c8645231e1a54491d17306f645ac8b148b9978613447388375117217ac3e8851d091a45ac5ac48b98cf61a3c3fe8bc30cde2074421918f09b6149441f88450fa226b42f288b8924321ac430867b1076208c49785eb23c121ae415812f09a224ea434c5251dd6209a430c1991057412c45b4695910a1374439464590561374412412f825e22f218ec31d1e9104be429867b0d1a200c3c58e51025e22fa2b4c65f0a1635e218ecec906da0daa097c67b0d1a201c3b3868b057604bc34a8199063a15a432282e310c2213411b91e690c3180c3528b7d10bd191633d868d0ffa1d34361886105c217ac7b487d10a3a191447448618332234a322c6a51d8515a618e86450d160aec09781990cf61a343fe88610ad2142c4358d088ad319ec34687fd0cde0b8c8c788050f561a2c15d85690bd646244584569908a20fc41e816b1bca14ac1bd85410ad229e468083b71851218634a831d025e066433d868d100e1d9c40e91411f4d0c7634582bb025e1a540cc867b11e60c74490883b10d217ac82d431d8d160aec097869503322184301831c9243230c42fc19504ce359c42f8e2e90c319ec43088f290d705ac42288950bd64212430c92f107617ac435485f833a420a34ac12f0d160174322c5b3025d07060848ec51d4904be33d868b057642e434687fd0e9a07043228695025e217c504412f8cf61a3440387670ffa1c841338d6721be1f0c01b80c901f63f0c59482e9025e0b2e1658846825f446c476892d219604bc4f44695a1720704322911b0cf61a3440387670ffa19bc492869510c243fc1908237124521864768a0513fe39244da4695924a446c34582bb1ace21b401b90211f861a52322c1c10cf61a2c85c868d0ffa1e6c15d86070c8a1b0c18e886123be248428e85350fa217a444449218c0e1aec18691bf16fd21866b380c910c1191685c81c110da19ec345868d100e1d9c15d89251a1219148ef91bf063d191630382671ace065c7148bf7124233c432280dd016e3f6c4aa46459676121c35d864512ab06dc67b49219cfa452c594431d8a662df48d591f5170d070633d868b21721a343fe874d057647e418e8f49139625540e091fb170d07064908b49135a178c3e889c503822674296894692ab3d2433d868d0ffa1e6c6b390b521be03242f191cb19aa34544aa49cb8cf61a343fe874d03d6217a18ec68b05760c748ee91fb0c410c7685c91f9063a32cc34589cb0a7a35da4e5d0b90d1647e418e8cb32176065c0c882bb139609fc335865f04d6426c334866b0d1644ac51f919f0b7928fe345850b072e0f2c1a849cb8cf61a2c3468cb30ffa1e6c0648d770a3a345451f89cb05b61f426bbc607057635dc18691bf0a162dfc1e886bb1fe230743228d1f23fb06dc6a450bb8d160aec2828d769cdf2f4c652821e99671a2c15d8d67019219ec34687fd0f36218668a8a76863b19ec345868d100e1d9c3fd87450ffa1f2415d853b01b242ec7648cb31ace123c737825f06a63a548df8861183a0a2c0db831c9e9303647a48ec8a3f738a40e251f9a17228228face95038947765c38620a3572df433181c509263aec77e4f518a4a148c480486b9ea221aa8cfc65f1af20e5c887485f908e3da442f503b813a42c27d1c0f7173a44f403e8fa291ab0b8c16d88d492f317ac8c4413192f204c23f8c66b0fe1318e3028c628f7f1a943df42c985b60b222c9c4e10b25382e04f8e0a8dc719dc3714ab7813a2ada6fac09d1be9238604a88e09db31a8c76c448382ba40ea1a1c343090529d63378a7481f30a7c07c4db788ce36da50fc2d1143d45c621291aaa2bb08a48cf4eb381663aca408c2091021404e04d91dc80f7053403d4e999d32457255bc427156d37d60a6917092f321bc2f38925905e415443648e7a27a37d407a48cf919e0b9416e88e6919f249416f88ce90c30b6c430901310bd218616d886090ab215417182db1041235e4bc82df11ad215641182df10a947c65e1892f91e60b9449948efa3e224bc17288eea3e30b8417188cea3df244c1718a0892df25bc75d51eb86b2263a8f4c35906ae27028f3cb010639424e13e90930b31478e6e78b728a3f147c292890ea3c3149475547f184d2427c3f8910e992713442bc875091fb149429188fc92df0ddc1b2909f1b9a324a48ac537161602dc09f48e5922a0b944b748cd919a23941728922919b0b7416f88cca3bf477c47282e31369477e16d82df11d91c7e38f88a8a32f14ec8cb51d7915214ac417516b81a6119c6f749bf89f2315c4df4cdb82ca2e3a660d12f04bb07dc12e49059982241429688fc998314bc2988a4098eb13bc5ad47f5a282342c6838c751a02340c3fa8cc08fbb05743ee4c9b86ee00dc24a4c6b9652468c18941cd9fd62ca408381cd011127ce3039068823b326c635811d19b527164e5852d138924868b58920933b267453989551ed227ca8cbc0d916a1446e88d919711d9249e1728926a3a7036476491cf84fe47361bb8365221d472e52c852d14ed4726573832f02ca133a6bcc66b1af146ee4d484e1133d)) (q (ReplayFast.packedGroup 6 0x446451a827f0742036c1c280711f86383c1f986db10b2285a57ec59f136a16c488c83a10b3e26d42d880b913921a5c57f854f10b21c0457e85b122321c0451a83f3033e036c0198d67165e285e50b863f1131285e7c18c8b142d2bf60078e1708fa2bf257fc5b1139222922cfc59f0b7d136626c8afe964306541b688b8939300ec2448afc8b3f167c05c49b58332262e5ed85ba9173443c4da488d8892113c44644d9a1861362445cd7b139107a60f48c0b077234d20f4c3bb076a301205cca79111607a405c82b90a0e22e430d83a30b7a168c5e648b983d2222c45c85fb1f8122e60f4888b01720ae4449850705661b144bf851d0c7e0c8c45c8e151fa23fac07d85bd168e0f5438386db10fe21d422f851b13162c8245cc4a30b7902e636285fb17b60ccc31f80b91ace09fc70a86690bb502e612886a30f5a00dc0cf80dd0b62166c45c80b701723854838868897c73f0c4734be1914a2f7e5e78a1a9793348c1d88d26809301242ed488b91162d6615c85be958b2f845f68bdf18362ffc5f980ab004e026c08b8ea6911716fc4458d670b7616842cd85a3033a06640f486a31702147456281bd01ba452400a869707421b6c43e883d104a21d42f882e51daa27c2562cb2909460c040244995a3d626524cec8591b2d239e18c85da9173066456284a29117222c2df889985721b04199488b83d2385444585070b82168c50587071799222e15c86c111160adc5ac488b8572239c360869715f222644d9483f8352047241ace41110111e601c838683d329e40f4425f8b461b6a0f4c25f04ee07a415c85071126208423c87c319a21bfc88a85bd0d12166c5f148279aca35ba23cc99d0d8a11e419881e904be0ae428388931ce620d40068011007600cc44086db0e0e0e7420c80850216209a41ac99d04be0ae4283889308f21b144108c070dfe16f43018ec31f82147471986db058d20c60558ea6904306642de447984be0ae428388930dfe09dc0f49115133a09343218b350a3a11e40ce85bc88f3301c28388930dfe0b1c36d83a10d122bca163c87b104a20f443f82e51171097e0f4827f0cbe097c3329115133a359c362832f1d9e0ba41998f2511ce2f6c3218b350a3a0b1c23c8cdb0ae111e613f86650d8a0ccc3218b35135a156c31f832f045a44546b38bdb0c560c5c26885070ad616c42e48afd20da222c51d8011107e0fd43dd88a508f10b1e28186d70d4231c441a883110420b1c40e41e9933a1b14064827d006e09ec8b08bdb01ba46e400a885f03d1215e64c882483d308b460385b10a0e224c1d086ff0db63b0c43d887710ea20f443f88570a3a07a25bfcb7f18192b8601b8e170cda32b42c2819e88f32b846838d050132109423c4ae1812a2b8403c8cc519d611e622b87931e9636cc8be8c8083d307a423c4ae1812a2a9c394872d1e961d646d9803f15c2008422b8d7e96ff34dc1db8d3e850f10646048b7f17ea2f245f887bb050d302669083b71a4d301e2d18a9c9803023c75e45c994760e8a108c211036e1722108cd431e32355a105c20b042608446a34bc39786301a467c2e5122d22ce46787e891330ae488a8265055a0aac3d680ee911722644598b4311152a7654e838697ab3e1473e832c97a3005400880dc979b1b6c440482798e228b4412882906aa209a4cec99d145f1a2c2df48e791ce0994502488983e242ca42cceb5145d20fe42c88890e8220fa518ca2514622d0c50d4bcb8d8227fc4d94bc397860edc1d88d309787406469c401b803e007400d4b9b97962f441d48bcc970f0e8c36d4b7f98023022553c09502e928fe1db83ad19ad27a66da832c915f1bf437483a90de122966518a3f17aa309234ac48906d21a5226cc8af09b222922cfc2b90d82167c26886a10cbe220413f8efd0b7606642d186db0746272e0438aa68b3f0ae44f4859f0c3e36643f3cfdd146d167e2cf861f146e3f7451588c505722e2c36089ff11ce1f9c6668d6706060c042438b8116fe272c5534b7f8aae2dfa3f3c2b911ce333446287e714762dfe6cd83a309423632553c0811d99167e15c84fb170e167a4f4c2b9154e27a42dd4aa7918a0ae455382b913fe1b045accaf913651d4e3a98a9696770994183911295f306642dd4aa78d4a359c2438b810b4216ea4ffc2b904ca1a1418283071cee3fa24dad09f04fd26764da899d118127264ff8d80933b1b1c15c899d139216ea4dac9b5057223024dacaa7136a28e455389b50a061b5c6c9844f153126d636b85030d821a8432f827f0c3e26d47ee8d98954f2a9c36b85030d821a8432f827f136a28da51fcf4f0752307a51dc0871e6d1f9e0b287e715f1281613f80371c0527fe61383ad1b1127a62d18a791c81272e0fc83328e5f1cbc0dd49c98332217c4d949c584ce26ca2cfc2b90d821a8432e853316f6167c35d49b5806e037400a83a11b123bf42dd8c270b463d9a4d9c33317360cba4cec2b9222a099434291c50f5a02d47ce895581de0ab247cc37b0a721824644842100663b940c9806901020fd471c45e98d5617a429288f89197232c298894091af0f8c63448d591aa235a497c4e11509159622685ef0c6631947ff86370aca08240a68ebe92433c4c60148b98bd61fa22f4c5e91dd521ae0fa841883831f4c0e0801890d328f426d8a3a8b93308c61585c9182521868d884189057) (q (ReplayFast.packedGroup 6 0x401420c850b172e2f32142c071057202e413b887d0b36168c0cc82b31f0a0c8c116838709a246f4885828511ee1604730887e8b031ff4401873d0e6206e42c089890b3f0b9402891248b0306a448e428597860514142859e870f01c415c80b90b7e0e1c2b883ad8a9a152c723438784fa02e443e85a316b601c42d0853f15d90b1e2b0890e83f736a41db8da080e30acc43e819d033201c43578331070e3a04034407190fa01c415c80b9033a16fc3628ec305663fc413e8b63200a28a42d18bfb0b3616840cc858f062e0cc47e082291fca07ec163806908322e5c8338adb098d0b1e7f283f7014e3c9c20785c3145a0b1c01083ad0dc232d21d6cd3f036e35ba163cc1b181a31146258bff188e081403a41fb8db62dfc7948b970882005415f8e9d159a120c5168ac5036e209a0aec5830bfa32ba0a2c145110e0eb41db8da4828b367c61683b11b3901c605c827710fa06740cc8071056607ec36383311cfa09f475882b90b4616842df81451c623f043078229057e02142208fbd01f6057449a887b10ea21cc1ed85810f2d05761a68bc2828b16fc2d1859b1cfa1b1c18b8dd1014e2ccc55d808915b61f540a2815d172e0b1a25acb5b08ca43f21c3c6af233907ee15c887d03f6142c51486ff0b7e1b1429f8ec2869b06a442941fb90fa06742d1819503f609f405c8ee5023e2d6a0fdc1fb0d460ae42de85fd0b7e14fc59a42e7972e3ca45a341fb8d4602e4232827710fa160c3368199033a01c42fe819505663fc413e82b90b7e168c3628dd116b646f425a81fb0faa0fb400a81110b7e1b1418b83311c7e176c30e8315028a0b1e440859f17860b9c5cd8bf9058e023c5e2802310610b9e0db8c97076e0ec46af42c797b22f720fdc5bf0d8a0cc418083031aa902e653c80b9070e0b9c15c81fb0a7a1a542818fb5168a0b1c88a8d671fde04f2163c0b905ce0ae41c386c103f61a542818b45058e0d340cc90a517950d3605c82c7070e0b9c0fd82b90d2a140c5a28fb504360d340fb90d0869b02e41c382e703f61b0415c86950a06035429e9133168a09ec067813f1e7237642ba869715622b841a684188d2b1a5476441fb81720b9c15c81fb107a3ed429b8cc1161520f605c80d505ce07ec15c8b451f6a086c29b86c1058e097409f815d144607e443b41fb81720b9c1c385030a761b0415c80d904fe199435d8ec9007607ec44c438781720b9c15c86c10d42315c32f827f01b21b5c7079128865b33645de8bec85cf16fc163c2c7065a20f42d882c701720cb441e82b9007622342818381070e3ed45a282e7002e0d047ae89ff1719223644682b901b21a5413f8ca70cca464241ec0b90a0e142406c8b0b00ba00d441e80d90a7604f43628ac1172227740cf483d81b214ec09e805d229a329c3108ead22010cb616380b9107a0cb2446c53b0a7a0e0241ec6c505721a842d886590cbe0b9c13f80d907010cb616386c501720cb402e883d01b222b4247483d911a02e2196c2c7017214ec29e805d07010b1e19686c5058e02e441e82b91d92140c7da8b4513fe40b40b28eb90c861aea41ec0b90b9301742de432d8d8a0b1c4bf80b9107a3b2462b86d70dfe1aec7b0864303d60cb45e688931cba1722449c83d058e02e4764888d98ae1b5c37f8ff90b7920f636282c712fe02e415982b904fa017479988930dfe1aec7b086432232315c0f588810db60e7451d8330858f02e429d85370a060b1c05c88358b620172163c87d017214ec29b86d7106902e616382b9017209f441e888c915b198c233803b15820e1241ec1950b46067441e488d858e21f615c85bc889b21f4439844d10f10a161428852910f30bc1d48c3090ef46bc12b483d9b9a4552163ca79058d0a9e83882ff12ae0a9a242c88d115a112c44342c7858e02e443b86c512fe20f401d848b090a09fc32f910f0d420db42de483d90ee02e4163883d0d4617ec5be850909b216f44ce8afd8e0e38cc5a3483d81720b1c35188770d8a2b042fd8b7d0b622f6c88c83a115fa1a8436d8a1710792bf62fd86a3158225fc34b847b090e359c13f866916663d04744911d07d921de43b89cb8b4616ea43bc8770b7d235e8a5913b094521de57c80b9058e1a8c36091770b7617f48398b810a66272c43b86a1170e20f67078859107a21cc83e882490ef0b1c05c8af90b76160c0ca819d1172433436086a30bfa2e0429989cb07460d441ea917709a2229443e887310f234f443b477b9792300a163c9b515fa02e416385330d8e1dec14d8489139209fc3328ec28ef70b1c05c853321de2bf416389b501721dec44086c709f6285c29988d7065a36d451fcec30b79167e5f38a3f0b3d235e3638bd50a66235c88c8ec30dd21bf402983a90da9235e82083f30d8e2f547ae864316f91dee57e80b9058e1b1c4da9115142e1dec24488d70b46329a46bc60511ad1dee05c911501a6099457e82c70a661b1c3bd8ec30cb22bfc84a477b858e26d436380b916422dec32e8b3b0ef52c8605c82c709f616f257ec0b915fa00ec59085ba95fb02e41638afd16f6197436386a10a66198c7af8b1c95ff39e4746832c95fb02e416384fb0b7d285e79283328b3f2fac5f442c7942e142426c86ff15fa168c2cf86c51d8626d428e8e41058d26762a786db13392bf62de8a178b3e1b144da80b915fa1a842d886590cbe) (ReplayFast.packedGroup 6 0x1c40fccfb521ee07e47da82c7168a086c62b8257014640cc5858915094a12b413d8ae082df086403880b902de199413f80d904d20a1c2d8819904d50a1e038898b017208640b7866500e209fc06c82690cb21a94331826b223202e444c84ed118909ae038816f0d5e1a944d942698a160ca20b7c071136a05ba128c191032e44aa0b7c21902de20d40b7821900e20dac2c280b91be60944133866d0d0616fa128c0710b7e1b04199821902de16fc3608f8900e20dac008801504a2097429f425182de16fc10c807106d602e46f986830b0a092613d866c82df05bc03882690d8a0cca0b7c26922320864038816f04fe40dc0c284b501aa2a7405c86c5110209247518a291c8109268de88a482df09a474b8071043209ec88c910f006605bc04280f10d8a02e4133906d0cd6092432f8e890cd212d47c2822d0c7e190c6f585db0b022c8c268850b17be22941c6825104d60a1c52c84491a890a1e1ef8ee3069909ae5e0826b0b321f3c3be87a1077a11247c98a4684d70a6c222425197820a1c31282510c9105be3628e4702de0cba134c4b5043201c405c826904fe03540cf8a9d030a17043608ea309a246f445289b318c228c2134c26b04ce09ec134819f006615a2312c62512a61d0453645698432170429fcced118912d610c80711e9111161ab835912810f7e5e78994869b29cc1aa8a52853747a41ab83590e822902143c419179e2932128c35706b228f210cc07101720864763829b04a201c414383df0171094603880b904323b1c128829b83322f6c2e0425180e20a1c32c86a30cc6086436380b9142e094471389e9065e472475c428784321b1c0388333050e0864363807101720a6c3438265140a3a34156428784321b1c038833304321b1c222853f033a3e1405c8071049a12d419789ad092e15a4143827f01ba38dc00a834d171e217c17388a5131a06a46918d27198e300c4708cf0869b01c413f819d0172086412684b501ba005471b8b65010a0fb41cf8be0850f01c412680b9043237cc7c286c7065e2d9432f866904ce3b3c74c8b8f147647245cb879713ce220415f834d050d15a65028ae704d603c229fc445049a086488c80b900e212d4363832f237219ac32f826709db28ec3ad44b58d8e0a6a222c21900e202e476385be853713b414d421980e2071410c43df8d5e285c4f486af142e154c22285a307be456408c86b30d621ba437e84211f9d11163578a170d66196435886a30cc644642b491451eba0fcc53289c90841094602186fb1b6a3e14029421980e202e410c86c10d06062c1289115228609943d69149140a25544ed425184321114038853f17b602e4360818b0d9a18ec44c80b90d0616c4360818b2372099c3358251102e12d43ad8e2710c11b3605c86830b621b040c591b904ce19a433586051e822e5c1f284b5113118ee01d8c068a7f01c410c86c10b7602e40cc8df30d06166c4e2866c8433086431d819101721a1c1329143222a01c429f85cb140a089231dc0b90432450c88a80710c7515a613291b8843301c42df86c504320cca108c2111db5086610c844500e22e5c366827f1e4a15a2366c5bf049a111410c853f214200dc5cb8c07083115a63cb8418843301c42df86c5066614fc03880b9043215a225ac24d0d8a4724723421980e214fc2df82190cb609ec05c86c50a1612d4197907f1c8e2e3c21d8826843301c429f85bf049a02e413d91b904f637cc570866d016a142c10c45698ad209fa29fc4450a723f5c2df444580e202e422282650d0e1b34360818b140a2bfc15644458d9a01c4222889901721a0c360818b0a7e099c6b38037229203742cd80b719863a5a29fc6c10172062c41881f90a7e2e02418c6c113651b362df844580e202e436284450d06062c3668265238a281423682248d9b111403880b90d0616c4362818b0d9a09348dc866b04ce205c88c875a902f28ec462475b849a1b14723839f23911b3644c844580e202e43ad824d088a44548a1863b84ca1a1c31d850b140a46e410c91488c771a1c13284651e02385c40b44b58a16281426344458eb6111429f883c888b1d6c05c824d0d8a01c423284b5010a0cbc5c782671ace00dc0698ea915c2196c222839b1172102471a44458d9a209c22284c7090e18ea413c085088610247158fda8d9b10ec41384c6896b1d6c03880b908ca094412682490d8a0224366827f0cbe47245cb879700e209fc3348d671c2a279c25a80b88f2f00ec88f46cd80e21b14197875b00e20934124825101123e1405c8b650d8a1e5c41886cd090e20f63218b348d9b22041cf833f03d2390441e86cd0f7520f60d4884e906302e4362907f104f121c51f479787e213344bf848720fd07a60f48b7e8eb71b1403883328dc31a540f481b7184a0ed460f46cd87720eec6bf46958d2a1b341dc83bb1ac51b3660c83b5182d1a564138c1a875b051c0a483dd1d361442194ce5514521bfa163c3ad206501c6038887d16b20ae402e428588ca1b32038c2b9056602e4038832906460a1433186a30cb21acc02185810d2a0b1c370875b06f615d428546e18d661ac47928420858f010c3518e270aa6403400486b3110222bc3ad8341187a1c042ba8baf0dfa2f1c16346959c4e436400a8a648b03426c00a83f2870f057c263428580e20ca415c8f2510fa168c2df82851582)))) (q (q (ReplayFast.packedGroup 6 0x6a4627816b1baa45ec190843505e6085411e87548c9b3fcc4994649861e27244f9812e8bcf3e2c48f45ab91320aec8c545958b1e1a2c2de45919c9627445af890a8a5715f42d544ed83aa31aa254c1d9144d0c3e4ee868f0ffa1f247ad868f100a1eac3fe85e7095222f44e4853900e20dbc2958d8f01b6034c55c90b70f5e19c454383190a3e27ac276904f0bda33844ad830f106d12a645e868f0ffa1f2429589c909521aa42c889eb0af616522c8c4a90d521aac338868f0ffa20dc88388648953179c2548a0d0bda22fa254c68f0bce14ac362901d0952183c75588030f1619242c88c4f23751926627899e8b23200c3c587fd0f363e4c2c88e4d10a5179e4e4852b0c1614d435689f68a5727fc29586ad0bcd14ae326867b123e26a446f88cb0bea14ac19945e793fe01c448185e70c920b7c46789c906de14e42c785ff113236ec21046498c92147c3cb45e7920627fc03889c9157242dc29c86c5213a2b04543851f0bce22ca481c903109a0b9441b4a0d9d5614844848e9f14e119263538648920727fc481884d0bea1e5a4ffc9ff13ba1ab24a3c535128d1fce01987f293ff272476c88bc93ef3dec58e49f38a6a2b4a2f3c5e71ef527ae13381d5165a2fbc5cf8aba93d308a447349e7a3e21e5a4eec67b10a5233e467897293932714448496984ce07545a58969234645424e2c5f320ed1f466b3918b04ce1f42465c8df05ca247a1adc35b1d5d1d7e33787370ebd1f3e2988796844317ec04182210f9d2326465852d0a5e232233fc57d0cfd26d600a8d6c930b17f44c249b38d8a318a12bc58904ad2676233903e932f02747e54995867245c24c5c24d13e526160438cbe8a4f138429341b383660ac24b4c2f917de0fb24adc90f220e274a4aac52d06b6440c62947bf8d8a1efa4a9c35b06ae2892498c931129d2546076822489bb229c26e88809297021c733494789f215e2276cc3909d924ee29d80d7028506ae0d580489107220c26b8884926317dc2f78974924f0f2c2bc430186023ef248ece4b07221e0248ac6870cda132c14a8042920b27344fc86e3133d23ee2798c56907b20f448f48479402191a037c06f1e4e211a478d0ab0fd10b7e16f892711d11e5e3cb8eaa85bf0b7416f88d291b7254467a48d18d4641623c2c7851bf20f4a462c4d107a522e61a2858c916b162c84f48439086212a0ffc0fd01d207fa457cb971e5217723f5c6110fd522ae8a388aa906317c441845cd8b9a3d6a456ce2f0d82373a455d1f30bb9226613382d923462d9a449c9eb07b628322c6ce170b1910de06c853b086e223674b8887828643cc03e887d822604f212ec03304b921de4df807090eb21d452185f712b121d62f885ef128110de03880d90a7624ec27784368cff19fc0d48b831fe5091e30382470c8d20f666e90791ca116662cc883d0f8d21862f985ed132d217e0cb81911171213e8eb8985134e236c84389a29087211426d8842908f2d94323483d8e8a3172164c0ff059120d674b8be2906308e462a4437832a06747728dcd06ea10da415c1d50fa104ae292812a904f003c034481789de11948e78490890b176c2ee858907d91136242844c8bd319dc3378c9f0d1a241429087ff0bd1200601880dc8fe701a4051877c8f9f25ec2ed47ad993a47022b4c0d301b600641a285688f2f193419947398e722c922d6c57d0b59092e41584168427427c2ff824a82df05bc109477d9e4e3de2256c9f705c2256a222c445095a24c23adce2f0d821022256c44509591d065fc8d13076e345a37dc6050d9b0dbc89846c1810607748d146b19122227c2c988b08c931a3c3fe86491d5505865818b7302c20b5a324cf8b0bda25d2321caa518762dca312cb97101617620dac087036917862928e2c831f2e5c0c78329802e0ca223ccbd108f116062688aef09b115a606d912c82df05bc2f688468a7f021c82944eda0122a5a264c65d0cb60d420f0c58903c2095a175c9d314060bac4d443298b120ca225aca7d0c2229ea256c2e311a10e561a383950f6512a628e83bd11f5111617282e111e111066e6896e87bf22ac2f785f311690ef635187f2869b411c43341fb83f630ca14dc267221e078414d43338ce238f20c7c39f1e522e5c043818e84971a8c1b4824b157d0ca62fd8cbb0bb10c1e581880105ad0b1e1d283d2853719a412b910e850f076c024426b888210e42f0426994c62a845a18a7e84af0f9c5664219843217c42f785ed128d086610c89690bee295210cc5f30bea252a109c16f109107e654c8543151d05be2f885f51169040626483c5099d02e657984ca80e329e405c8071043205bc08085370d8e3ed45a28307060a07e43588a23014602242a59032820302e40b78687043201c489b82652286040435782691d46226412b824d0c7e3a3431585b122322a7438185c5055a3d7437e82130966384c0df8553115e3f2a12bc16f017208640389137020209a488a88990d5e1a8c34382650b76066485e8aff05523d7418383051e722c541f841018432095c41a807104ae2f6c12b86c5043205bc88a80cf01721a1c132914300e216f4751810115c212a4156425795f208640b79115019e02e4732816f2286099405c8687043201c488a80cf15c2040433382ad22160adc2e0416f843201c405c816f168a095c75c854d2065095e10c80b902de) (ReplayFast.packedGroup 6 0x19a417c485b94162614706485986e2160c2d986090f66282c04084a9083200cc7bf485786ea433a424c30d0085186627c86188e27453440c821683573a4c0d58712908f10941fc87cc88673b7c76584a1086646947c040f7804200fc8be809519e503d607a80f7001a01f40204835908e35ca3f1c7e3106a20ea423cd69199612646644835847e08dc424482b905608fc11c892a9057256411b89f48fc708e478b4517810e2b8a203c071080e29e4352830d00860f541ec891d0da9101e03882bb0d3e09dc03882bb0fc6145c41a8a351056101a41ac2770a2e01c415d840700761a64558440784ee29e403882bb080e2202415d14d10321a645d147e78ac221e23f1c5170b751afe35f8dd88c4f3c541f645cf85aa086c63545738a6a0ef228bc5a300e20aec34f8071057616c431390cf033201c415d82550ae6160c2fe8d950d321a7453c82770dae19b47c4854f0a2e14fc20388590b9e219a2b9c62704fa09dc53c861f00e2066412a90cf0576101c3f385730d7e1f8a2b9ca79033a04540cc80711f123e8c2b9830d0f0236b46d88cb71aba368c61a8ccf013e02ac38445738ae607aa313c07105761a7c03882bb0b6209dc53c80710576101c13e819d032a3cac13b819900e20aec41585830bfa1a6434e866d0d76189c1868781050e01fc04180691b9e31bc4124627a3c6020c03e8085154a189c03485170a6a0bcc36b8859018a215a28bc5170f65101e36d8699080d20ae30f827d033206740ca8f2b0fce01c413b819505761a642cd866d115a0c343c090db1b611f8e0f586d7061a1e046d84271801a09c4558434388fa0d0c1e947d39a4610cc69542a98082337c73a82a88337397c01b819503360dfa3dfc2371cb11dce29e8fd68ed708a4251474d91ea1d3449e4755874638cc423474d846e2eda2f0c68504ca397c0ca85e08d6305ac54245858d0a0aaa077ce9301de0b520cdc6670cc2161435841938326066c00c46b18d0e09bc4a880188b5703b42d58e5b035d1ab66248d41036e35c22d5c6870b551aae6c58a010ab110de1388436883b07b420e464d8d4617f487b4615887232ba0bfc17f0e25179e522857d0665140613282a3221612ec1e942ab84ca0aac72f81910bc10aae1328e970a0239e473b82ab010603ca2f0c5e101de424428045e185560aa477a902e88df11bc0d045ab84e22daa06bc0d706ee45a22cac0ed1d1d08ee4a9823a8b2314e420b456599de21a220ecf0b08390b1e04082c689b71dac808425784ae0f9c435443788da39a220dc1d108350f8e3518f98863f018449d42ad8d0e09940c88e5f17a228143f18e7905590346068916c8607013c18f80d5025e1a2c181431f81aa013c09782190bfe1a8c2c78deb048218f441a4303843e0f9c15d8250848314f403190268433163c0dfc68b0b7105ce29e8063204903fe1f3801881ab01c4345804f022a035436280ff0a6e21dc47d897f1bee40cc649868d0ffa1f243cd81731eb616420b9c0710ab618ac1d3831707ee18144d683e301fa1bf42a981bf075a05cc3bb845881ff03543628071009e1a2c10c84d101fe14ec06c87bf0482123c57d84370cc607f210cc0d50d8a01c402782190a7603644bf8b5109b50906362860506de3dba10cc68b0b1e013c06a86b10d8a01c429e8605170a0ef47eb8ded16ea2ba474186ff038a141418f83c507963a5c88c8303236626ec708905081ab013c2b290f1009e1a2c06a82190aca163c87c8c7910ee398412087fd0afe1e6c2c8ca7b12aa297a2b2c0d50432065c0c88071009e03fc8e9853b01b237347728b5106a637dc8c0868f0ffa1f2484985f314c1086606a858f043241da07fc6b101ab013c07f8b91019e035413e8251002e39ba2a2c3e706c616242a340ff809e14f4038868b01fe1b1c76c88770de6324c26dcdf709b61a3207fc84d01fe1ff43e48ff289b71ff43e48f5b117912a62ff83e587ca46ca21acdcd11a103fe730868f0cf603fa18fc3cb17a50c3e1cc83d286071b143028a3b06460afc32342f39f6e2ea40ec801885df0c0c2ff8abb12f64612145c85b10b908f640287ab10061b7c2b2412d89521f4a07fc9a92376139426d898d15722692027c68b061e04bc0278267086a0c3c097868b009e163c2d5404f861e013c33b868f100e1d9c3fd87450ffa215407f812d047a17b475585e11ef908f681e89d8825b284447985ed23c103fe33889af11be26042f68f72809f19dc34787fd0f92013c3548b88809f1a2c33b868f0ff61d14401878b0ffa0c3c09786a3139208f44d685950516013c2f387fb0e8a0c3c32688070ece1fec3a286ab074e201c3b388050f56200c3c587fd0e9a0c3c4e483f71c5a0bcc0b583210ee6313c2c88811157224bc8cc404f900e1d9c3fe87af0f361c840f2812f1352237c0b5831f06421dcc1748207134a2cac55c8981233246ec07f82ef21ba2c6c7c9812d0a8a013a145c51f0f5e19dc4e4830f025e17fc338898711e6280c2be81a9189e183c30a8267165607545a582e90bba03ec14583d5209118564c387af0cee26e4837861513fa117c55c89048d570c7c0b58c5d11d119361758c5d13a5192615d885e8bcf099c21ac82b16d908f6345830f025e163c11e85ab118508f632486770d1e201c3b388030f161ff43e4862b061e04bc2e1851f0bce19347c5896511a6)) (q (ReplayFast.packedGroup 6 0x1cec67181470362295c69688ad1a3523160e5807488c3156c860407588c201d22e6c3c509623fda241c3c516dd118669382d19a56158467840759a56120c691807518f633c4693842910ce022c0a682d100f63c443c788e908a2300c1fb83fb08063494690802f079e08aa168c4611a4e10a443385cd1806029468e82070406347c68d88c50f261e447878f2d125634940ef85130942338c66382d11b0524ae693808b00fe17544958181164e26dc0f282d1120a0162495c3f708062c341a08d20918b219c693808b08a2115c1fd862b1fce34922e6cd270852219c045808111d21e4c22883f707f6100c6928f1f1a41118669684611a3a02946018cf110ce349c2e686130f9623143c9491d88a20fdc78f48e990ce23167a58db28b9b300c6788d2710ce01ec3728db288c3349c43382090c5e265c67840758906348c69588671a4e028c68e8cf108c201d469682090c5e265a03acd25067633c40518d1d0142300c6938d2b10ce183c03a88c51a4101d6010884707f21e4c3c880750ede05f410185cc918b33c40518d1d1a4e219c4748d1b040623144cb48e9806a07d47e4446188c223a2483c0031ff923a64338d27014634747058d2d0852022c22b88c58c56476a230ccf11a4e1e3c03d80a31a3a020410482031a5a346c2ea88c507de005c23089b6918b028c68e82031a3608244838d2c890734ac46284831a4a0d1c4748c7b0146347410482031a5a346c586890780be30da474cd2b118a120c69288e91806029468e8209040634b468d85d51c4d23a62418d251a4e10a4433808b11d247dc37749058232338a474c8671b65120e693842910ce23a43c987911e961dbc0be8f2d0906347405180a518f636cc60144839a4e081c10482031a3e34b468d890518f623744be8513022a120c67149058142300c69688671a4e06b4690802107f20ce42e6cdc90b9a0d7a474c8671a4e022c22883fb07f231ec69080a31a3a082447448c59a4e34ac21488c518f6028c68e88fb19e2349c481c07b0f1d23ee4338d270116115c705862b23b634b2462c8c519e123a60d68d2c91bb06b469048c59a560534693842910ce022c3bf878f11661142433cd2710ce34a41dd83b5075e300c6908d23014a02840d68d1d18f633c4696862f0ac6082446e8d2b029a231246ecd2710ce34a41dd8c03014a34741d78d23076a34840d68d2d041210ac1d38081067e0e7424b8cf10ac6028463d808b00fa273c66381491196204c467c86d19552316693842901163dac459c3f707f61334692486791660204462886691970484564901a862b01f403f90bf04de0c52462cd27076e38a460148b3874e349c3bd8d23075224dc69048ad8baa3c9a115c3410455225e7e18d1a910f0ee41d98d2110ef06b4691486d822a0464204c40919c521ae8178cc690cf3a1c69040978f1e1c9404b856302ea08fc7ea485d8cca196415a82a903890abe13782ae8617010c1858e7303890eb61d6855290970ba451342ff854e0bfc5c982b311120caa421c4ed165a08a4840459588ca16548da42ab856a1a141558b0500e11fb633785b320ea24d47c847bf84ce31aa2e7c2670b9d1e5e2d183808cd3199c33480c68f1b1ca47778aaf092e153a3c2c1eb054f2e4c0ec826d01de0acc8c585830d4a0acc1bf82a68ea301c4097470f8be22d4a328c70f0ca2101c83d46dd856a101a00dc3b1003519fe3df8a07047224b226ec4dd1cae438a00dc01b007d18f60cc8a008367196c33481b313b518e603882ba8bcf0d1465645d78d6a1fb22e4ce25098d140631e8638895b035409743339eae0712187c5b3116d09a62d98269116d0bbe3c68c8d191d09a60788269037a163c7e1803b006e0c3c5ab8c750b6e4234199914305de12b42fa87970bea19c46ee8237142512b68468671193a210c38c87ff12be3d944254333809e2302187c26901e2163c7e1802d00760c3c2db804f12d6179c42582e511ba23fc483867f16860e34462430f81e209a42c785b71f86450c177830f193a41da187c58f12d6179a134c0f1037a18142d98fc3001a0dcc01b80331c02106437d842107aa30dc35b851d0b6e191c53a822d1c2a22242eb8269061e445406a89770bea3774172891a861f08b46c5810d1fd60ba4177830f12ee17d46ee430fa0d617d442086dd12650bbe3549077088909a613489b305de3fac07d8aa10cee225c34687fd0f5e0bf658d8a7684d3446c6c5810d1fd60ba45508925112e3c3443640f181e209a430282410b663f0a134c85d10ce17ec2e48fc3006e00340c0826903b6385444382231f6109a62e48fc3006600dc09d85c901e2217443385b71f8600dc016803b002206045ca912f0d6e147429d82fd222a0cc4669822d061e09a45508e6110061cc46e089aa84d30c3c06a8268861f1344187875085fb462c13386a30b6e3a4c17e82bb0d0e22dc15885010af61e144b58333095a284c1708841168625323c2c6770f5a378217ec2670b6e141415d895705fa1e12434cfb31511217642e85c98b6603c607885c890cf07ac59740f18b623f0c01b8011001a43d442e886700fe01f40408b271c1a462c203839f01e2389434f84c690cf00dc03880110d7a060479e886703b62cbc30e904290cf43d435e81eb1ace17ec20386470d3e186c794897b20fe073242ecfc3006e00cc58542f99696) (q (ReplayFast.packedGroup 6 0x39c010917d0dce1cfc80883c51a45055669384891a4203de44080e780020ea41db8d23034e300a020c04109123484693800109de22142018c7b01b21012020c4891a42349c238849701ce0e9c1e28d23066e010407c8c03004203dc8be40f980023b5a020c4891a420f1469183a700020ffc20183f9080231ec018840519e204540998ce301f2010460140f9828e027424b8b4d004245f483086e50dd6068c39581710ac234ac8b38cc7093e2eec16d8de681cf12246908d2708e200040738d23034e1c1c6018d25076e00848be83f9067203da073c4891a42121c69383a901cd03de79f86e681cf00045a788730a1211342018c7b0062464403640c386720d7205fc3b31e6a36ca051c0010e1902860498f9b00a9022e000804080bf100c3ab405980022b2c74a8d2119c632ac08b8fe11a5601641d383c71a4e1f4c04e8561017e03f463d40598342000602c8c7b0142300c0518d1d000234ac6788d2710ce022c0618d1b03ea017a061c14d0ac210a4101916f132e1cac11f817480bf016463d80a31a3a00046958cf1029a349c2b0842900be022c03f818d03b60b3468f831b22b501660008d2b19e2349c2b0842910ce022c06184510f221e3c3ca8f2d0e56039c6fa8055003a01ec60180e91a3a08bc02c40e781ce32ac678807d10d9030e693840301863482073cd27000234ac67885610852219c0458023024202fc69080c31eda0152061cd2701020fdc1fd8f1f1a4902fe2018f6d12f9000600081ec814b0f3477e40578296052468f80f9198d000602f8d27092e02fc6908057180645f437286eb1d963b7c3958dc31a4612ac25f8d29198e00045578d1f19c605540618cf10ac6405c08a901480af02fc690849700be219c693808b00fa029405080e71a3a31ec6788d23080612ac25f8d29198e158c0a488cb102232ac69680570dea1bdc777872b155e19046718115160d015e02f865f1a4e25f402b8115023207940f38ce31a36287c5bc40e7817e34840508c7b004a349c20184971b861dd479688c4817f349c05f842b084e21dc69640bf9a4e02fc6948e95180601e467840bf81ce03dc268805f0cbe19ac01780bf09960cfc18a40bf80be197c335829f017e12fc86c40f781ce125c02f8d27180633c407b8cc7053e12fc69183eb0e560b040a38ce3059e39fa160c563011647b40ba40f79a4e33c42b182e9092e219c0458b4d0292000438b8eef0eb21db43948fd508a2139c0ba88d90bde14b4620400199e2052424b805f10ce349c0458ddb0f722abc140800119c62e9c18b807481cf33c468f80e7180603dc094ce951a5103de0738c03014a347418d8207029603dc63d8d270ac63002073c14b01ee31ec24b805f10ce349c045801d00f234a42b180751ffa1b943758edf0efe1cac10682f1187e405c0738ce3022a331c169857681ef349c05080a3180634746788079012e34a203cc4ab125a348a03ac56305823ff202fc8671a4e022c03a805f1a521024601812918f6028c68e8cf10ac601e469080f7097a11842608ffd1a3e1bac18d814b22ad12f65a7842b084e10946968d231a4a12dc25e840d1e0d13060948c7b00be34a42048c0319e2349c2b180a31a3a01d423091a90c5618bc5568d2c88c303dc24b80791a4233c42048c0300ea349c5a7801f1956130469685e71a4623842308cc68bcf01e446e44c18002000c07b849700be34a40948c7b19e2349c2b180a31a3a01d443382091c163e3c3c98cc71e1e12fc1c98d22812f052c809809681ef07b403a407980be34a42048c03025231ec6788d270ac6028c68e807510ce188c07b86eb0dde1cac3ac88471a4a0d1c47d8079154e0c5c18d8d1f21ae3f6457244b9884a3492230c0b5098212e42f3412999e21024601801d00ea219c6938ffd0dce3cb42308d21115a04a2230c409180600744338ffd0dce3cb4693807d080625f47bb88ce881301f40508c7b19e2118408a8121023210246554461814231ec69384611a42100c02f8d2919e2158c433808b12fa1bdc37c872b0eb2114403c88d888c31184691808110d70cfc1e1839e88c3028463d805f1a5201d469384611a4222b4693842719e2028463d805f1a52219c03e8ab70f261e447878f2d1eee32ac46280030726125c24e886a918b028463d812919e1118667880a118f6219c693808b0806009455b87930f223c3c3b78f2d21c240448578055198e11c465581151fa5017e714805f118a348c03a846119e123a624b8dc288c331ec6018d27084e1344433808b11d224b437a8793024e34842308451115b0fdc1fd822ba2be3492094c08b00fa3ddc4678054824f36cc373873f0dca3b2c00e842708062b6402b8dc31eee114c8088127025217c459e405f918a01d4433808b0142300c3118d21006a08ac01f801f19560f2c244879700be301a115cd2700ea231469186231a42109c433808b0dca1bbc3ac88ad08a6115c1fb822a925b125c25788e1198d08ae2ad8ecb006a0f2c433822b1a4a4304495c49703bd22b603a88c519e2028c68e8d271a46109c315862f1a5a404c5568d1e8c4733c40518d1d0142300c6938d23084e219c045808100fe008401f86e50dde3d2c3b48759115a18ac3178d2d155a188c68f85c3029647646e48d1b0baa3492456cd271d96370c24b8cf1014634742138867011644e422b8d250ab6) (ReplayFast.packedGroup 6 0x3dc0c6c3c5017d04ce012800100f23a2c05f8ed718062d3c0fe8d2b1a4e10a4045818d1a4102fe00080251dae300c2ad8b4f1a4602fc693877b084e02640458d21091204cc1fb84510f263d2c6d98c7b082a14d42d18b690b7907f62b5856d03f904ce0458d21013201e4012855b00022c447048c7b068236cc69286ef07f6480205fcd231a4e000476b8c03084e02fc045c079004a156c08c917d1f7e1f3203cc0250ab6045403c8c7b006204cc6788ce3028e080c6908d27013a05c43948f4b22fa022c601420380f231ec678813319c6051c08a80250ab6349c04e81710e5a1d641018d23084e204c07c877b0362115c119825d1a3908ae8e88c02840701e463d80250a6e00045a787e116922da41e08f4c83630fdc20684b908a1063624487f680f3009408a855b00f2348407c8c0319e2349c00e83a70ef60eec19f8d2906d62eba00ec08d1b6600743758d2b0e563e32093cd2718060eec3bd84b31a51025e0a48641093a025c3924079822a00040d38ad91a4d01ce6d9808d15a901061008088804b349c03c8d29053e01cc6908041079e009204bcecb1dbe0e4c00380e2804b349c67880251a5601cc690803900f234a402083a71806063404b812718f5025e04e80011d1610141fb840d1a4a109422887930f223d2c0be8ffd00060f8479281f51db6347455580971a3d06366018d2719e2009469580731a4201e46948041074e045400e8c7b0266338c0a388d9031a1e34663401d813a00746d986e71e5a01545df83f70455063608a8c03004a34ac03c8d291a4e04cc671814711b21cac7118d2307d604e624b822e804b01cc69080791a52349c0208001004a045476b8c0319e204e424c81548273432439583eb02a9009669380791a5215742a080731a4200e402080251c06331c24d813918060f0c26388a082730e9c09c81558782348a09cc09902ae387c2198fec824f009484189051059046e0a687930f2a240c7a5872b1b662a9c63d823101cf3c9468e407380f234a4693800100e634ac2ae842919e23b5c601917d0e461bbc08a875902321f32039ccf106a601e4020800100e6331c0b18ed707a610fc710407380e601d607c8c0280e7052469380791a52158c04e8041074e0004010917d00ea1bac37783170e561d64320811502321f3422c842b047e34b40398d1c814b00040d882071a5a2aac68f40799a4e00040d380e71a4233c404e8041074e45f437787590272046403c8d2b0ac2193a03cc079014a055208cc00107ee100c2028c7a814b00945e88d2122fa1b947658079014a370c5728d22814b00940a48d2122fa1bbc3ac86eb0e5602742688041074e1e740648001014a046463d8e8b080a046c0cc83f7112a2a9c454845905c617b459e411980f245f437787590dce3cb404e84d1074e049c08c8d2319c610fc0af8556823705ac0128d2122fa1bb436c809d09a201043ce80c9000200c47458405210607940cc83f719c636ec0c6811b1e4a346c59e8d1d0c62080c12140a5a2fa1b9c39f86e51dbe008402083a7004a03240008b4d105220b456c8c7b0062101406e83f70152038434080a50f3104e60738d2122fa1bbc3ac86eb0e561b9476f803d19e2027402083a7004a03240008b4f022a2b6463d81330272338c0a381710ac234ac03c91670a0a331c1678aaf04b6226c89c879881cf0f2c02040bf87963482020ccf1017e0104038834d104902963b483391b920d7c1ae86cb0afe117c68a82630cad010600080a51d6e300c16080411a42045469380e715b231ea073c0e7022a00045a78031026604e467182cf028e28dc022825b813a0004601802122fa418437286eb062e1cac0b884470efe080411a825b1a390b3e546838a85830294012850a817f02940208d2101ce349a052cd29004a28a469480250dae1a2c69480411a42125c69383b5059e300c8be86eb0e9e0a7c2744041814a009402086d71a5102960128503008302fc0528c031a4e02fc0208d23076233c403c87e71a5502fe24b80411a4634a41608c03017e0fdc6938cf1084e0ecc55b87931e1e3d2c4838392817f010469183b3004a000470483411a4a02fc0ef8c7b0ef22c44099872b19e20454671814705a7236469342c18072000402240418082338c19f8b970e9634942898d2a8083009401c87e5016e0cfc1b5803901b9009669380411a52009416082d310f10bc624b849b073a10fc69542d39a4e010414f8d28859f000475b42c180020ed41dd8d21180600e402240c39d6e300a012c0411a52349c01282cf1a420b04691822f01850b061e48c0322fa1bbc3ac829f108e451c69240c380820b3c69083a71a52349c23882c11a460f2460180c322f90b061678d21074e01046948d2708e2370c1608778859f00940208d291a4e0f046918cf10ac608bc45042cd9b661bbc3ac82cd093234ac6788ab707f644d469242cd9b66030e16086ea804b0e9c0208d291a4e11c400084970186348c0128c5b0e1a0b32012c0410186348c55c8497074e34a469384710002101463d80251a420f3c166cc0307d60b063a784e7053f158c67840259b86009420184da81872ae41d38d2708e200041e483c11806348462d802122fa133420286e71a4a2f3c39f80c2845f126424e8d2b02ab459c66340419a4e11c400084891a42055402083f7031a069e76b8c02831b))))) (q (q (q (ReplayFast.packedGroup 6 0xe9c2ac807902be059439387250e5a338c6788d1f1da61d6408b838f157a0af46938d1b203e11442158d2c803734a469280031956300c00f8d2707761574214803f23521b9437586ef1d961d3c3ac845107ee007400d8d211b4e008e2668d22803b3b2c214855d1a4a000c6558439087a348c69684990b4e3e9427384e90c261a3c19e84730fbe1f6a00dcd291a4e157460183bb0852000c655801f007e1bbc3ac891c800f007468e80551806001c01d80031956006c0568ce30156331c2d180231f7607940f388968047049c4ab401d80aa000c655801b0156331c003801d005e079401183a70ef6049c19f90bd0739008e02a8c03000e000c6558d27004601cc1fb83fb1a4a0d0489a8d2b01f233c2017cc03000632ac00d80ab198e001c7dd83a70ef6049c862401b800e349c0018cab0046006c694802f009601546018fc71b650156051800680970ebc05f8d22805f006c69480071a4e024c0018cab0046000469283fb00aa1bd438580cd005e300c02f83a70095017e00380031956008c6938d291a4a0fec0178c030126015437c8759084a000422884d31e8e4744691402f877601ca00dcd270126000c6558023005e300c00d8d250fde2efa00dc02f1806001c6938093000632ac011804d018604e46918fc7003500be74a80079a4e000c65580231a4225f437a8f0f0e16001c1da802e800f349c690897d0dea1c2c78780031956008c003802f9a52032c0018cab015602b46638ce31e76255c4748d22800f25f437a870b012611d4407800700bd00766938093000632ac011802f1a52007469083b508ea25f402f86f5000e145200ec02f1a5218ac6938093000632ac0118133067e007469283fb084a015405086f9074e1d6422a855d0e9634aa00ec133017e00bc6948d27000233c42b1801d045504ce0178d290c56349c0018cab0046348c1d7842701420fec692834119e2109c0018cab00460ebc05083fb1a4a0fdc04985631bae1e543958171029a44d4695402f8c56349c0018cab004604cc0ab802f1a4605f474a8d2082fb109c0be402f8126000c6558023078e12ac2598d2b198e04a405587111e5a3a844be8055019a34841fb8471005e206a0abc1330c56349c04980031956008c02681571a460f1c3838d2507f6109402a86f90eb211540c6900105a106362ad83c70e0e10642a78d2b0a8622120abc62b1a4e000c6558023084e055c690817d88060ea40504157826600041e6804a826718ac69380031956008c6018ad91a4204cc6d980730dde0fdc1fd87591a4a055c8af8d2a82af1f2c6784139877e1c1a099cd2718062b646908093074e1dec05f90011a4a34ac5df86f51dde4314094c0031956125c2599183198d0466000840d16220d041288f1c81870f2c24b80031956030c05f9175096634ac66381571072386c3758db31d2a300a061c0c31a4d03e60018cab0242158400e40c381862202071c0010095030e69183af02521dea05fc3a70002030c05f8202818734ac26683a70e0e125c00083f7081a31ec0618cc70096049a061c0031956055c41c87111e5a3ddc67840bf874e45d407b8d28815308741148d1d1a3e026e04d8b54811b125c2508957198d022e1fb83fb070600d463d4079800632ac0b1815f198e33c467181170c8101d67898c7a804b45f47df88468007009403c80bf000634840548d2300ea331c05a8d270232022c7e98c03011a200463d408b8a6612342b881631cd901d669380f9180601d405b8ce30152348c0018d21011645f421586e51a5a3b7c57b8497155d01d60018d21017e34a40008075074e0ee4061407581c6338c03a8cf10006348405f8079004a156c00080210dd61cac61f8c7b00623a2c20280dd133a217a071c0e3017e15c401240e3800602fc03c802520162dec8e1402180423ff2054cd270006348400084270116069a001cd270006348c05f8d2900f200041d780a90f263d2c0718d25026631ec6d981a68267103420240a98006348c0548133017e34a41d78427007200942ad80f91806026422883f7071104ce03c8bd081c702fc69483af1e1e04e40ef40a99a4602fc69483af084e01e4012855b000202a400a8341133a34945888c7b01260fec046845118061e4c0718f0f125502a62388d23017e34a41d78079004a156c0008b4f0152038c60181330f263d2c3d38db309d631ec34584050b460dbc4d685c08267026405f8d29075e109c012855b03fa114463d83f70599038e69180bf1a520ebc11783cf145502a62388d23017e34a41d78427004a156c24b84e70f4a1e9c765879303be34942b8843b226a3c841fb8c7b01261142001c00301c6300a001cd27000631ec05488b3011b02fc69483bb1b661bbc3ac86eb0e56023403c80250ab611442148d2b202a04cc6714003817e34a403c80011d16101420683f71a4e349421280e3180602641dd81fd0f261e447a5817d007e000c79281f507c206b410840e38072000486340a9867e02fc6948001015202d405b8cc719c6053c0c68c7b07820bc407187170eb207f4101c04b180507f603c8d270002101405f8d29004a156c04c83bb0361063619f83c1016a331c05b8ce3029e02a405f8d29004a156c17880e31dde1ca4099cc3f19e103de1dd8d26817f009405f8133031a03dc690803909120cfc3f28e090a6a18248c940f79a4e) (ReplayFast.packedGroup 6 0x7468f814b004634a40018cab00021dfc392804b022e338c0af8089043a347418d817500af158c693404b82961dfc39282d2800b001402a8c7a800b008c694800501ee026201fcedd1ff900160028d21003a347c10a80231a52349c0a58001013a158c8b288130eb200be08a81b1162100861e18f12800b001c69280231a52007468f814b042a008460180031956001403b8c7b011e0ff48bf8fcc800b008c694801d1a3e0014014c09d1a4d00160038d25029608540108c030672000c6558475004e3c447e68b170e161dbc791872506ba0fdc1fe8c7b00522c24587811503ca026c4078d1d000a394c5108d1a80430ee404a8edd004100760118d291a56001c6928003195600046938055013a158c63d8aab1a5a0074601801f004a0eec7fe91a91a421bbc31787591a3a06c412e401d80aa31ec0118d291a4e027469580071a4a000c6558077005e348c01f8d2107f20074025403f879e00fa025c3f9215d00fe02a8074805f00045558d2d02ca001c692843f01122eb410d8d1b1a3a18bc4ca886b1a41008e69581cb004600bc02a80750ef500be0018cab1a56017c601801f012a00fc37787590dca068c76f8f4b0096001c69281cb1a4610b4693805518f600d40178cc701560524070877f00d6057c0b28ce31a3e0bd41c7402f9a56012c02a8c7b006a349c011802f1456072c69180071a4a0cec0018cab00be300c00f8095007e1b9433e86ef0eb23d2c2688001169a2d3c0b1806b028e015c0a58ce31a3e02f45ce8aab054a34b41a285a5003205dc36580af01621e8c231406b800e349421680010efe080405280891a3a110c6968ac30c26346c039845280bf012c01180e2809700bc2a78d210046001c69281cb1a4610b40018cab0ab6349c04e83f9004a114460187911e5a3ddc03a402f8396348c0038d25000600bc65540238396348c0038d25000632ac1d380230a9e00be24b84af03be02846634023879634840038d250ab6349c01283d11805001e0018cab19e2008c0038c7a804733c40178d2b029a008c6938cf1005e34ac2b08429013a0fdc0258d2101260454035805f0dca1e3c8be84510133300c03bc3a71e2501ae0118d2719e200bc6958561085201ac691809d07ee006c03b870708a20f1c08d8c02805f01ac6918cf11a4e027400d84ab1e8a00ba049ccf1013a34ac049856102e101ae6788d27000632ac0258d210146338c0568147022e02a405f809900d60004100808902ca347c10a820d040e34b468e85d503e6209c0ee40bf8006028c011840f027902a6213809d004e0a0a051c09900d6008c693804b1a420ea42138cf1013a1044207801b00022d3c0af808904021aec2b6873b092e12bc6638149234d02660118d27009634841d4842719e202741fb8003195634ac049814d0ac205c422881170f26338c787808d1b8501ae0118d27009634841d4842719e202741fb8003195610ec6958093029a15840b88451022a045c3c78ce308664114663402399e2000c65580011a4e02740118085087634ac049814d0ac205c408a811700d6453c67140239a4e33c40258d210036000c65580990046125c25584af1a46331c21383a9156a028670e901a8047008c04c801b0142300c58780a30ada15ac1f1841e814702846018b0f03ca2c2408a80291a4e109c04c8cf1013a000c655873b19c602b40a3855107e2059468f8af11a3617547298d2d1a3a085431787428143349c03b809919e2000c65580a10ab61cec3e28ce28143349c0258d2122fa1bac395809919e2027403c8558813333c4693809d000234ac0a68561012605c408a806b00220fb2049c04b1a42006c39487251e96017c8be8c030126348c1e3870681271c9402f8077009634843948f4b22fa300c7878d2b19e2006c0018dc3011a10cc02cc059198d01de0258d21074e0ea43838d2280e70fdc729405f892e012c690801b1d963b7c6e18d23095604a4695401b800632ac00d8ce3015a017c63d8d2900e610346938d210126300c04c80770e11024e039805f18f610346908d2707ee34a40018cab0126348c857876f0f262adc678409380021f5a03bc11719e101ce02f8c7b0066012c690805f18f60004035811519e2000c6558d290036338c05681470e36349a025c05f023231ea020c00d04ea2d2c034401b8006006c695815f008204546b3810e8083349c694805f18f6006c695843b1e4234840018cab08ea009c0208cc719e2158c81d4041803634ac0af843b000202f46c18acf04da0c240d2401d8ede1e4c55b401b9a4e017c63d8d2907aa000c655855d0036024c678814d00e602740b887290e4a1cb477787a70eb2439c663815b017a0104690840d00961f2c00e8001011201dc1f74041813a15740a681710e5a1d6439487a70e4a0f5400083b50f960074020807a8127017c63d83d51a4e006c0148d290aba10a40018cab0002045458483f7081a34840138475076a024c22887931e1e3bbc3b787a71b4e439c1ae836109d6348c6638335009e10e42bb84c304de43aa049cd2700be31ec08a809f01cd006e6018099003501de2e1820100522c3c00c81e5039e05dc65e8d1b038e1cd405440738abe000c655833506820d1c6908d2308ea0eac24c807680bf000c655800719e101560018cab000f0484003402f887e0d1c1fa85c3099a0fdc0018cab0e0e)) (q (ReplayFast.packedGroup 6 0x2b4204bc0510ae216cc2d8809500f2006c28380970d0e18e46108d870132168c7a740998ea221fa04bc0950b6216cc283809700a237cc2674097812e09ec04a85b10b66141c03c86f10b36442a04bc0950b6216cc28380790de2180c5a490450de2168c2cd910b012e340c6588ce9114a045c4124097852218e204ac0510119024e43d83db10e5023e2ba900f0ae101ee2d9805d00a201dc00d807b011b14cc816407b80e206642b884d1111e25c4222887f113a0d545634007825e001c00040798b66006c30186c30e0a11ba028c199003601ec02886030d861aac03c85c70c8d01e6768864680a301ec03c801b00ee024c0288a1d0a9a152c30186c30b622ec4037808f012a1c0c20f85a30b3622240468bb30b9e251453182ef1b4502562d9870480a3180c00d85b30efa06842a580770036024c36186030c8e16c45d8806f0b6615342cd85a30c52089c20f9105057e2cfc0468b29025e251402881451e5212ac6fd81fb04ee1b82049c54b0a9a006c30181030efa16c42a5854d02062ec403b86030d86022483482230c8d01e603c8e8d00f201dc04b854b0a9a040c047809300f616c42d9805d16ca025400d841f0c56156c04c874b1d0e00546fd8bcf021a09ec63688fe8133183c00085a91b0e340c6c28db9112602745b28c8307f6297447f861702d23daa04bc6c30b662e6404a8079011e024c2d88a39151e0e4476185330ad629fc26a8d88812b01e4047809300f616c436185b3012e2e6404a856b1d85025604a8a38812f153430186c30b663a3415d82650d0e025c2b584af1e0a0c441584097936a399204ac70504bd024e2d980770036107c30186c30d4a010c0b280710621023e2d980770036107c047825d0e0a0c2a047c199003601c4500812f1b16166c046c37f0ab101e6361860f0c06191a03bc5b1176214d400d819900ed006e3618573033a16cc02380790c0616c42d9801b0d462d240cc8071118e41cc028893f11ee41d43ff866f143614c42fb871880a3286449e88f513c2014411b8adf0e99006e2d885b3003602348078ad2811b1b0c4bf80790d86180c323853300f216cc361801b0b0637441d186db0eba15c41c181ed0ab2057c55581991fd60ca203cc6c30b0618fc251801b0b6601c42d886030d46277c67f81d50d76094c29985071de5006e2d9807903321f54301858302fe1a8c1bf8195033a16c4038818f0b46236c046830d008e0aec00d888b0f02022a046c30d008e238c000808b114a1e02045d1fd183901e603c807b8b6601c203cc267032a1a8c2c180ef06fe180c5a4896920e616cc03d80791fd6022c16c40798b6601ec351858306fe067430186c30d7614cc5a480790ae1022e2d986a321ae14fc5da81a10ae2168c2d986030d86173432388e3186e22940008bcf131101ee35182670b060dfc03886030d861aec2d8864311d501e684188e31acd01de30285a30fe636aa03aca13153205ac48d407380e214cc27c8e71163901ae0b68a85013e0c8202fc41f20650166210806920ae164202bc1a9000101561748b2b237d012e57984c4807f0c6411040358d7a3a8a017cf3d0b9d00a661581b71aad00968268c2a8047184411f863480433c6c397401f92c625842f88a92803b218c1584007979e06a44cc40058352267a001c15f0cd20062000ccf1000200140a68d2700aa02742b08c7b0046348401283f7162204540b88729003a00146938561013a015463d80231a42000401283f71622045401a806d0042001c692800319560cfc045838508e214ec09e8029198e42c400f8920805302f40c94025800a349c2b0809d000e3494217814d000632ac014807b1e22204c7b587251dde045408b8125024605d4671801d00aa31ec0118d21006a349c04e80071a4a0014217814d000632ac5a6833f208a331c05589bd21ce009424b8d291a5a2c4c317862d010a34746f8810f1f56212a014c05518f6008c6908021000a349c2b0809d000e3494217814d005e00744058d2d0412083c68e8d1b00523eac315811508aa1ddc0b8401d8042015463d8d23003a3c4c3bd401d800e349419d8f4b1e1e349c04e800319563e9400e9127180500be02a8c7b0046348401a80051a4e158404e814d000e349400087290f2605c40ba8e05022a08d403481f71a3900960018cab0156008c6908021004a0012014c20100aa31ec0118d21006a00045a78215041e347c68d8e5303e61054209832704b1009680d8f81092e429c69140238042015463d80051a4e15840038d25004a2482010c0051a4e158404e80071a4a10bc0018cab074e008469180231a42009c19c83f9004a11446018793078e1dbc8448d2880470554010c3a700aa31ec0028d270ac202740a680071a4a000419d80211a420f2c69484991f4a1de4787872b0f2600bc46c4021800e349419d80051a4e158404e842f07f200942288c030f2600747878fa4803b00140018499011a128402c8d28800b001c6928005084a349a002c0231a520014696801d110e300c02a807718f500760028d2d003a347c0a580231a5234ac0018cab00020084601801f012a3ff401f86eb041a1cac803805700f100860018cab1a5600146968001003a347c014804b041a401c0af8ce3022e02b40b18cc70296008c6948d2700aa158c38d8c7b012e34840108d22809734ac0028d2d0886) (q (ReplayFast.packedGroup 6 0x49417287ce824b043c48785f30a52279a08ec10f11a617cc29889e6821f25b45488a09122605ac11b8fa7149e167a075c3050655037e352884880f716f4025c19102da0d9484f8b510d6e1ae440b8465239a465c1ba835300962ae40018ff100f6163434182bb01d60934323860f1e4e2c444c581bd01be3fec08c80d50f6a22ea075c16d06ca0dd40258465239a01ec2c686830b71037e0f88f03066101ee0018ff1032205b41b2909f102e465c2778ab908ca25bc84691cd06ee00641ba835302e207c40fa81d501d60aec18686830b6e44441e08169028e037c03d892500aa33e4637812480f701ec3e38745021e06a408e8e2d0511043e46a88611c3103ae277816d06ea04e40ba84ef027205c40ea819102da0d9484f919708ca47341bb801906ea0d4c001860f0ba6444433a83c101d6043c06380df02ee03544ea868f0ff61d144d58261051905de550857d0b2e1f1c3b885ad035226c2075c0eb070e031a0b8c19102da0d9484f8b510d72205c232896f06ee006427791971572000c0af8171057605dc2e8817b010601f4042898b18ed05ee32d8b231606457477b9101098a476c1cc8eff20d105de0b6837502eb40742dc417196a21ae41b28ab902be13bc1e08f590c9603ac89a8ef70bb905b627780031cae3fd463a86b702e205b415d885f072e0f4c74182c50b9105c67fa8c750d6e13bc13e885f230e19120b6c27d09ed02fe00b80be82d3381c8d08668817f18042c581d302bd012e27780030d4a1a8c55c86b31fea2a6c0218a3b0cb21194332866122223a1c08f400388ca1a1c0018265033202fc55c84ef00960d940b4866122220fcc02186871cf2278c01d868701da058c14a82a882d3000c1328199017e012c34384651171012e277868708ca395c7fa86b30b1a0e5c0258e251d060f4a05fc199017e16f20b2c27d0925058e0b1834114c9058e0e28e9d008501160e28e75008902fe132800308ca13c40b180bf06f60db41ba81650d5e19840c58a9b0086245414a8e6a82cb02fc0b182650b3a3c0205fc16504ca259c278846521aa1a1c42e80be82cb058c13280030d0e119435988b882c713c485486b71cb9057e2ed918d0bbd056e19381b280071804351868708ca09940cb82a30b16160c2c4815f1d6244540ad88d101da10dc0018fb902c60ac477b85dd22f22cda0b1ce9301ca17720afc6a308ca0a8c2c488b482b71a8c23282a30b12160c13281970c021a1c88a815b01da40c42ca84ef073e22bc04291791d262cdc158415b88ca09940cb868711a1055e1e580ed0d0e0f0488b4155883607aa0a6c601195d052e0c1818120be38d20a4c3c91f4104e615c8138828f2c0c62c84c6828b168c6f14139856e015e02b885282670e841d18017036904a628f9109151617ac3f482e5024f243c2a1890a824b244411f88ec8237208c40f811b1065048e70a918b111104862f080cc823f11945d2411b847e1d1a08cc82f107e214207cc81d107605ac42240f78be60d6a011c5e5004503be0a786d081cf197423280e38dba1a82070c9670d6e062a06ec4e318cd033615a8584818701c42da82aa817f119470b8568817b0bdc77640a98a6202a205cc52115d502c626886e0815f11ac05c40ab8bde28ca054c5f7181d02962c483948147160451440a18bf6063a04ec6c30139027e13386bd013b13b430e824681371a3c3fe88030e7a1b7c3db85491bd102661bd85391b9a346204ac08707d9024e1b78ab909f2251c2eb8ef31d15015e7f8805680f715ec2cb4079856a1a141328937038a378a037c7011fad014602884fd1181014602888bf00de0c3a03bc2bb23a501be03784d11cc21ff43d789c909de40d41ea8dc7114d01be27c88b080a313e445884d11cc21ff43e480511bfe22da028c4d11cc2200c36f87fd0e7a01442fe8375219e066441b884d0be228cc172823903de224402686cc80a313bc45384d10cf21a3440186df00de01442688891023e22f4387836f0e72182c426406f8cf21a3440186df0c66014630888bc803714a411e400780ee023c00d80790b6602540038051033223f487288f080a301c40cc88ee800f024c047807700f202542d9801b0d8601c40cc80991186001c35385e8800f1b0c00d80770b66025403c859b011e024c04c8071025e0994301819900de06540ce8007071a014403d809b20622a5406e811115ad026e03b801b00f216cc0388199011e1b0c049809911861fb403d866f000e19dc73087fd193e0e448c785eb128502660388603033219bc782851d1cc21ff48568097a3e21cda049c0790b4616cc26e408f8b622ec203dc0950b622ec448485b1176201dc03c80950b6601ec3d088051d0a398203dc07b12020d5447b407b9d0a3e4a03cc5b100f5001e04b80930b66001c00a839f00e218f2003c0970d8601442d980930b62023c5cb807900ee3a347ae8ef90ae2006c3018071033201bc50085a30b9a399413b80068127024c3018f78812716cc5cb809500f2014403b801b0d8618ac2ad863f101638cc0bd8f290aea15c477c8497096212cc008834b08d61acc3369149013609dc000809d0132024c0db8aa8813b30545eb8bf717ca2ff410291228133027c67d809d036e0264699409d8132358204dc09b013a10a404fcd6b188606dc69d409d84ee364204dc425085e1ab204cd17d076e) (ReplayFast.packedGroup 6 0x7e00f84e10ca9042e292873681f304fc784814281df0dbc20c40c5846e41d4060880711be05c44d440c18d263eb483a40b3899e140a051c22320ce4752048c5b70015023600584ad0bf61a8c0058b49009d01e623383d6808f24c42fb85f114c101163048dbe8017002c440403999ca350c1618d48801701e400582b5008e063c03c400b80f20ad402280390cc61acc00581650a15002e0228079056a00e435980a300162eac5d083a9177100e601c8045001629e436d403980f20ad4022800b04ca142428580031e0201c4284850b050a29e43a0859b007101e6022800b00a729e44524047800e16fa022c9cb0b4616f415a86bd00f2062c2c2403980ea03e409289248017002c023804500720cfc7ef826500e22024043894b233501160058039067e3f7c1328071008a014c07680c11f8a1c1c336894b0085014e49b833f1fbe023425d82a309661a8c0b1404580164314005804701da198419f8fdf0089011e0058185002624dc19f8fdf04ca011c029808d097612cc0b1866c811b3f1404280f280a70cfc1cf801300720cfc7ef826500e210e44a58043048a0ac2023c33f073e0204042843902ba32bc2ff8818807300e4023858b10120764135404780720cfc7ef804722a618948a9800d067e160c8bc88ae80731a9419f8fdf04ca00e402980470d8238bc06281090cda16745b3405380720cfc0c283a1212e18ea01cc33f0d4a3f7c132805305b200e413f81990322085c06288b88073099416c833f007202dc6424053867e3f7c13281d1008e014c35281991171014e3528147033209c2023c6a5008b09945d1400b84ca014c00b8011068e0d2c005804315e62a5434283a3010e020404280451652011c41081dc808f2ca4596815d1f850116029834b0022099400b83470016010c54a83a3010a0204043804503b605340f1404580a600541a5801104ca005c1a3800b00862a541d1808501e6021c0d781a5010206842118e3315e61a14038828102fa16f4003805d0332142426c827d0216280403481e90d2a1f0419681510122082c8d6400b80a60d2c1a38011002e09940388047001601145798a950d0a38cc1d1894b1ace05f42de8199168e01743ad400b86920d1c19a8011002a005c132829705260a5457988d10d4a1ba428885c51d5a3d744318f0307ba1b4c367814f016605e413e86d10a1a2aac01385531dc21c0400581171d65014e53c805301020e7a029c1930306062415a826500a60c2421f85bf01de141c046850881df1a948de859b0b79014e0c980710312252c0c182950526099402985cd0739014e1c680710daa144402986d3031a3ca407783dc8327062403881930d4a218c0d086fd0dd20ed437f41938306062414a8fdf074230441d0846d1cca060c0c7c2b50b7906261d08fdf04ca063c25984a705622e5c1cf8043010e06220c7c183056a16f44da8dee831b1a943fc83ad0da1060e53c81c5031a063c0c185bc831f3f7c13286bd1cba0e8425984a7044906360e285bb0307066c1d0417d8d0a16fa0bdc30d21ae00ba0bbc3e710b1048e0918b2882e305ac7744147832e373208ec2391f5e337207bcd531a9a120c6a740dd8b7216fc2d183d281ab000c06640bf8c121a8c5d8898280f7163c345804f095a0c0c03b80dd0a7603dc2f980d500f602fc23b83531102051c29484e50892047473041478b1e01dc34584ad01aa0374027830300f602fc23b80f70be60d4c4d08dfc81ab03dc2f9812500ee035449c83571f3d035607b812501aa013c25680dd00ee163c3458171028e37da0b8c04f127e14a42f9853b06ae1124347811d8ffa1e1c205804d1c8503de0928303129e013c06e8077060612b406a858f0d1601ec05f8477229a206408e80f71101047687d81d50c02417417c87dd0bb903de02784ad0606037405f853b0b1e1a2c03d807701ee142486a40f7809e1a2c03b80dd01aa0c0c2c7807b095a02fc23b80f709ca20648a68601194a0c642ec85df0c1e06f429589e5138632844c840bf88d2119c05f831f003103de06e83030b1e1a2c03d89a10d1e200c3c58a490b5e264a06ec30301ee294418180f714e201dc50a879d0be6037444040f781ee164c03b8303143603dc270852706b239843298dde81ef047418184ad009e035409280f7131e1b8c0bd40f781ee01dc44040f78be613941ab90031cc101de07b817d00ee0c0c06a89ed01aa05c44fc407781aa05dc07b8303009e1a2c4f2807713f6164c4f7417d82fa013a07bc04f01ee05f606a868b00ed05c633c843109ae2d0207bc17701ee1e7418181250cde37dc34787fd0f3606342b2894f02e21fa44cd8a4714963d0c22e8fe282e30c0c256804f01aa05c20bdc94102da270207bc303095a013c06a812505b637dc34787fd02f603dc0c1417b85b605c44a7417782ee05ec0be818f1352164c4cf418f8be60354256804f024a19ec34787fd031e0b6c1ad8183830625720c7c67b0f3a06362f98eaa830705b44e6417da32e013a0bdc1770be6013c08e8c5b06a63e7a08ec17701aa0474501417781aa0c0c4f680d5095a0c0c0278125129e266c83a87fb0e8a40f40b8417584ce2dc20b8c9c702db099c421416984520a3a0a3d197063a0a1415d8ca706d20df474b8e8e824b17d483b411d8b2627e2031c53d0bfe46cc210806301fd043e08785f3023a)))) (q (q (ReplayFast.packedGroup 6 0x1e6c03a8f93011a02744fc408d8066086403a835320ea1ff43cd8f93011a0f5410f86a3135a007453888050f5629ac5988908811b1a8c4d68033003a29c483a87fd0f5e371c535407781b2223203ac125109901be3fe907480cf0074019405d89e60f4a02cc53b003a326c06880170b160172027c6db07a62202022c8570067002c029401d806616dc27e8139008a13fc00e836f15722ddc06c8efb08ce116c2da8059009e178c30590ed0a3e3b04033867123e2379c1ea80bd058e3a2c0774067924a19fc67e40598192019c02c812710d21d4c2a191410ce217b409589d080b30c34580805880cf0c341758ec100b345046884045806613f429c8ab91a1e153a019c01d00ea230403b806700660dbc29c8ab91bee0114037871f23ae016434687fd0f5e0234305841707aa3714544408d9bee1c7c34687fd23ae19bc466816f0e6d01be03a8ab90a9e23040338033003a0dbc29c86091246066434484d1032a067404c8dcd1dca16440f0834f04f604a41e887010cd901162d986fb01fa2ae403a854f003a230403b80670a72011402c806e80eb01d435a894680eb0dbc75d866309f22674033801d05da19240494067803a26fc42b853906de0364249845b092a134400e8ab900b2230403b86910ffa1ebc54890e91ba501660fc807710d100ce019805901b20dbc14c8e630a7200742498db70cce11a403a8ee50842019c0f583e5025a05341798abb0fb901d614c817280b300cc00e89be80670dbc01984f90c32024c4ce860b009d00ce00e80330c12230403b88b6809f036c29c909f00aa1fc402c4033918214e40198f04808b013c4274033803a01dc55c8033206a42741ea85b3009e24944d387bd134500ce00e8077006622dc1b786a5003a2ae447c86892242099c78a859080671b2400e807706de2ae402a803302ee067404c403380aa14e48eb88690e3e1a443fe87af04ce1f4419282d7042603ec249845b0a3100c60cc80d4803b007430586cd01fa0dbc55c8539049613e427e8065009a093c6c780d3033216e401886a301fe140465e40318a9e16e429c8d8f09a2093c1ea8bd300621c047eb803300ea09f468540338a72153c3808fd720ea19dc3fe88050f5e1eac019902b121a21bc6e28567150500ce49291d70ace371454040318a72363c06481f910d2049c83a85250ffa1f243908b890d520274098401d8a720074050808d00621bec81a83f50b6602040428e97006601a40f580d910f900c6046801d0a7200c40228c9107ea0204019885700d100c601885b8811b01444ce40318b6a2ae4066401d8bfe1b3407e801d018a02a488a85ff0d9a03f400e80c5015214e435180310162239c2ed84a3017602d40ad808c816317fc36680fd003a03141b78539082e0f9c05840c586de14e42ff841707ce2ae45bb8efb0cce0d0c8f98ba8815300741b785390bfe105c36680a91f2a00c406280d311cd03161f3836f1f2a14e4058c6a301a637bc28085b8815300741b785390bfe105c1f386cd01fa2ae43338ba9016200743338ba90a721a8c30c83bd0a021b2200ec36f0a7217fc062849308d2445400e817303020a82046cfc10b71007629c836f092617fc20b86cd07ce02a455c801d00663b9200ec65d001e07640c3806900fa023400e40c586de14e42ff841707ce060484f40b1a3e60d0a054c66b04de00c47ca40a19b96024a046d02f01e611a4249407b8cce3bc202ec18102bd014e03d815103321a2c02e88d70b4628bc046807111020aec029408d8b461a8c4408afd05ce02845cb839b04ce2d1c2e6863f16b609f477e80b11c8101ae8f8814e80bb28bc054808d00f641d43fe879b000e1a2c02e862b1102314403540a9811a01ec003868b00ba02a2046c0c500e222040c789f909c61a343fe879b011a01ec0cc8151033a0a6c44084e31ee90236038818f110201ec0cc89f909c61a343fe87870d1628bc02e80070119026e521809b12810316345863880d71e74440814700e201ec0cc91f10fd205442e1858f0152031433b868f100e1d9c40287ab10061cc448f88d312ca17e46e090230d6201ac6f2823102b102a6038807b033247c4062895c811b27b44fc893311e6280c1aa8449015101ee34588b700f602342e04193847622020c7c67b130d06364528880812b160c2fe815f01e2383404a885a831309347aa82a703aa072459491b7026e099c18041858016101a0c1ca0b09462034594417d84da0c2416a82d703ae041c0444179957607320b8c44b110105ae1ac888082171a8c0c88a9481832d8413f40938126186204ec2b317b6066415585b880ab004c0ec827320be0532027c281009e2824140804f23de244c0858055018225b202aca590a620a040b88281025e19ec02a8ff10ec21b8c0d4800102d6275413b809d152105c60978a9f1cf61d7c0bc410b8502013c8f7812f0cf6042c0b88a9f0d1e201c3b3817980aa3df20b8c10b0502013c48991ef0cf604bc35180550ec226b482a410b8502013c48991ef0cf625b40858cdd100e1d9c3718fa713aa05ac86f8a90821719bc54f85f10d1e042c3fe416587aa0bf20b1c6a5000e2d2444c415d876a2202030c7ad0e6d016e02d8061207209b41848b4b17de042418c415180e2002c097414f8e1e15244f8414d84e63dc20a3c4e3238d050e05c8dc514cd045e22690991aa1) (ReplayFast.packedGroup 6 0x257452387a914f900ee00382bd022a3e4c83a87fd0f5e2c6c05c8153015a041438e870b004e001c08a80ca80230024019801f0d16001c0cc8bb10b0617f435190bd0f3e277c3d991e503860f5459c84cd01ba134483a87fd0f361ebc0088d151b5e2c6a008c0090066007c00381990d162ec412a864d217a160c2fe89df0d46070c59c87b3045a41d4401873103720fb43c284cd002a00440218004803f1a2c2dc804d003e001c004805300b617ec74b80f116521efc29f90d70452088401f84850b1600ec031405b801217ec00386a3170a2a1c74b911901e2099c8db815f05b2199c32d81371f52029c4bd8fc080a70134003800900a62a1c078826716520b6419181351acd014e026800701e2007c2e7404d803e001c00481bf031205b200fc0090d16007c2fd85b8803f00cc003800900ea41d43fe87af009a007c34580f10b71007e00482a704da0b54174801e809b09b415381d500b62d2c8479063039203ec084804d0206186c5f789290bba199c06b8164809b012489f851706320904242401fa0ea201c3b3807505962822003c009003e067402f819500660134220819900d62324037800700a617f42c180730cee47c4755406b80fa014c0038009003e17f42c18199032a0134039907510061b7c3fe873d00d501f600388be80f3020c59b876a80e70a9c15986c7050e0c14197404d8012014c003801f0bfa160c0ca8199009a0a9c159828713be03aa026c01f0332017c03791f1009901be003801f00be0664023401f837e001e05480090bf6017c0298033000e450c2d991191f86067c2c5815e800f001c02f80330b66007a003c0090bf6017c0198075000e2b4c28e826902c623343d6906a80bf017c03a806f033222da037c68b0b7200242ff86a300de0bb48f8907510061b7c3fe873d109a053c45f406f801200cc00e805320ea1ff43d787ff0d4619bc3ce806f0b0621641bf83d500e601e46268753028501e64b28ab312bd01ce56e890e80df01d43378a9f12da31344894043832a0d9c00c82670b0617f435180731b9a10d403c80430d1215546b38307014101a60d48faf20e9014e04e81990066014c46988df035204742d9891880a702740cc80090066014c48f907505ca1ff4401873d0dbe053c2d989ae80a702740cc8033109a06a408e85b3117d010e13e827716ba36f200fc075021e2962004c01f013a0114004851f008602a433b801f013a00cc00e806e8087014c17f804280a702740cc809d003e011404e801f00a6007433b800900d24234037c5b312920b7c7554069813a007c0298375033a06541338dcd0eb6443200fc069003e002404e81990cee024c037897300fa25d2037c6770f3a01bc4eb82dd14b63aaa037c6770f3a17ac03e906b05ba2762034c09d0332007c004879d03d601bc83a87fd0ffe01a404b809911c9025e0f590750ffa19bc04b80b080d31e7433780688163246454b897912e902664b9866f189a245a04bc67700fb01f441e406f803e024c04e400d8026003400a85aa803f002402f90750ffa1e74021809d0cde0664159911501920bfc00f80cf00de1cdc04b868b10820b7414540978c3e41d43fe879b0d16345425a8d9917163994282406f8332296a00fc043013a0bfc88a80c90332002402f90750ffa1e6c3ce866f05be1cdc00f8d150ca9017e04c809c808702742d0809d0086026404e805f0a3a06644a4906b013a06640048d7503d647c202fc51d033200cc83a87fd0cde14f42d98a5b012d010e04e8199006641d43fe868b001219bc021805f003a16cc3ce86c91e0a230c034ca5b0e6d017e021809d0332002404c868b0d92252478288c3009b42348354043813a0024022879d033207ac83a87fd0cde35d439b808f14b5002604e80070012182429a80a914b6017c01983711c023244731804d00d21f8c83a80430ffa1cf477380bb142101a629a90f72066143c741833280bf02a4004809d00d2019c02f4069a3e200cc0ce806880bf027400380a900de296c0588ca912ba29ec02f8a7c8163234c48b891900bf08e47cb404392e63e5c4ba4009813a066404e8007008641d400487fd12e6253c4ba87d906f1010e0588537013a04bc363912f00be02d42d087890d76010c1858e7f00d902d63638b0f161609f48c340098162027400380b505ba0b840048a110f622762004c0b505c20274058907510061cc411c81bb001202ec2d090f681773e5c50740b5813a02c4855906b008a422a058d0ab01623d4483540b1813a001c33b884d05ca245c48c807d8c2220c2034c6c70c1214d41b88e0100d215d403e86f3083902a60cc809c8147007402940a189de131a04ec075116d02662d98032812716cc0294075938a01d4448408d8a723b9203dc011002e0d1c1a7804f152a141203ad0750ffa1f247ad88bd00f60234019821900ea1a8c4d6801d0d16141412b80930c1602640fa85d70832028c3234099915607fc1e940938c1603a40f888ab07a501ee0198219011a01d45e98303012600742a28191055a1a1c35189ad032e09f403d801901da10dc7dc8100812701d40198303043202345e982650c16105c20c80651e4a1adc34386a3135a182c08586470cce162c18c80e501da32e4080408d806601d4181808d06c60dcc0ab8c84811b00cc3518219135a007438a803306a6007418190750ffa)) (q (ReplayFast.packedGroup 6 0x2406980db1c9e3f0c0098111061a00b2004c0050d6e0304003c0050d6e000c00480071cba03d2003c00902ce001409c80310b6e00cc12a80090792001c34c87e3004212440158ed7000a14cc00180810aa214ec29c86b70272397413c80d321ae234408682d707e20042010c0050a7604e401991f1006216dc3f185390b6a0f7c0048b09007a1adc28e84811b9e39747f88021023100ce0038d7d0089002613e8005027214ec00180071e5e1adc0188039074a02142db85390922199c35c80331b9e145c0438ae5099a11a472e8c87002a0c4c3f18b01001100e60278007800a1a6429d80310b6e16d4359847f000e38ea018c039000a00c429985390d6e16c409c80030d4219743428a790086011402782550266045a018c00500861adc01c86a10cba1244001803102721ae42dd8efd0eaa013a021c00500061b74002848b0d6e0302018c0050d6e010c24580310181010e00286b701ce0112018c0050d32010a003c199000a00c4022853907be000c0c291cd000a000c299854f008a04e428e86b306a6011c00386991171011e0028139061a21545808e191a1a22a2022c005091a1adc5bd874909223cc402286a1000a1a147f880030a9e079489e8047009e2c2400281390fe9011e0028139099a05240008891179e101479281f521ae022c5948b00808b09f42484043800a000c35b80e2808300140c281c5033246442dd403980060612016c2550fc600e4432400783aa18042768b2d234601fc5d9822920d207242ee83e7000d005613387c300261b04086400380060012009c0130295000e020868309e204e400184650086036c08f8015003a012c0168814802b13c400186830086047c2328045067e00544044045808642a435b827d0315010e020868309e2259c0708b5b1ea61acc38989670d6613c45ad80410d0611940258e3a808313c402085a316b50106748868309e204e4001846501b6034c08f802d0b0e092200ac0851d5234ba001c003000a16d400540038d0e000c23282650082036c40a827d002a0712020c687000611940058b5118ea1acc71d403f896e1294027403b82e218da019c08501021852016c6a320ca037a014c3b91101009e2278880804b0eec440401f89be220200ac6590029006e16d8746803316d40024015805a0aa2008c30d00120bac7258543106900266ac8ce70a26356a003c05500ca103400c808d016e0102002c8c10152006c012801100ea001400a800700121a8c54f89ab13aa17ec37182dd141241d436287730ffa2bd400f401b80360096002807512d9006e11c8005002a01d403489aa800b0054008800700121a2c5d8885b07aa006c29e80a303c241d43fe87af032a40dc09e80fb163600144ae8a7d023a267a00dc007008a009c0038009004a193483a88030dbe004400d82dd13a600a405589c68053001c00882dd0d162ec44ec401b8d16001c5d88975000e0024012864d0d1641d418b8115129e2594420801a804f001c00480250c9a1e743458007176219dc0238eaa804b009c00380250a6e002404785830bfa00440ce8195050e01fc041806d01f1009e0048015000e004434581e12329009600480070d1602fc003808f0cee0044022879d008e35d47554015800e0054047809c803f01d433791cb00c1005634585b90012004400a81e1000e216c1ea85fd0b0606ac00f90750ffa1ebc3518265033a06548958def206e0a1c14e82b300f23e1c06380fb1636227a00ac0110012216c2fe85830356007c00386a30d16067404a8017002a0d04143826500fe020c7418113004a193403d402580fe01b4041826500f2069413e813a803f019c003868b003e2ec429d801100ed007e34585b9008a001a008c007001200cc00f85fd004e14dc326819d032a00440bb83710952398c81b817d0381004600f8033000e009c0ca853700220bec1b34011800e007c00480330d1606645d88027008a099c32685830bfa1a8c33790750ffa200c3ff87af0e6200ec04087b307aa004407d8627099a2c6c33a8875105627e40dd809b007a148c775805d0a360b8445140118012007c2fe85830d16001c0cc8bb1007602043d983d5004e00cc8ed81950a6e00440bf813d027e09f481b8b0f000200a405280dd004a16a426881b701ed00ee00f80070332009c29b819d00da04fc004868b000e007c0cc8bb10066009c29b819d00da05046f7818303ae17f4052864d20ea1ff43cd8045032a160c0bf86a3020e2e5404483e90a8e0d4426490291f0e0aec0008d67179e03244418d150009009e0048033003e1a2c0038bb10bfa009c58f83710952398c0bc86c8804f1a2c0038009003e06645d880270bfa00cc26880590076138400485830d461a2c4208715152e08e41bf8069237500ee34580070012007c0cc8bb1004e17f401984d100b241d440186df14e2210453e80ab148d009e34580070012007c0cc8bb11cc21ff43cd80271a2a01143ce895d14fa08e4034867714de0b844cf82a713f1009e064803f003e06743458007001206645d88e610ffa1e6c00885fd0066160c0bf83a70b8601d401d8f9307aa0d4c0138859168e1ecc8ed842300da1e0c1fe83f918fe31f464a81b71c521eea01fc0070086042434580070012007c0cc8bb1006601146f78a7102ee00fa021c01f0d16001c0cc8bb1027a14f429d8a71007f) (q (ReplayFast.packedGroup 5 0x40068033002e0074007802d006a17cc2cc4003917e00040068041000a00bc00a8a79116e05ac61680091b4200940018010806b000c0c9402980523e22019c003007d00c60148dea805f000c1c0402d8006291a00ec003133d005e0018a768027000c53e400f80062732003c89f000700340048007005e00b424784690cce00a424a892706ca0ddc010801d0032000c7828c851b9a004c71a860d001e041c00b4003801a00c401980031e8900ce0178031007601040288d0c806322c40148533006615e2004c035001100560068014802f011401c8b1902d1003e00b800f006100a601e8008802300340008015002201046cf4011801a000401d80111b5200a46184011807e05ac021400b80160042002c5b10009012e005811a8093002c0b640478d7e0012022c00b0a7d010e00591be8083002c580403f8016466201ec69d000900ee005830c8073002c1894037801621c201ac69f000900ce27d8004806304b40aa402f80060614004402d84fa0022015c5ef0075003600282b50011002e00282b900130014004812100ad002600280570012024400585b5001a22fc43888b70fd622f2006c00500ae002c00684f721ea00dc35786b50122099418c8a950ade06ac0c082af13d20122010c5b700090056038800106190046438823f117d002606180048003001453c80010d3e359c34d86a50022194400a802121a6001400086a504ce1a7c6b3869700121a6c2dd8f6112fe44640f5818d1d8e0e82010c037026a14dc71a85cb0a05005600280010d3e359c00880cf0ca2002c038826702c21a5c34d86a50cda385c656859b1c9e2bcc2dd90a30c42190c0594011800a099c000869f1ace00dc34b869b0d4a01c400580110b7600543368815013e428c722848723850056333847d2291004600282670d3e359c01b86970d361a942d0859b1e0a19b423d91488003099c038800b02c2001400886a504ce00040c28699015e000c53c8145009e00542368def0b7500560578c108023001435282670002061434c80af000629e4697846d0022008435c86070bf6005401f84f503d5008600280010d32061400186a504ce02bc008869d14f2013c038800b073e3ca4040802f0c8d004613386a5028900060028a790d4a359c01580010b761af401a8011000e28d40208ca6802311e431d8c5f0f2d0006015801100e2002c0ba800114f229a401081b7183e057484c402b800a29e4038800b02ea16c40cc85a304aa1f8c5348021982a00a46a5401180e2002c0bd8122801312240a24007800a1adc00386a10cba197c0048045091609fa004c0050d6e001c3508685027214ec01885b70b6a) (ReplayFast.packedGroup 3 0x2000c45b40018002001401b8007001a214c399884c800f002401b823f0bda001c338800d10a620dc011801b0a5e0b8c45e886515462caa004c0090c56003401b885300161ccc011801b109a22f4024886480130004002c021117d000e00c8001801a0004020803700022194001823f05b63df43b186df00562244001862b0b76000443282db000e19cc00a8a7907b20034014804b0a5e31cc00288b1008e2132002c0070a5e000c000886505b63df43b287ab003e009c7b14003806e000c45f8001001a01043028015000229e400683d90062219441b82c910a5000e0018013000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35579 : (runProg 6 (evenMask 217) (s35579,get4 s35579 0) p35579).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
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
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h12 h28 h63 h64 h76 h80 h82 h84 h90 h94 h104 h109 h115 h116 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4045 u12 12) u63 63) u76 76) u127 127)
  have u67 := (R (R (R (R Z4046 u12 12) u63 63) u76 76) u127 127)
  have u5 := (R (R (R (R Z4047 u12 12) u63 63) u76 76) u127 127)
  have u69 := (R (R (R (R Z4048 u12 12) u63 63) u76 76) u127 127)
  have u20 := (R (R (R (R (R Z4767 u12 12) u63 63) u76 76) u84 84) u127 127)
  have u45 := (R (R (R (R (R Z4882 u12 12) u63 63) u76 76) u109 109) u127 127)
  have u51 := (R (R (R (R (R Z4897 u12 12) u63 63) u76 76) u115 115) u127 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u62 (R u57 (R u45 Z3130 45) 57) 62)
  have good : Claims4 f s35579 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3861,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1129,Z5636,Z1129,Z1129⟩,⟨Z1936,Z6806,Z1936,Z1936⟩,(R u126 Z2807 126)⟩,⟨⟨(R u71 Z322 71),(R (R (R (R Z4848 u12 12) u63 63) u76 76) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1341,Z5796,Z1341,Z1341⟩,⟨Z2169,(R Z6993 u28 28),Z2169,Z2169⟩,(R u57 Z3034 57)⟩,⟨⟨(R u45 Z615 45),(R (R Z5011 u63 63) u127 127),(R u45 Z615 45),(R u45 Z615 45)⟩,⟨Z1581,Z6160,Z1581,Z1581⟩,⟨Z2289,(R (R Z7445 u28 28) u80 80),Z2289,Z2289⟩,Z3386⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R (R Z5430 u63 63) u127 127),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1759,(R Z6544 u28 28),Z1759,Z1759⟩,⟨(R u57 (R u51 Z2518 51) 57),(R Z7744 u28 28),(R u57 (R u51 Z2518 51) 57),(R u57 (R u51 Z2518 51) 57)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4737 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1169 71),Z5668,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z1976 u104 104),(R Z6841 u28 28),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R (R Z2873 u115 115) u127 127)⟩,⟨⟨(R u71 Z361 71),(R (R Z4869 u12 12) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1384,(R (R Z5862 u63 63) u127 127),Z1384,Z1384⟩,⟨Z2207,Z7064,Z2207,Z2207⟩,(R Z3120 u122 122)⟩,⟨⟨Z663,Z5222,Z663,Z663⟩,⟨(R (R Z1632 u28 28) u64 64),Z6248,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u62 (R u45 Z2354 45) 62),(R Z7589 u28 28),(R u62 (R u45 Z2354 45) 62),(R u62 (R u45 Z2354 45) 62)⟩,Z3452⟩,⟨⟨Z917,Z5474,Z917,Z917⟩,⟨(R (R Z1815 u67 67) u115 115),Z6616,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u116 (R u82 Z2599 82) 116),Z7772,(R u116 (R u82 Z2599 82) 116),(R u116 (R u82 Z2599 82) 116)⟩,Z3713⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R (R Z4774 u12 12) u76 76),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R u20 Z1201 20),Z5713,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R u71 Z2022 71),Z6865,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2913⟩,⟨⟨(R u65 Z428 65),(R (R (R (R Z4903 u12 12) u63 63) u76 76) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1459,(R Z5992 u28 28),Z1459,Z1459⟩,⟨Z2234,(R (R Z7192 u28 28) u80 80),Z2234,Z2234⟩,(R u126 Z3303 126)⟩,⟨⟨(R Z703 u94 94),Z5258,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1692 65),(R Z6328 u80 80),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2401,(R Z7624 u104 104),Z2401,Z2401⟩,Z3534⟩,⟨⟨Z1032,Z5532,Z1032,Z1032⟩,⟨(R u116 Z1847 116),Z6708,(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u116 (R Z2718 u84 84) 116),Z3761⟩⟩,⟨⟨⟨Z290,(R (R Z4822 u12 12) u76 76),Z290,Z290⟩,⟨(R u57 Z1248 57),(R (R Z5751 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 (R u45 Z2095 45) 57),Z6895,(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,(R u121 Z2958 121)⟩,⟨⟨(R (R Z514 u3 3) u12 12),Z4966,(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨(R u62 Z1515 62),Z6060,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2254,(R Z7303 u80 80),Z2254,Z2254⟩,Z3337⟩,⟨⟨(R u71 Z748 71),Z5294,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1738,(R Z6456 u28 28),Z1738,Z1738⟩,⟨Z2463,Z7706,Z2463,Z2463⟩,Z3616⟩,⟨⟨(R Z1074 u69 69),Z5596,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R Z1894 u5 5),Z6748,(R Z1894 u5 5),(R Z1894 u5 5)⟩,Z2771,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3866,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1139 7),(R (R Z5642 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1949,Z6812,Z1949,Z1949⟩,(R u126 Z2815 126)⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z4853 u12 12) u76 76),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R Z1362 u28 28),(R (R Z5806 u63 63) u127 127),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2177,(R Z6997 u28 28),Z2177,Z2177⟩,(R (R Z3069 u115 115) u127 127)⟩,⟨⟨Z631,(R (R Z5020 u63 63) u127 127),Z631,Z631⟩,⟨Z1590,Z6184,Z1590,Z1590⟩,⟨(R Z2293 u76 76),(R (R Z7449 u28 28) u80 80),(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3413⟩,⟨⟨(R u65 Z851 65),Z5443,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1763,(R Z6560 u28 28),Z1763,Z1763⟩,⟨(R u121 Z2550 121),(R Z7750 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4741 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1175 71),Z5678,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1986 7),(R Z6845 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R Z2877 u115 115) u127 127)⟩,⟨⟨Z387,(R (R Z4883 u12 12) u76 76),Z387,Z387⟩,⟨Z1389,Z5902,Z1389,Z1389⟩,⟨Z2219,(R Z7078 u80 80),Z2219,Z2219⟩,(R u62 Z3192 62)⟩,⟨⟨Z667,Z5235,Z667,Z667⟩,⟨Z1650,Z6264,Z1650,Z1650⟩,⟨(R u62 Z2362 62),(R Z7593 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3471⟩,⟨⟨(R u51 (R u20 Z926 20) 51),(R (R Z5493 u63 63) u127 127),(R u51 (R u20 Z926 20) 51),(R u51 (R u20 Z926 20) 51)⟩,⟨Z1819,(R Z6636 u104 104),Z1819,Z1819⟩,⟨(R u51 Z2632 51),(R Z7787 u104 104),(R u51 Z2632 51),(R u51 Z2632 51)⟩,Z3729⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R (R Z4781 u12 12) u76 76),(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨Z1217,Z5718,Z1217,Z1217⟩,⟨Z2041,(R Z6875 u104 104),Z2041,Z2041⟩,(R u57 Z2935 57)⟩,⟨⟨Z440,Z4926,Z440,Z440⟩,⟨(R Z1470 u61 61),Z6008,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2238,Z7241,Z2238,Z2238⟩,(R Z3315 u127 127)⟩,⟨⟨(R u7 Z710 7),Z5264,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1700 65),Z6404,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2426 u63 63),(R Z7688 u28 28),(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3579⟩,⟨⟨(R Z1047 u5 5),Z5544,(R Z1047 u5 5),(R Z1047 u5 5)⟩,⟨(R u116 Z1854 116),Z6718,(R u116 Z1854 116),(R u116 Z1854 116)⟩,Z2735,Z3776⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z4828 u12 12) u76 76),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5759,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u121 Z2119 121),Z6900,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z2962 121)⟩,⟨⟨(R Z519 u3 3),(R (R Z4978 u63 63) u127 127),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨Z1553,Z6080,Z1553,Z1553⟩,⟨(R Z2267 u12 12),(R Z7355 u28 28),(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3353⟩,⟨⟨Z761,Z5300,Z761,Z761⟩,⟨Z1743,Z6472,Z1743,Z1743⟩,⟨(R Z2480 u64 64),Z7715,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3620⟩,⟨⟨(R Z1098 u18 18),Z5602,(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨Z1909,Z6757,Z1909,Z1909⟩,(R u62 Z2780 62),Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1146 7),(R (R Z5651 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1960,Z6818,Z1960,Z1960⟩,(R u51 Z2826 51)⟩,⟨⟨(R u7 Z337 7),(R (R (R (R Z4858 u12 12) u63 63) u76 76) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1370,(R (R Z5842 u63 63) u127 127),Z1370,Z1370⟩,⟨(R Z2186 u122 122),(R Z7022 u104 104),(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R (R Z650 u69 69) u109 109),Z5044,(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R Z1603 u127 127),Z6200,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u45 Z2308 45),(R Z7458 u80 80),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3424⟩,⟨⟨(R u90 (R u82 Z895 82) 90),Z5455,(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨(R u51 Z1773 51),Z6580,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨Z2566,(R Z7756 u28 28),Z2566,Z2566⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4747 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z1187 20),(R (R Z5697 u63 63) u127 127),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u7 Z1993 7),(R Z6851 u104 104),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2894⟩,⟨⟨(R u1 Z396 1),(R (R (R (R Z4888 u12 12) u63 63) u76 76) u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1393,Z5956,Z1393,Z1393⟩,⟨Z2223,(R Z7130 u28 28),Z2223,Z2223⟩,(R u126 Z3197 126)⟩,⟨⟨Z678,Z5245,Z678,Z678⟩,⟨(R (R Z1656 u80 80) u94 94),Z6284,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R u62 Z2368 62),Z7605,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3512⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u115 115),(R (R Z5508 u63 63) u127 127),(R (R (R Z967 u67 67) u84 84) u115 115),(R (R (R Z967 u67 67) u84 84) u115 115)⟩,⟨Z1825,(R Z6656 u104 104),Z1825,Z1825⟩,⟨(R u116 Z2703 116),Z7793,(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3737⟩⟩,⟨⟨⟨Z267,(R (R Z4807 u12 12) u76 76),Z267,Z267⟩,⟨Z1228,(R (R Z5737 u63 63) u127 127),Z1228,Z1228⟩,⟨Z2052,(R Z6886 u80 80),Z2052,Z2052⟩,(R u57 Z2941 57)⟩,⟨⟨Z473,Z4935,Z473,Z473⟩,⟨Z1487,Z6028,Z1487,Z1487⟩,⟨Z2242,Z7265,Z2242,Z2242⟩,Z3320⟩,⟨⟨(R u7 Z719 7),Z5268,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1706,Z6416,Z1706,Z1706⟩,⟨(R Z2449 u109 109),(R (R Z7692 u28 28) u104 104),(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3603⟩,⟨⟨Z1054,(R (R Z5558 u63 63) u127 127),Z1054,Z1054⟩,⟨(R u116 Z1864 116),(R Z6726 u104 104),(R u116 Z1864 116),(R u116 Z1864 116)⟩,Z2757,Z3783⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R (R (R Z4837 u12 12) u63 63) u76 76) u127 127),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u121 Z1277 121),(R (R Z5773 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2136,Z6928,Z2136,Z2136⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z4989,(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1558,Z6104,Z1558,Z1558⟩,⟨Z2271,(R (R Z7413 u28 28) u80 80),Z2271,Z2271⟩,Z3372⟩,⟨⟨(R Z780 u12 12),Z5308,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1750,(R Z6496 u28 28),Z1750,Z1750⟩,⟨(R (R Z2502 u80 80) u104 104),(R Z7724 u104 104),(R (R Z2502 u80 80) u104 104),(R (R Z2502 u80 80) u104 104)⟩,Z3641⟩,⟨⟨(R u82 Z1103 82),Z5610,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R (R Z1921 u69 69) u109 109),Z6766,(R (R Z1921 u69 69) u109 109),(R (R Z1921 u69 69) u109 109)⟩,(R u62 Z2787 62),Z3833⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3879,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u71 Z1161 71),Z5661,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z1972 u104 104),(R Z6834 u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R Z2849 u63 63)⟩,⟨⟨(R u7 Z341 7),(R (R Z4864 u12 12) u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1375,(R (R Z5852 u63 63) u127 127),Z1375,Z1375⟩,⟨Z2194,Z7031,Z2194,Z2194⟩,(R u116 Z3106 116)⟩,⟨⟨Z654,(R (R Z5055 u63 63) u127 127),Z654,Z654⟩,⟨Z1609,Z6224,Z1609,Z1609⟩,⟨(R (R u45 Z2318 45) u61 61),(R Z7483 u80 80),(R (R u45 Z2318 45) u61 61),(R (R u45 Z2318 45) u61 61)⟩,Z3441⟩,⟨⟨(R u90 (R u82 Z908 82) 90),Z5462,(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z1796,Z6600,Z1796,Z1796⟩,⟨(R (R Z2586 u18 18) u52 52),(R Z7765 u28 28),(R (R Z2586 u18 18) u52 52),(R (R Z2586 u18 18) u52 52)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4770 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z1195 20),(R (R Z5707 u63 63) u127 127),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u71 Z2016 71),Z6857,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u116 Z2905 116)⟩,⟨⟨(R u65 Z421 65),(R (R Z4898 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u90 Z1433 90),(R Z5972 u80 80),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2228,(R Z7158 u104 104),Z2228,Z2228⟩,(R u126 Z3207 126)⟩,⟨⟨Z696,Z5251,Z696,Z696⟩,⟨(R u1 Z1666 1),(R Z6308 u80 80),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2391 126),(R Z7613 u104 104),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3522⟩,⟨⟨(R (R (R u20 (R Z992 u18 18) 20) u28 28) u52 52),(R (R Z5520 u63 63) u127 127),(R (R (R u20 (R Z992 u18 18) 20) u28 28) u52 52),(R (R (R u20 (R Z992 u18 18) 20) u28 28) u52 52)⟩,⟨Z1833,(R Z6676 u104 104),Z1833,Z1833⟩,⟨(R u116 (R (R Z2714 u84 84) u115 115) 116),Z7822,(R u116 (R (R Z2714 u84 84) u115 115) 116),(R u116 (R (R Z2714 u84 84) u115 115) 116)⟩,Z3756⟩⟩,⟨⟨⟨(R Z271 u5 5),(R (R Z4815 u12 12) u76 76),(R Z271 u5 5),(R Z271 u5 5)⟩,⟨Z1232,(R (R Z5742 u63 63) u127 127),Z1232,Z1232⟩,⟨Z2056,(R Z6891 u28 28),Z2056,Z2056⟩,(R u121 Z2954 121)⟩,⟨⟨(R u90 Z485 90),Z4955,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R Z1498 u94 94),(R Z6044 u80 80),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2247,(R Z7283 u104 104),Z2247,Z2247⟩,Z3326⟩,⟨⟨(R u7 Z725 7),Z5274,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1726,(R Z6432 u104 104),Z1726,Z1726⟩,⟨(R (R Z2453 u109 109) u127 127),Z7699,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3611⟩,⟨⟨Z1067,(R (R Z5585 u63 63) u127 127),Z1067,Z1067⟩,⟨Z1877,Z6740,Z1877,Z1877⟩,Z2766,Z3803⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R Z4842 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u90 Z1317 90),Z5783,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2159,(R Z6942 u80 80),Z2159,Z2159⟩,(R u57 Z3021 57)⟩,⟨⟨(R Z545 u67 67),Z5002,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R Z1577 u63 63),Z6124,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2279,(R Z7435 u80 80),Z2279,Z2279⟩,Z3380⟩,⟨⟨(R u1 Z823 1),Z5418,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1754,(R Z6516 u104 104),Z1754,Z1754⟩,⟨(R (R Z2506 u80 80) u104 104),(R Z7738 u28 28),(R (R Z2506 u80 80) u104 104),(R (R Z2506 u80 80) u104 104)⟩,Z3647⟩,⟨⟨(R u82 Z1115 82),(R (R Z5616 u63 63) u127 127),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1925,(R Z6785 u80 80),Z1925,Z1925⟩,Z2795,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3862,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z1132 7),(R (R Z5637 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1937,(R Z6808 u28 28),Z1937,Z1937⟩,(R u126 Z2809 126)⟩,⟨⟨(R u71 Z330 71),(R (R Z4849 u12 12) u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1352,Z5798,Z1352,Z1352⟩,⟨Z2171,(R Z6994 u28 28),Z2171,Z2171⟩,(R u121 Z3047 121)⟩,⟨⟨(R u45 Z618 45),Z5014,(R u45 Z618 45),(R u45 Z618 45)⟩,⟨Z1582,Z6168,Z1582,Z1582⟩,⟨(R Z2290 u76 76),(R (R Z7446 u28 28) u80 80),(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3388⟩,⟨⟨(R u82 (R u65 Z845 65) 82),Z5431,(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1760,(R Z6548 u28 28),Z1760,Z1760⟩,⟨(R u121 Z2538 121),(R Z7745 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4738 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1171 71),Z5670,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1977,(R Z6842 u28 28),Z1977,Z1977⟩,(R Z2874 u115 115)⟩,⟨⟨(R u71 Z363 71),(R (R Z4870 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1385,(R (R Z5870 u63 63) u127 127),Z1385,Z1385⟩,⟨Z2212,(R Z7069 u80 80),Z2212,Z2212⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨Z664,Z5229,Z664,Z664⟩,⟨Z1637,Z6252,Z1637,Z1637⟩,⟨(R u62 (R u45 Z2356 45) 62),(R Z7590 u28 28),(R u62 (R u45 Z2356 45) 62),(R u62 (R u45 Z2356 45) 62)⟩,Z3456⟩,⟨⟨(R u20 Z919 20),Z5475,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R (R Z1816 u67 67) u115 115),Z6620,(R (R Z1816 u67 67) u115 115),(R (R Z1816 u67 67) u115 115)⟩,⟨(R u116 (R u82 Z2602 82) 116),Z7775,(R u116 (R u82 Z2602 82) 116),(R u116 (R u82 Z2602 82) 116)⟩,Z3722⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R (R Z4775 u12 12) u76 76),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨Z1206,Z5714,Z1206,Z1206⟩,⟨(R u71 Z2023 71),(R Z6869 u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u116 Z2917 116)⟩,⟨⟨(R u65 Z430 65),Z4923,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1461,Z5996,Z1461,Z1461⟩,⟨Z2235,(R Z7193 u80 80),Z2235,Z2235⟩,(R u126 Z3304 126)⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z5259,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u65 Z1694 65),(R (R Z6332 u80 80) u104 104),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u45 Z2402 45),(R Z7633 u28 28),(R u45 Z2402 45),(R u45 Z2402 45)⟩,Z3550⟩,⟨⟨Z1038,Z5533,Z1038,Z1038⟩,⟨Z1848,Z6713,Z1848,Z1848⟩,Z2719,Z3762⟩⟩,⟨⟨⟨Z291,(R (R Z4823 u12 12) u76 76),Z291,Z291⟩,⟨(R u57 Z1250 57),(R (R Z5752 u63 63) u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 Z2099 57),(R Z6896 u104 104),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u121 Z2959 121)⟩,⟨⟨(R (R Z515 u3 3) u12 12),Z4968,(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨(R u62 Z1516 62),(R Z6064 u28 28),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2256,(R Z7322 u28 28),Z2256,Z2256⟩,Z3339⟩,⟨⟨(R u71 Z749 71),Z5295,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1739,Z6460,Z1739,Z1739⟩,⟨Z2472,(R Z7707 u104 104),Z2472,Z2472⟩,Z3617⟩,⟨⟨(R Z1075 u69 69),(R (R Z5597 u63 63) u127 127),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z1898,(R Z6749 u80 80),Z1898,Z1898⟩,Z2772,Z3824⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3868,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u7 Z1141 7),Z5647,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1950,(R Z6813 u104 104),Z1950,Z1950⟩,(R u126 Z2818 126)⟩,⟨⟨Z334,(R (R Z4855 u12 12) u76 76),Z334,Z334⟩,⟨(R Z1363 u28 28),(R (R Z5813 u63 63) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2180,(R Z6998 u28 28),Z2180,Z2180⟩,Z3071⟩,⟨⟨(R Z646 u69 69),(R (R Z5028 u63 63) u127 127),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1591,Z6188,Z1591,Z1591⟩,⟨(R Z2294 u76 76),(R (R Z7450 u28 28) u80 80),(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3415⟩,⟨⟨(R u65 Z853 65),Z5445,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1764,(R Z6568 u28 28),Z1764,Z1764⟩,⟨(R u121 Z2551 121),(R Z7751 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4742 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1177,(R (R Z5679 u63 63) u127 127),Z1177,Z1177⟩,⟨(R u7 Z1987 7),(R Z6847 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2878⟩,⟨⟨(R u1 Z389 1),(R (R Z4885 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1390,Z5906,Z1390,Z1390⟩,⟨Z2220,(R Z7097 u28 28),Z2220,Z2220⟩,(R u62 Z3193 62)⟩,⟨⟨Z675,Z5237,Z675,Z675⟩,⟨(R (R Z1653 u80 80) u94 94),Z6268,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u62 Z2364 62),(R Z7594 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3472⟩,⟨⟨Z954,(R (R Z5498 u63 63) u127 127),Z954,Z954⟩,⟨Z1820,Z6640,Z1820,Z1820⟩,⟨(R (R u51 Z2634 51) u52 52),(R Z7788 u104 104),(R (R u51 Z2634 51) u52 52),(R (R u51 Z2634 51) u52 52)⟩,Z3732⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4782 u12 12) u76 76),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1222,(R (R Z5724 u63 63) u127 127),Z1222,Z1222⟩,⟨Z2042,Z6878,Z2042,Z2042⟩,(R u57 Z2936 57)⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4927,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R Z1472 u61 61),(R Z6012 u104 104),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2239,Z7245,Z2239,Z2239⟩,Z3317⟩,⟨⟨(R u7 Z713 7),Z5265,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1701 65),Z6408,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2432,(R Z7689 u28 28),Z2432,Z2432⟩,Z3589⟩,⟨⟨(R Z1049 u5 5),Z5545,(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨(R u116 Z1858 116),Z6723,(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R Z2740 u61 61),Z3778⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z4831 u12 12) u76 76),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5760 u63 63) u127 127),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u121 Z2123 121),Z6919,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2963 121)⟩,⟨⟨Z532,Z4979,Z532,Z532⟩,⟨Z1554,(R Z6084 u104 104),Z1554,Z1554⟩,⟨(R Z2268 u12 12),(R (R Z7357 u28 28) u104 104),(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z3355⟩,⟨⟨Z774,Z5301,Z774,Z774⟩,⟨Z1744,(R Z6476 u104 104),Z1744,Z1744⟩,⟨Z2481,(R Z7718 u104 104),Z2481,Z2481⟩,Z3632⟩,⟨⟨Z1100,Z5606,Z1100,Z1100⟩,⟨(R Z1918 u109 109),(R Z6759 u104 104),(R Z1918 u109 109),(R Z1918 u109 109)⟩,(R u62 Z2781 62),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3876,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1148 7),(R (R Z5652 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1968,(R Z6819 u28 28),Z1968,Z1968⟩,(R u51 Z2832 51)⟩,⟨⟨(R u7 Z338 7),(R (R Z4859 u12 12) u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1372,Z5847,Z1372,Z1372⟩,⟨(R Z2187 u122 122),Z7026,(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,⟨⟨(R (R Z651 u69 69) u109 109),(R (R Z5046 u63 63) u127 127),(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,⟨(R Z1604 u127 127),Z6208,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u45 Z2310 45),(R Z7461 u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3425⟩,⟨⟨(R u82 Z897 82),Z5457,(R u82 Z897 82),(R u82 Z897 82)⟩,⟨(R Z1787 u3 3),(R Z6584 u104 104),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R Z2581 u52 52),(R (R Z7759 u28 28) u104 104),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3691⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z4748 u12 12) u76 76),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u20 Z1189 20),Z5703,(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨(R u7 Z1995 7),Z6852,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R Z2899 u52 52) u64 64)⟩,⟨⟨(R u1 Z398 1),(R (R Z4890 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u90 Z1421 90),Z5960,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2224,(R (R Z7132 u28 28) u104 104),Z2224,Z2224⟩,(R u126 Z3198 126)⟩,⟨⟨Z683,(R (R Z5246 u63 63) u127 127),Z683,Z683⟩,⟨(R (R Z1658 u80 80) u94 94),Z6292,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R u126 Z2386 126),Z7606,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3515⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u115 115),Z5509,(R (R (R Z968 u67 67) u84 84) u115 115),(R (R (R Z968 u67 67) u84 84) u115 115)⟩,⟨Z1827,Z6660,Z1827,Z1827⟩,⟨(R u116 Z2704 116),(R Z7798 u104 104),(R u116 Z2704 116),(R u116 Z2704 116)⟩,Z3738⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R (R (R Z4812 u12 12) u63 63) u76 76) u127 127),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R Z1229 u84 84),Z5739,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2053,Z6888,Z2053,Z2053⟩,(R u57 Z2945 57)⟩,⟨⟨(R u90 Z476 90),(R (R Z4936 u63 63) u127 127),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1490,Z6032,Z1490,Z1490⟩,⟨Z2243,(R Z7267 u104 104),Z2243,Z2243⟩,Z3321⟩,⟨⟨(R u7 Z720 7),Z5270,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1712,Z6420,Z1712,Z1712⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z7693 u28 28),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3606⟩,⟨⟨Z1056,(R (R Z5571 u63 63) u127 127),Z1056,Z1056⟩,⟨(R Z1866 u104 104),Z6732,(R Z1866 u104 104),(R Z1866 u104 104)⟩,Z2758,Z3784⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z4838 u12 12) u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1279 121),Z5775,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2149,(R Z6933 u80 80),Z2149,Z2149⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R (R Z4990 u63 63) u127 127),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨Z1559,Z6108,Z1559,Z1559⟩,⟨Z2273,(R (R Z7418 u80 80) u104 104),Z2273,Z2273⟩,Z3373⟩,⟨⟨Z782,(R (R Z5309 u63 63) u127 127),Z782,Z782⟩,⟨Z1751,Z6500,Z1751,Z1751⟩,⟨(R Z2503 u80 80),Z7727,(R Z2503 u80 80),(R Z2503 u80 80)⟩,Z3642⟩,⟨⟨Z1105,Z5611,Z1105,Z1105⟩,⟨(R (R Z1922 u69 69) u109 109),Z6775,(R (R Z1922 u69 69) u109 109),(R (R Z1922 u69 69) u109 109)⟩,(R u62 Z2789 62),Z3835⟩⟩⟩,⟨⟨⟨⟨Z35,Z3881,Z35,Z35⟩,⟨(R u71 Z1163 71),(R (R Z5662 u63 63) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z1973 u104 104),Z6835,(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z2854⟩,⟨⟨(R u7 Z342 7),(R (R Z4865 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1376,Z5857,Z1376,Z1376⟩,⟨Z2196,Z7055,Z2196,Z2196⟩,(R u116 Z3114 116)⟩,⟨⟨Z655,(R (R Z5056 u63 63) u127 127),Z655,Z655⟩,⟨Z1614,Z6232,Z1614,Z1614⟩,⟨(R (R u45 Z2320 45) u61 61),(R Z7568 u28 28),(R (R u45 Z2320 45) u61 61),(R (R u45 Z2320 45) u61 61)⟩,Z3443⟩,⟨⟨(R u82 Z909 82),(R (R Z5463 u63 63) u127 127),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z1802,Z6604,Z1802,Z1802⟩,⟨(R u116 (R u82 Z2590 82) 116),(R Z7767 u28 28),(R u116 (R u82 Z2590 82) 116),(R u116 (R u82 Z2590 82) 116)⟩,Z3708⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z4771 u12 12) u76 76),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1197,Z5708,Z1197,Z1197⟩,⟨(R u71 Z2018 71),(R Z6858 u104 104),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2908⟩,⟨⟨(R u65 Z422 65),(R (R Z4899 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5980,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2230,Z7160,Z2230,Z2230⟩,(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5254,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u1 Z1672 1),(R (R Z6312 u28 28) u80 80),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2393 126),(R Z7618 u104 104),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3524⟩,⟨⟨(R (R (R u20 (R Z996 u18 18) 20) u28 28) u52 52),Z5522,(R (R (R u20 (R Z996 u18 18) 20) u28 28) u52 52),(R (R (R u20 (R Z996 u18 18) 20) u28 28) u52 52)⟩,⟨Z1836,(R Z6680 u104 104),Z1836,Z1836⟩,⟨(R u116 (R (R Z2715 u84 84) u115 115) 116),(R Z7823 u104 104),(R u116 (R (R Z2715 u84 84) u115 115) 116),(R u116 (R (R Z2715 u84 84) u115 115) 116)⟩,Z3758⟩⟩,⟨⟨⟨Z287,(R (R Z4816 u12 12) u76 76),Z287,Z287⟩,⟨(R Z1233 u84 84),Z5747,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2083,Z6892,Z2083,Z2083⟩,(R u121 Z2955 121)⟩,⟨⟨(R u90 Z486 90),Z4960,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u62 Z1504 62),Z6052,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2248,(R Z7294 u80 80),Z2248,Z2248⟩,Z3328⟩,⟨⟨(R u71 Z742 71),Z5275,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1729,Z6440,Z1729,Z1729⟩,⟨Z2454,Z7702,Z2454,Z2454⟩,Z3613⟩,⟨⟨(R Z1070 u69 69),(R (R Z5586 u63 63) u127 127),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u45 Z1879 45),Z6741,(R u45 Z1879 45),(R u45 Z1879 45)⟩,Z2767,Z3805⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z4845 u12 12) u76 76),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R (R Z5785 u63 63) u127 127),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2163,(R Z6961 u28 28),Z2163,Z2163⟩,(R u57 Z3022 57)⟩,⟨⟨Z599,Z5005,Z599,Z599⟩,⟨(R Z1578 u63 63),Z6128,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2280,(R (R Z7439 u80 80) u104 104),Z2280,Z2280⟩,Z3382⟩,⟨⟨(R u1 Z828 1),Z5419,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1755,Z6524,Z1755,Z1755⟩,⟨Z2507,(R Z7741 u28 28),Z2507,Z2507⟩,Z3651⟩,⟨⟨Z1118,Z5618,Z1118,Z1118⟩,⟨Z1928,(R Z6786 u80 80),Z1928,Z1928⟩,(R u126 Z2800 126),Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3863,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1135 7),Z5639,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1945,Z6810,Z1945,Z1945⟩,(R u126 Z2812 126)⟩,⟨⟨(R u71 Z331 71),(R (R Z4850 u12 12) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1358,Z5800,Z1358,Z1358⟩,⟨Z2173,(R Z6995 u28 28),Z2173,Z2173⟩,(R u121 Z3048 121)⟩,⟨⟨(R Z620 u5 5),Z5017,(R Z620 u5 5),(R Z620 u5 5)⟩,⟨Z1584,Z6172,Z1584,Z1584⟩,⟨(R Z2291 u76 76),(R (R Z7447 u28 28) u80 80),(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3390⟩,⟨⟨(R u82 (R u65 Z847 65) 82),Z5437,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1761,(R (R Z6552 u28 28) u104 104),Z1761,Z1761⟩,⟨(R u121 Z2541 121),(R Z7748 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4739 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1172 71),(R (R Z5671 u63 63) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1981 7),(R (R Z6843 u28 28) u104 104),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R Z2875 u127 127)⟩,⟨⟨(R u71 Z366 71),(R (R Z4874 u12 12) u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1386,(R (R Z5871 u63 63) u127 127),Z1386,Z1386⟩,⟨Z2216,(R (R Z7072 u28 28) u80 80),Z2216,Z2216⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨Z665,Z5231,Z665,Z665⟩,⟨Z1639,(R Z6256 u28 28),Z1639,Z1639⟩,⟨(R u62 (R u45 Z2358 45) 62),(R Z7591 u28 28),(R u62 (R u45 Z2358 45) 62),(R u62 (R u45 Z2358 45) 62)⟩,Z3469⟩,⟨⟨(R u20 Z922 20),(R (R Z5480 u63 63) u127 127),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R (R Z1817 u67 67) u115 115),Z6628,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u51 Z2625 51),(R Z7777 u104 104),(R u51 Z2625 51),(R u51 Z2625 51)⟩,Z3725⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z4777 u12 12) u76 76),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1210,Z5715,Z1210,Z1210⟩,⟨(R Z2024 u104 104),Z6870,(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u116 Z2922 116)⟩,⟨⟨(R u65 Z431 65),Z4924,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1464,Z6000,Z1464,Z1464⟩,⟨Z2236,(R Z7199 u80 80),Z2236,Z2236⟩,(R u126 Z3305 126)⟩,⟨⟨Z705,Z5261,Z705,Z705⟩,⟨(R u65 Z1695 65),(R Z6340 u80 80),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u45 Z2403 45),(R Z7649 u28 28),(R u45 Z2403 45),(R u45 Z2403 45)⟩,Z3572⟩,⟨⟨(R Z1044 u5 5),Z5536,(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨(R u116 Z1852 116),Z6715,(R u116 Z1852 116),(R u116 Z1852 116)⟩,Z2723,Z3763⟩⟩,⟨⟨⟨Z292,(R (R (R (R Z4825 u12 12) u63 63) u76 76) u127 127),Z292,Z292⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5754,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u121 Z2112 121),Z6897,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z2960 121)⟩,⟨⟨(R (R Z517 u3 3) u12 12),Z4973,(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨(R u62 Z1520 62),Z6068,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2259,(R Z7343 u28 28),Z2259,Z2259⟩,Z3351⟩,⟨⟨(R u71 Z751 71),(R (R Z5297 u63 63) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1740,Z6464,Z1740,Z1740⟩,⟨(R Z2475 u64 64),Z7708,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3618⟩,⟨⟨Z1076,Z5599,Z1076,Z1076⟩,⟨Z1900,(R Z6754 u28 28),Z1900,Z1900⟩,(R u62 Z2774 62),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3873,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1143 7),Z5648,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1957,Z6814,Z1957,Z1957⟩,Z2821⟩,⟨⟨(R u7 Z335 7),(R (R Z4856 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1365 u28 28),(R (R Z5815 u63 63) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2183 u122 122),Z7003,(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R (R Z3092 u52 52) u64 64)⟩,⟨⟨(R (R Z647 u69 69) u109 109),Z5038,(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨(R Z1601 u127 127),Z6192,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u45 Z2299 45),(R (R Z7456 u80 80) u104 104),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3417⟩,⟨⟨(R u65 Z854 65),(R (R Z5453 u63 63) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1765,Z6572,Z1765,Z1765⟩,⟨(R Z2556 u115 115),(R Z7753 u28 28),(R Z2556 u115 115),(R Z2556 u115 115)⟩,Z3677⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z4744 u12 12) u76 76),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1182,Z5691,Z1182,Z1182⟩,⟨(R u7 Z1990 7),Z6848,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2881⟩,⟨⟨(R u1 Z392 1),(R (R Z4886 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1391,Z5918,Z1391,Z1391⟩,⟨Z2221,Z7103,Z2221,Z2221⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨Z676,Z5241,Z676,Z676⟩,⟨(R Z1654 u94 94),Z6272,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u62 Z2365 62),(R Z7596 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3475⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R (R Z5505 u63 63) u127 127),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1822,Z6644,Z1822,Z1822⟩,⟨(R (R u51 Z2635 51) u52 52),(R Z7790 u104 104),(R (R u51 Z2635 51) u52 52),(R (R u51 Z2635 51) u52 52)⟩,Z3733⟩⟩,⟨⟨⟨Z247,(R (R (R (R Z4783 u12 12) u63 63) u76 76) u127 127),Z247,Z247⟩,⟨Z1223,Z5732,Z1223,Z1223⟩,⟨Z2044,Z6884,Z2044,Z2044⟩,(R u57 Z2939 57)⟩,⟨⟨(R Z462 u12 12),Z4931,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1484,Z6016,Z1484,Z1484⟩,⟨Z2240,(R Z7256 u28 28),Z2240,Z2240⟩,Z3318⟩,⟨⟨(R u7 Z714 7),Z5266,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1703 65),(R Z6409 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2434,(R Z7690 u28 28),Z2434,Z2434⟩,Z3591⟩,⟨⟨Z1051,(R (R Z5550 u63 63) u127 127),Z1051,Z1051⟩,⟨Z1859,Z6724,Z1859,Z1859⟩,(R Z2741 u61 61),Z3780⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z4832 u12 12) u76 76),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u121 Z1274 121),Z5770,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2125 121),(R Z6922 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R u121 Z2964 121) u122 122)⟩,⟨⟨Z535,Z4985,Z535,Z535⟩,⟨Z1555,Z6092,Z1555,Z1555⟩,⟨Z2269,(R Z7359 u28 28),Z2269,Z2269⟩,Z3357⟩,⟨⟨Z778,(R (R Z5302 u63 63) u127 127),Z778,Z778⟩,⟨Z1746,Z6484,Z1746,Z1746⟩,⟨Z2486,Z7719,Z2486,Z2486⟩,Z3633⟩,⟨⟨(R Z1101 u18 18),(R (R Z5607 u63 63) u127 127),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨(R (R Z1919 u69 69) u109 109),Z6760,(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,(R u62 Z2783 62),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3877,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1149 7),Z5656,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1969,(R Z6829 u28 28),Z1969,Z1969⟩,(R u51 Z2837 51)⟩,⟨⟨(R u7 Z339 7),(R (R Z4861 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1373,(R (R Z5849 u63 63) u127 127),Z1373,Z1373⟩,⟨(R Z2188 u122 122),(R Z7027 u104 104),(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R u116 Z3102 116)⟩,⟨⟨Z652,Z5051,Z652,Z652⟩,⟨(R Z1605 u127 127),Z6212,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u45 Z2313 45),(R (R Z7463 u80 80) u104 104),(R u45 Z2313 45),(R u45 Z2313 45)⟩,Z3427⟩,⟨⟨(R u90 (R u82 Z899 82) 90),Z5458,(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨Z1792,Z6588,Z1792,Z1792⟩,⟨(R (R Z2582 u18 18) u52 52),(R (R Z7760 u28 28) u104 104),(R (R Z2582 u18 18) u52 52),(R (R Z2582 u18 18) u52 52)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4749 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1191,(R (R Z5704 u63 63) u127 127),Z1191,Z1191⟩,⟨(R u7 Z1996 7),Z6855,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R Z2900 u52 52) u64 64)⟩,⟨⟨(R u65 Z415 65),(R (R Z4891 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u90 Z1424 90),Z5964,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2225,(R Z7134 u28 28),Z2225,Z2225⟩,(R u126 Z3201 126)⟩,⟨⟨Z685,Z5247,Z685,Z685⟩,⟨Z1659,(R Z6300 u80 80),Z1659,Z1659⟩,⟨(R u126 Z2388 126),(R Z7607 u104 104),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3517⟩,⟨⟨(R (R Z969 u67 67) u115 115),Z5515,(R (R Z969 u67 67) u115 115),(R (R Z969 u67 67) u115 115)⟩,⟨Z1829,Z6664,Z1829,Z1829⟩,⟨(R u116 Z2706 116),Z7799,(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z3739⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z4813 u12 12) u76 76),(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R Z1230 u84 84),Z5740,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2054,Z6889,Z2054,Z2054⟩,(R u57 Z2947 57)⟩,⟨⟨(R u90 Z483 90),Z4952,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R Z1495 u94 94),Z6036,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2244,Z7268,Z2244,Z2244⟩,Z3322⟩,⟨⟨(R u7 Z722 7),Z5271,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1723,Z6424,Z1723,Z1723⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z7694 u28 28),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3609⟩,⟨⟨Z1058,(R (R Z5576 u63 63) u127 127),Z1058,Z1058⟩,⟨Z1871,(R Z6733 u80 80),Z1871,Z1871⟩,Z2761,Z3789⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z4839 u12 12) u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1280 121),Z5777,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2151,(R (R Z6936 u28 28) u80 80),Z2151,Z2151⟩,Z3018⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z5000,(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1564,(R Z6112 u80 80),Z1564,Z1564⟩,⟨Z2274,(R (R Z7424 u28 28) u80 80),Z2274,Z2274⟩,Z3375⟩,⟨⟨(R Z783 u12 12),(R (R Z5311 u63 63) u127 127),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1752,Z6508,Z1752,Z1752⟩,⟨(R (R Z2504 u80 80) u104 104),(R (R Z7736 u28 28) u104 104),(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,Z3644⟩,⟨⟨(R u82 Z1108 82),Z5614,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R (R Z1923 u69 69) u109 109),(R Z6780 u80 80),(R (R Z1923 u69 69) u109 109),(R (R Z1923 u69 69) u109 109)⟩,(R u62 Z2790 62),Z3839⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4734 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1165 71),Z5663,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z1974 u104 104),(R Z6839 u28 28),(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z2855⟩,⟨⟨(R u7 Z343 7),(R (R Z4866 u12 12) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1377,(R (R Z5859 u63 63) u127 127),Z1377,Z1377⟩,⟨Z2198,(R Z7058 u28 28),Z2198,Z2198⟩,(R u116 Z3115 116)⟩,⟨⟨Z657,Z5210,Z657,Z657⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z6236 u80 80),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2348,(R Z7578 u28 28),Z2348,Z2348⟩,Z3445⟩,⟨⟨(R u90 (R u82 Z910 82) 90),Z5467,(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨(R Z1813 u67 67),Z6608,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R u82 Z2596 82),Z7769,(R u82 Z2596 82),(R u82 Z2596 82)⟩,Z3710⟩⟩,⟨⟨⟨Z141,(R (R Z4772 u12 12) u76 76),Z141,Z141⟩,⟨(R u20 Z1199 20),Z5710,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u71 Z2019 71),Z6859,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u116 Z2909 116)⟩,⟨⟨(R u65 Z424 65),(R (R (R (R Z4900 u12 12) u63 63) u76 76) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1447,Z5984,Z1447,Z1447⟩,⟨Z2232,(R Z7173 u80 80),Z2232,Z2232⟩,(R u126 Z3301 126)⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z5256,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u1 Z1674 1),(R Z6316 u80 80),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u126 Z2394 126),Z7619,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3528⟩,⟨⟨Z1023,Z5528,Z1023,Z1023⟩,⟨(R Z1839 u52 52),(R Z6688 u104 104),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u116 (R (R Z2716 u84 84) u115 115) 116),(R Z7824 u104 104),(R u116 (R (R Z2716 u84 84) u115 115) 116),(R u116 (R (R Z2716 u84 84) u115 115) 116)⟩,Z3759⟩⟩,⟨⟨⟨Z288,(R (R Z4819 u12 12) u76 76),Z288,Z288⟩,⟨(R Z1234 u84 84),Z5748,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u57 Z2086 57),Z6893,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2956 121)⟩,⟨⟨(R Z488 u76 76),Z4964,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u62 Z1509 62),Z6056,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2250,(R (R Z7297 u28 28) u80 80),Z2250,Z2250⟩,Z3333⟩,⟨⟨(R u71 Z745 71),(R (R Z5276 u63 63) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1734,Z6448,Z1734,Z1734⟩,⟨Z2459,Z7704,Z2459,Z2459⟩,Z3614⟩,⟨⟨(R Z1072 u69 69),Z5588,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u45 Z1885 45),(R Z6743 u104 104),(R u45 Z1885 45),(R u45 Z1885 45)⟩,Z2769,Z3806⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z4846 u12 12) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R (R Z5787 u63 63) u127 127),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2166,(R Z6966 u104 104),Z2166,Z2166⟩,(R u57 (R u51 Z3032 51) 57)⟩,⟨⟨(R u45 Z606 45),Z5008,(R u45 Z606 45),(R u45 Z606 45)⟩,⟨(R Z1579 u63 63),Z6136,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2282,(R Z7441 u80 80),Z2282,Z2282⟩,Z3384⟩,⟨⟨(R u1 Z830 1),Z5420,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1756,Z6532,Z1756,Z1756⟩,⟨(R u57 (R u51 Z2509 51) 57),(R Z7742 u28 28),(R u57 (R u51 Z2509 51) 57),(R u57 (R u51 Z2509 51) 57)⟩,Z3658⟩,⟨⟨(R u82 Z1121 82),(R (R Z5624 u63 63) u127 127),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z1931,(R (R Z6788 u80 80) u104 104),Z1931,Z1931⟩,(R u126 Z2803 126),Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3864,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1137 7),Z5640,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1948,Z6811,Z1948,Z1948⟩,(R u126 Z2813 126)⟩,⟨⟨(R u71 Z332 71),(R (R Z4852 u12 12) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1359,(R (R Z5801 u63 63) u127 127),Z1359,Z1359⟩,⟨Z2175,(R (R Z6996 u28 28) u104 104),Z2175,Z2175⟩,(R u121 Z3060 121)⟩,⟨⟨Z628,Z5019,Z628,Z628⟩,⟨Z1585,(R Z6176 u80 80),Z1585,Z1585⟩,⟨(R Z2292 u76 76),(R (R (R Z7448 u28 28) u80 80) u104 104),(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3412⟩,⟨⟨(R u65 Z849 65),(R (R Z5442 u63 63) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1762,(R Z6556 u28 28),Z1762,Z1762⟩,⟨(R u121 Z2542 121),(R (R Z7749 u28 28) u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4740 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1174 71),Z5673,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1984 7),(R Z6844 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R Z2876 u115 115) u127 127)⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R (R (R (R Z4875 u12 12) u63 63) u76 76) u127 127),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1388,(R (R Z5872 u63 63) u127 127),Z1388,Z1388⟩,⟨Z2217,(R Z7073 u80 80),Z2217,Z2217⟩,(R u62 Z3191 62)⟩,⟨⟨Z666,(R (R Z5234 u63 63) u127 127),Z666,Z666⟩,⟨Z1641,Z6260,Z1641,Z1641⟩,⟨(R u62 Z2360 62),(R (R Z7592 u28 28) u104 104),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3470⟩,⟨⟨(R u51 (R u20 Z924 20) 51),Z5488,(R u51 (R u20 Z924 20) 51),(R u51 (R u20 Z924 20) 51)⟩,⟨Z1818,Z6632,Z1818,Z1818⟩,⟨(R u51 Z2630 51),(R Z7782 u104 104),(R u51 Z2630 51),(R u51 Z2630 51)⟩,Z3727⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R (R Z4778 u12 12) u76 76),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1212,(R (R Z5716 u63 63) u127 127),Z1212,Z1212⟩,⟨Z2038,(R Z6874 u104 104),Z2038,Z2038⟩,(R Z2928 u104 104)⟩,⟨⟨Z436,Z4925,Z436,Z436⟩,⟨(R Z1469 u61 61),Z6004,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2237,(R Z7217 u28 28),Z2237,Z2237⟩,(R u126 Z3306 126)⟩,⟨⟨(R u7 Z707 7),Z5262,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1698 65),(R Z6348 u80 80),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u45 Z2405 45),Z7659,(R u45 Z2405 45),(R u45 Z2405 45)⟩,Z3574⟩,⟨⟨(R Z1046 u5 5),(R (R Z5541 u63 63) u127 127),(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨Z1853,(R Z6716 u80 80),Z1853,Z1853⟩,Z2732,Z3775⟩⟩,⟨⟨⟨Z293,(R (R Z4826 u12 12) u76 76),Z293,Z293⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5758,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u121 Z2117 121),Z6898,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z2961 121)⟩,⟨⟨(R (R Z518 u3 3) u12 12),Z4975,(R (R Z518 u3 3) u12 12),(R (R Z518 u3 3) u12 12)⟩,⟨(R Z1521 u26 26),Z6076,(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨(R Z2264 u12 12),Z7344,(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3352⟩,⟨⟨(R Z754 u80 80),Z5299,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1741,Z6468,Z1741,Z1741⟩,⟨(R Z2477 u64 64),(R Z7713 u104 104),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3619⟩,⟨⟨Z1079,Z5601,Z1079,Z1079⟩,⟨Z1903,Z6756,Z1903,Z1903⟩,(R u62 Z2777 62),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3874,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1145 7),(R (R Z5649 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1959,Z6817,Z1959,Z1959⟩,Z2825⟩,⟨⟨(R u7 Z336 7),(R (R Z4857 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1366 u28 28),(R (R Z5816 u63 63) u127 127),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2185 u122 122),(R Z7004 u104 104),(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨⟨(R (R Z649 u69 69) u109 109),(R (R Z5041 u63 63) u127 127),(R (R Z649 u69 69) u109 109),(R (R Z649 u69 69) u109 109)⟩,⟨(R Z1602 u127 127),(R Z6196 u28 28),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u45 Z2304 45),(R Z7457 u80 80),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3422⟩,⟨⟨(R u65 Z856 65),Z5454,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1770,Z6576,Z1770,Z1770⟩,⟨Z2560,(R (R Z7754 u28 28) u104 104),Z2560,Z2560⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4745 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1184,(R (R Z5692 u63 63) u127 127),Z1184,Z1184⟩,⟨(R u7 Z1992 7),Z6849,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2888⟩,⟨⟨(R u1 Z395 1),(R (R Z4887 u12 12) u76 76),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1392,Z5930,Z1392,Z1392⟩,⟨Z2222,Z7124,Z2222,Z2222⟩,(R u126 Z3195 126)⟩,⟨⟨Z677,Z5243,Z677,Z677⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z6276 u104 104),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R u62 Z2367 62),Z7597,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3509⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u115 115),(R (R Z5507 u63 63) u127 127),(R (R (R Z966 u67 67) u84 84) u115 115),(R (R (R Z966 u67 67) u84 84) u115 115)⟩,⟨Z1823,Z6652,Z1823,Z1823⟩,⟨(R (R u51 Z2637 51) u52 52),Z7791,(R (R u51 Z2637 51) u52 52),(R (R u51 Z2637 51) u52 52)⟩,Z3735⟩⟩,⟨⟨⟨Z259,(R (R Z4802 u12 12) u76 76),Z259,Z259⟩,⟨Z1224,Z5734,Z1224,Z1224⟩,⟨Z2047,Z6885,Z2047,Z2047⟩,(R u57 Z2940 57)⟩,⟨⟨(R u90 Z472 90),Z4933,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1485,Z6020,Z1485,Z1485⟩,⟨Z2241,Z7264,Z2241,Z2241⟩,Z3319⟩,⟨⟨(R u7 Z716 7),(R (R Z5267 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1704 65),(R Z6412 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z7691 u28 28),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3599⟩,⟨⟨Z1053,Z5552,Z1053,Z1053⟩,⟨(R u116 Z1860 116),Z6725,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R Z2744 u61 61),Z3782⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R Z4834 u12 12) u76 76),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u121 Z1276 121),Z5772,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2131 u109 109),Z6923,(R Z2131 u109 109),(R Z2131 u109 109)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z538,Z4987,Z538,Z538⟩,⟨Z1556,Z6100,Z1556,Z1556⟩,⟨Z2270,Z7392,Z2270,Z2270⟩,Z3359⟩,⟨⟨(R Z779 u12 12),Z5307,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1749,Z6492,Z1749,Z1749⟩,⟨(R Z2501 u104 104),(R Z7723 u104 104),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3635⟩,⟨⟨(R Z1102 u18 18),Z5608,(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨(R Z1920 u69 69),(R Z6764 u80 80),(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R u62 Z2786 62),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3878,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1158 71),Z5659,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z1971 u104 104),Z6831,(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u51 Z2838 51)⟩,⟨⟨(R u7 Z340 7),(R (R Z4862 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1374,(R (R Z5851 u63 63) u127 127),Z1374,Z1374⟩,⟨Z2189,(R Z7030 u104 104),Z2189,Z2189⟩,(R u116 Z3105 116)⟩,⟨⟨Z653,(R (R Z5053 u63 63) u127 127),Z653,Z653⟩,⟨Z1606,(R Z6216 u104 104),Z1606,Z1606⟩,⟨(R (R u45 Z2316 45) u61 61),(R (R Z7469 u80 80) u104 104),(R (R u45 Z2316 45) u61 61),(R (R u45 Z2316 45) u61 61)⟩,Z3430⟩,⟨⟨(R u90 (R u82 Z907 82) 90),Z5461,(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z1793,Z6592,Z1793,Z1793⟩,⟨(R (R Z2584 u18 18) u52 52),(R Z7763 u28 28),(R (R Z2584 u18 18) u52 52),(R (R Z2584 u18 18) u52 52)⟩,Z3696⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R (R (R Z4750 u12 12) u63 63) u76 76) u127 127),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u20 Z1193 20),(R (R Z5706 u63 63) u127 127),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u7 Z1997 7),Z6856,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R Z2904 u52 52) u64 64)⟩,⟨⟨(R u65 Z418 65),(R (R (R (R Z4893 u12 12) u63 63) u76 76) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1427,Z5968,Z1427,Z1427⟩,⟨Z2226,Z7144,Z2226,Z2226⟩,(R u126 Z3202 126)⟩,⟨⟨Z687,Z5248,Z687,Z687⟩,⟨(R u1 Z1663 1),(R Z6304 u80 80),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2390 126),Z7608,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3519⟩,⟨⟨(R u20 Z976 20),Z5517,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1831,Z6672,Z1831,Z1831⟩,⟨(R u116 Z2709 116),(R Z7808 u104 104),(R u116 Z2709 116),(R u116 Z2709 116)⟩,Z3754⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z4814 u12 12) u76 76),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R Z1231 u84 84),Z5741,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2055,Z6890,Z2055,Z2055⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨Z484,Z4953,Z484,Z484⟩,⟨(R Z1496 u94 94),Z6040,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2245,(R Z7273 u104 104),Z2245,Z2245⟩,Z3323⟩,⟨⟨(R u7 Z723 7),Z5273,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1724,Z6428,Z1724,Z1724⟩,⟨(R Z2452 u127 127),(R Z7696 u28 28),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3610⟩,⟨⟨Z1064,(R (R Z5583 u63 63) u127 127),Z1064,Z1064⟩,⟨(R u45 Z1876 45),(R Z6738 u28 28),(R u45 Z1876 45),(R u45 Z1876 45)⟩,Z2764,Z3801⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z4840 u12 12) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R (R Z5778 u63 63) u127 127),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2157,(R Z6937 u80 80),Z2157,Z2157⟩,(R u57 (R u51 Z3020 51) 57)⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R (R Z5001 u63 63) u127 127),(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨Z1574,Z6120,Z1574,Z1574⟩,⟨Z2276,(R (R Z7434 u28 28) u80 80),Z2276,Z2276⟩,Z3376⟩,⟨⟨Z811,(R (R Z5312 u63 63) u127 127),Z811,Z811⟩,⟨Z1753,Z6512,Z1753,Z1753⟩,⟨(R (R Z2505 u80 80) u104 104),(R Z7737 u28 28),(R (R Z2505 u80 80) u104 104),(R (R Z2505 u80 80) u104 104)⟩,Z3645⟩,⟨⟨(R u82 Z1114 82),Z5615,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z1924,(R (R Z6783 u28 28) u80 80),Z1924,Z1924⟩,(R u62 Z2792 62),Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4736 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1167 71),Z5665,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1975,(R Z6840 u28 28),Z1975,Z1975⟩,(R (R Z2872 u115 115) u127 127)⟩,⟨⟨(R u7 Z344 7),(R (R (R (R Z4867 u12 12) u63 63) u76 76) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1379,(R (R Z5861 u63 63) u127 127),Z1379,Z1379⟩,⟨Z2204,Z7059,Z2204,Z2204⟩,(R u116 Z3117 116)⟩,⟨⟨Z660,(R (R Z5221 u63 63) u127 127),Z660,Z660⟩,⟨(R (R Z1629 u28 28) u64 64),Z6244,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u62 (R u45 Z2351 45) 62),(R Z7588 u28 28),(R u62 (R u45 Z2351 45) 62),(R u62 (R u45 Z2351 45) 62)⟩,Z3446⟩,⟨⟨(R (R u82 Z913 82) u84 84),(R (R Z5472 u63 63) u127 127),(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z6612 u104 104),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u116 Z2598 116),(R Z7771 u104 104),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3712⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),(R (R Z4773 u12 12) u76 76),(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨(R u20 Z1200 20),Z5711,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u71 Z2021 71),(R Z6864 u104 104),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u116 Z2911 116)⟩,⟨⟨(R u65 Z427 65),(R (R (R (R Z4902 u12 12) u63 63) u76 76) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1455,Z5988,Z1455,Z1455⟩,⟨Z2233,Z7179,Z2233,Z2233⟩,(R u126 Z3302 126)⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R Z5257 u63 63) u127 127),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u65 Z1689 65),(R Z6324 u80 80),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2396 u109 109),(R Z7623 u104 104),(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3531⟩,⟨⟨Z1027,(R (R Z5531 u63 63) u127 127),Z1027,Z1027⟩,⟨Z1846,Z6700,Z1846,Z1846⟩,⟨(R u116 (R (R Z2717 u84 84) u115 115) 116),Z7827,(R u116 (R (R Z2717 u84 84) u115 115) 116),(R u116 (R (R Z2717 u84 84) u115 115) 116)⟩,Z3760⟩⟩,⟨⟨⟨Z289,(R (R Z4820 u12 12) u76 76),Z289,Z289⟩,⟨Z1235,(R (R Z5749 u63 63) u127 127),Z1235,Z1235⟩,⟨(R u57 (R u45 Z2089 45) 57),Z6894,(R u57 (R u45 Z2089 45) 57),(R u57 (R u45 Z2089 45) 57)⟩,(R u121 Z2957 121)⟩,⟨⟨Z493,(R (R Z4965 u63 63) u127 127),Z493,Z493⟩,⟨(R u62 Z1510 62),Z6057,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2253,(R Z7298 u80 80),Z2253,Z2253⟩,Z3335⟩,⟨⟨(R u71 Z746 71),(R (R Z5284 u63 63) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1735,Z6452,Z1735,Z1735⟩,⟨Z2461,Z7705,Z2461,Z2461⟩,Z3615⟩,⟨⟨(R Z1073 u69 69),Z5591,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u45 Z1888 45),Z6744,(R u45 Z1888 45),(R u45 Z1888 45)⟩,Z2770,Z3810⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z4847 u12 12) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z5788 u63 63) u127 127),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2167,(R Z6987 u104 104),Z2167,Z2167⟩,(R u57 (R u51 Z3033 51) 57)⟩,⟨⟨(R u45 Z609 45),Z5010,(R u45 Z609 45),(R u45 Z609 45)⟩,⟨Z1580,Z6148,Z1580,Z1580⟩,⟨Z2285,(R (R Z7444 u28 28) u80 80),Z2285,Z2285⟩,Z3385⟩,⟨⟨(R u82 (R u65 Z840 65) 82),Z5427,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1758,(R Z6536 u28 28),Z1758,Z1758⟩,⟨(R u57 Z2512 57),(R (R Z7743 u28 28) u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3661⟩,⟨⟨(R Z1126 u94 94),Z5632,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1935,(R Z6789 u80 80),Z1935,Z1935⟩,(R u126 Z2806 126),Z3860⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35579 ok35579)
