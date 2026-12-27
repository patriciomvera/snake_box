import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s26669 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1116978477548240924) (lf 90117) (lf 90117)) (node (lf 11437512780695877238806) (lf 8633941019886220738618) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101272279) (lf 1130525565817438282) (lf 15101272279) (lf 15101272279)) (lf 2056429)) (node (node (lf 3288473613) (lf 119857237147676) (lf 3288473613) (lf 3288473613)) (node (lf 46734143692805) (lf 8634103152771341254720) (lf 46734143692805) (lf 46734143692805)) (node (lf 123160269373654) (lf 8781442895090918227990) (lf 123160269373654) (lf 123160269373654)) (lf 3326241)) (node (node (lf 120956816408716) (lf 15435874344) (lf 120956816408716) (lf 120956816408716)) (node (lf 119310502125705) (lf 8634085152666482901082) (lf 119310502125705) (lf 119310502125705)) (node (lf 128108608413863) (lf 104465954062378) (lf 128108608413863) (lf 128108608413863)) (lf 3440987)) (node (node (lf 129205167038635) (lf 128654404042796) (lf 129205167038635) (lf 129205167038635)) (node (lf 6107619411) (lf 138001461231642) (lf 6107619411) (lf 6107619411)) (node (lf 1648378493627318350) (lf 8781623070961850581072) (lf 1648378493627318350) (lf 1648378493627318350)) (lf 94560953106443))) (node (node (node (lf 1597603) (lf 7822239228152575868956) (lf 1597603) (lf 1597603)) (node (lf 1531963) (lf 9150548933142830039098) (lf 1531963) (lf 1531963)) (node (lf 51133398212635) (lf 7305793433487435923464) (lf 51133398212635) (lf 51133398212635)) (lf 3227907)) (node (node (lf 12013756563) (lf 981879282806915112) (lf 12013756563) (lf 12013756563)) (node (lf 125907571875973) (lf 9150548940839411433544) (lf 125907571875973) (lf 125907571875973)) (node (lf 123710025179345) (lf 1044939577490210842) (lf 123710025179345) (lf 123710025179345)) (lf 3522861)) (node (node (lf 2617548835) (lf 7822257251347178405932) (lf 2617548835) (lf 2617548835)) (node (lf 58829979639883) (lf 128657893703776) (lf 58829979639883) (lf 58829979639883)) (node (lf 66527500738633) (lf 8560262124484747264048) (lf 66527500738633) (lf 66527500738633)) (lf 3506533)) (node (node (lf 97318390243469) (lf 8486367065097252634678) (lf 97318390243469) (lf 97318390243469)) (node (lf 102762974726248130400632900) (lf 1130500274633703462) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2056403) (lf 11543085063))) (node (node (node (lf 188423) (lf 102265050841116) (lf 188423) (lf 188423)) (node (lf 4362575901) (lf 136351925076026) (lf 4362575901) (lf 4362575901)) (node (lf 9224371956382669815962) (lf 8560081960708442816524) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3244301)) (node (node (lf 14564139159) (lf 1053944574500093992) (lf 14564139159) (lf 14564139159)) (node (lf 117661167575234) (lf 117661971955796) (lf 117661167575234) (lf 117661167575234)) (node (lf 15369789635) (lf 118760007204896) (lf 15369789635) (lf 15369789635)) (lf 3473729)) (node (node (lf 11611185285) (lf 9150449846254446313516) (lf 11611185285) (lf 11611185285)) (node (lf 14832771213) (lf 1130512367248523272) (lf 14832771213) (lf 14832771213)) (node (lf 61030211084331) (lf 999917876880851032) (lf 61030211084331) (lf 61030211084331)) (lf 3424627)) (node (node (lf 1450033) (lf 116560447045686) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215151126) (lf 1130534359763107882) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 7986798679) (lf 981890277923356683))) (node (node (node (lf 9887580933094851559428) (lf 9150485866255372320796) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 140750441873584) (lf 8265105220901695832128) (lf 140750441873584) (lf 140750441873584)) (node (lf 1810645) (lf 114361960628244) (lf 1810645) (lf 1810645)) (lf 3227927)) (node (node (lf 119859250954395) (lf 1008923970718318632) (lf 119859250954395) (lf 119859250954395)) (node (lf 48933703852101) (lf 136353669906516) (lf 48933703852101) (lf 48933703852101)) (node (lf 128108474179749) (lf 855780697364103206) (lf 128108474179749) (lf 128108474179749)) (lf 3342667)) (node (node (lf 57727112241161) (lf 8412679162496524402732) (lf 57727112241161) (lf 57727112241161)) (node (lf 6375989319) (lf 138003205521428) (lf 6375989319) (lf 6375989319)) (node (lf 9224435015574619766954) (lf 7674737355146901635140) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3473789)) (node (node (lf 1466515) (lf 123157516910646) (lf 1466515) (lf 1466515)) (node (lf 66526426882133) (lf 111063426048074) (lf 66526426882133) (lf 66526426882133)) (lf 141303956185273) (lf 1117012562409111559)))) (node (node (node (node (lf 155659) (lf 7379472334386467536924) (lf 155659) (lf 155659)) (node (lf 9076653869361651925158) (lf 8265042167208377647162) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709622493385) (lf 1130534363252768862) (lf 123709622493385) (lf 123709622493385)) (lf 1941725)) (node (node (lf 5435957257) (lf 8634085118581622439964) (lf 5435957257) (lf 5435957257)) (node (lf 11953940565910847266820) (lf 128655746220096) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1843297) (lf 909831588400414742) (lf 1843297) (lf 1843297)) (lf 3309863)) (node (node (lf 2214846487) (lf 6863008545114027376684) (lf 2214846487) (lf 2214846487)) (node (lf 128107668906181) (lf 8634103167064992415834) (lf 128107668906181) (lf 128107668906181)) (node (lf 135805189808295) (lf 7969885246033140170794) (lf 135805189808295) (lf 135805189808295)) (lf 3211615)) (node (node (lf 1417261) (lf 7379535399074901999670) (lf 1417261) (lf 1417261)) (node (lf 14295916691) (lf 1130517866014703642) (lf 14295916691) (lf 14295916691)) (node (lf 974947) (lf 8781650096957661364312) (lf 974947) (lf 974947)) (lf 116553870016523))) (node (node (node (lf 4630585349) (lf 8412535038512355262492) (lf 4630585349) (lf 4630585349)) (node (lf 1414163272302936090) (lf 119859250413626) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 12765570287955625001034) (lf 7674737322161552801800) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3350935)) (node (node (lf 46731190509573) (lf 954863182198259752) (lf 46731190509573) (lf 46731190509573)) (node (lf 125908377182341) (lf 8412724213885960978504) (lf 125908377182341) (lf 125908377182341)) (node (lf 141302345441489) (lf 936839987327189024) (lf 141302345441489) (lf 141302345441489)) (lf 3424567)) (node (node (lf 11208532131) (lf 8412553061706957799468) (lf 11208532131) (lf 11208532131)) (node (lf 99740291233317385788735498) (lf 128658162139236) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136904835916005) (lf 118760007991384) (lf 136904835916005) (lf 136904835916005)) (lf 3391851)) (node (node (lf 1062944631225090188) (lf 7822320307239519846454) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 990910679573217476) (lf 1130512369261789222) (lf 990910679573217476) (lf 990910679573217476)) (lf 1728691) (lf 963870381587218443))) (node (node (node (lf 9740061023700435124228) (lf 8043645193033766928412) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 105565935583414) (lf 8412616123096857378880) (lf 105565935583414) (lf 105565935583414)) (node (lf 6241869853) (lf 972881982512627724) (lf 6241869853) (lf 6241869853)) (lf 3211535)) (node (node (lf 14497022102) (lf 981890277923356712) (lf 14497022102) (lf 14497022102)) (node (lf 126458200121538) (lf 8634058127770183745620) (lf 126458200121538) (lf 126458200121538)) (node (lf 15504007331) (lf 936857579513495584) (lf 15504007331) (lf 15504007331)) (lf 3195205)) (node (node (lf 1026915284114751620) (lf 109962706092076) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 990906280788394124) (lf 137998104789004) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 61030076604459) (lf 909835989131280454) (lf 61030076604459) (lf 61030076604459)) (lf 3408249)) (node (node (lf 11215908654132547092496) (lf 8412679167994082541622) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 119311441649815) (lf 1130512369932877872) (lf 119311441649815) (lf 119311441649815)) (lf 16712130775) (lf 13422362631))) (node (node (node (lf 11610988677) (lf 8412670146501176623132) (lf 11610988677) (lf 11610988677)) (node (lf 5033746499) (lf 9150548936441364922432) (lf 5033746499) (lf 5033746499)) (node (lf 53332690034775) (lf 1044953867785797652) (lf 53332690034775) (lf 53332690034775)) (lf 3195163)) (node (node (lf 18143888236565) (lf 1008926169741606952) (lf 18143888236565) (lf 18143888236565)) (node (lf 48933166948361) (lf 9150566962934502342742) (lf 48933166948361) (lf 48933166948361)) (node (lf 1062977070777794724) (lf 891813892429758502) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3260753)) (node (node (lf 10920940888539839889416) (lf 8486484153190006341676) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 1513262256791076936) (lf 1130494776001740822) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 7315693613) (lf 8560226106682844512324) (lf 7315693613) (lf 7315693613)) (lf 3383707)) (node (node (lf 12550824099) (lf 9150611981338590085174) (lf 12550824099) (lf 12550824099)) (node (lf 53332287332425) (lf 138003609010270) (lf 53332287332425) (lf 53332287332425)) (lf 1153058410315055288) (lf 15301640199)))) (node (node (node (node (lf 548883) (lf 8264916049926136627228) (lf 548883) (lf 548883)) (node (lf 12953526455) (lf 8043735281518988918842) (lf 12953526455) (lf 12953526455)) (node (lf 14564368585) (lf 104465953783816) (lf 14564368585) (lf 14564368585)) (lf 25636552798)) (node (node (lf 1204243) (lf 8634103132980131954716) (lf 1204243) (lf 1204243)) (node (lf 14295802051) (lf 8043735289215570313288) (lf 14295802051) (lf 14295802051)) (node (lf 53332690018337) (lf 1071961174986047510) (lf 53332690018337) (lf 53332690018337)) (lf 3195179)) (node (node (lf 6375596055) (lf 8043600165833586163756) (lf 6375596055) (lf 6375596055)) (node (lf 128107132035209) (lf 126458467762266) (lf 128107132035209) (lf 128107132035209)) (node (lf 9076843046387410583718) (lf 104465954111536) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3440993)) (node (node (lf 24741897609229) (lf 8633913996089433210934) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698569923) (lf 138000118136864) (lf 14698569923) (lf 14698569923)) (lf 811059) (lf 327691))) (node (node (node (lf 4630814725) (lf 7084387479601361141788) (lf 4630814725) (lf 4630814725)) (node (lf 1126004372998078634) (lf 123157785346106) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 12765570287405265141786) (lf 8560226073697495678984) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3383707)) (node (node (lf 1237015) (lf 1053942375476805672) (lf 1237015) (lf 1237015)) (node (lf 98530627489893313900199942) (lf 125357748158536) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1153045214564909264) (lf 891809487940616224) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3440955)) (node (node (lf 15235080355) (lf 7379562415175108132908) (lf 15235080355) (lf 15235080355)) (node (lf 129207314768067) (lf 136354877866086) (lf 129207314768067) (lf 129207314768067)) (node (lf 1117020816129425608) (lf 936856486981271620) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3195245)) (node (node (lf 1564849) (lf 109963377180726) (lf 1564849) (lf 1564849)) (node (lf 120960776315076) (lf 1130525563401519142) (lf 120960776315076) (lf 120960776315076)) (lf 958549) (lf 12214255627))) (node (node (node (lf 13490004101) (lf 105563585773596) (lf 13490004101) (lf 13490004101)) (node (lf 175926223011872) (lf 8043735284817523802176) (lf 175926223011872) (lf 175926223011872)) (node (lf 12839366271999406669852) (lf 8781623033578455236620) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3326223)) (node (node (lf 50031738740763) (lf 981894675969933352) (lf 50031738740763) (lf 50031738740763)) (node (lf 57729259987013) (lf 8634085149367948017748) (lf 57729259987013) (lf 57729259987013)) (node (lf 59930162520133) (lf 1044957166320730144) (lf 59930162520133) (lf 59930162520133)) (lf 3211591)) (node (node (lf 10846928731713944436742) (lf 8265096202707324796972) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1062970472298741900) (lf 1130512367516958732) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 13355929156955920744490) (lf 972888582937837642) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3506553)) (node (node (lf 12886352044) (lf 8265123229802647207990) (lf 12886352044) (lf 12886352044)) (node (lf 9076798002144061571270) (lf 1130531061630828592) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16577650871) (lf 981902372551442443))) (node (node (node (lf 253969) (lf 9150539909450900865052) (lf 253969) (lf 253969)) (node (lf 15235326147) (lf 8634058116775067467840) (lf 15235326147) (lf 15235326147)) (node (lf 6510338127) (lf 828753600967917590) (lf 6510338127) (lf 6510338127)) (lf 3391773)) (node (node (lf 15944730714125) (lf 14630469672) (lf 15944730714125) (lf 15944730714125)) (node (lf 57729796874249) (lf 9150593984532266614870) (lf 57729796874249) (lf 57729796874249)) (node (lf 57731273252903) (lf 999900283486847014) (lf 57731273252903) (lf 57731273252903)) (lf 3424597)) (node (node (lf 58827831877675) (lf 8412724198492798189612) (lf 58827831877675) (lf 58827831877675)) (node (lf 12396644407632502259728) (lf 1130514567211335702) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 15906726061) (lf 7969930297422576746566) (lf 15906726061) (lf 15906726061)) (lf 3506559)) (node (node (lf 1507506) (lf 9150639002936354357302) (lf 1507506) (lf 1507506)) (node (lf 12691792317210438565960) (lf 1130522266879852612) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 2056411) (lf 15704342539)))) (node (node (node (node (lf 1335429) (lf 9150359765465805717532) (lf 1335429) (lf 1335429)) (node (lf 16711622839) (lf 8043744288718243676218) (lf 16711622839) (lf 16711622839)) (node (lf 16711950553) (lf 1044936277747367944) (lf 16711950553) (lf 16711950553)) (lf 141303889002688)) (node (node (lf 5570256915) (lf 128653330300956) (lf 5570256915) (lf 5570256915)) (node (lf 15369576645) (lf 9150539933640156676168) (lf 15369576645) (lf 15369576645)) (node (lf 12986944728738600517664) (lf 104463939665946) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3326251)) (node (node (lf 10625612834976808796176) (lf 100067101294636) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 8560226109437932765320) (lf 136354072559706) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66527500755045) (lf 7969885249331675054128) (lf 66527500755045) (lf 66527500755045)) (lf 3375461)) (node (node (lf 90673421238059478307651596) (lf 7896071254737473241142) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 46734814781461) (lf 138002265882656) (lf 46734814781461) (lf 46734814781461)) (lf 2023651) (lf 954857684640038923))) (node (node (node (lf 11074117765) (lf 8043618171436002656284) (lf 11074117765) (lf 11074117765)) (node (lf 4362575931) (lf 8634112156672061128762) (lf 4362575931) (lf 4362575931)) (node (lf 9224371956933029675210) (lf 828747003226963980) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3293449)) (node (node (lf 14429905047) (lf 981886979388424232) (lf 14429905047) (lf 14429905047)) (node (lf 118210990497987) (lf 136352864600136) (lf 118210990497987) (lf 118210990497987)) (node (lf 7181475939) (lf 12752191520) (lf 7181475939) (lf 7181475939)) (lf 3350935)) (node (node (lf 55528357437477) (lf 8265006130714777223212) (lf 55528357437477) (lf 55528357437477)) (node (lf 13624713357) (lf 137997836353544) (lf 13624713357) (lf 13624713357)) (node (lf 136355080077512) (lf 1044943977549987910) (lf 136355080077512) (lf 136355080077512)) (lf 3342703)) (node (node (lf 1958059) (lf 8265096208204882935862) (lf 1958059) (lf 1958059)) (node (lf 52232775720983) (lf 1130512369530224682) (lf 52232775720983) (lf 52232775720983)) (lf 8121147447) (lf 12482723847))) (node (node (node (lf 352267) (lf 8043681221830785957916) (lf 352267) (lf 352267)) (node (lf 141300197744825) (lf 8634031095177303195712) (lf 141300197744825) (lf 141300197744825)) (node (lf 14832853149) (lf 12348293140) (lf 14832853149) (lf 14832853149)) (lf 3277077)) (node (node (lf 120409073885339) (lf 981901273039798312) (lf 120409073885339) (lf 120409073885339)) (node (lf 44535120453641) (lf 125358553464916) (lf 44535120453641) (lf 44535120453641)) (node (lf 107598678076771388835266596) (lf 104465954013220) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3342663)) (node (node (lf 26940786663461) (lf 116559775957036) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449747535) (lf 16844587028) (lf 7449747535) (lf 7449747535)) (node (lf 129207851638955) (lf 999917877283504216) (lf 129207851638955) (lf 129207851638955)) (lf 3375485)) (node (node (lf 3691405331) (lf 9150566945342316298294) (lf 3691405331) (lf 3691405331)) (node (lf 9076798002144061472918) (lf 138001998348358) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1693419988264583256) (lf 1008926169741606923))) (node (node (node (lf 647199) (lf 8265123215508996046876) (lf 647199) (lf 647199)) (node (lf 8338874188302428700867) (lf 8634085138372831739968) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6376087583) (lf 7231916392896497319958) (lf 6376087583) (lf 6376087583)) (lf 3178785)) (node (node (lf 85837127663781805736280076) (lf 15033172008) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 128106595147973) (lf 126458199326806) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108608643239) (lf 8191246172719034187814) (lf 128108608643239) (lf 128108608643239)) (lf 3178841)) (node (node (lf 10994736881380117200906) (lf 8486529189186280128556) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 5839167571) (lf 1130494776270176282) (lf 5839167571) (lf 5839167571)) (node (lf 1957999) (lf 8560289158177139441734) (lf 1957999) (lf 1957999)) (lf 864776894657298443)) (node (node (lf 30239992635415) (lf 7896071256936496496698) (lf 30239992635415) (lf 30239992635415)) (node (lf 136903762043093) (lf 1130525565549002822) (lf 136903762043093) (lf 136903762043093)) (lf 892989) (lf 1008892084880736284))))) (node (node (node (node (node (lf 155653) (lf 6715389547731715719196) (lf 155653) (lf 155653)) (node (lf 1396180759362191382) (lf 105565599039546) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 136903762043081) (lf 1130534361910591562) (lf 136903762043081) (lf 136903762043081)) (lf 2056413)) (node (node (lf 5435957261) (lf 9150566931048665137180) (lf 5435957261) (lf 5435957261)) (node (lf 55530236715013) (lf 125357211287616) (lf 55530236715013) (lf 55530236715013)) (node (lf 15034212570) (lf 104465953898518) (lf 15034212570) (lf 15034212570)) (lf 3162407)) (node (node (lf 120956816408716) (lf 15704342568) (lf 120956816408716) (lf 120956816408716)) (node (lf 128106595147913) (lf 123159932829786) (lf 128106595147913) (lf 128106595147913)) (node (lf 131407143526599) (lf 936853187506864170) (lf 131407143526599) (lf 131407143526599)) (lf 3490139)) (node (node (lf 15772115115) (lf 9150638997438796218412) (lf 15772115115) (lf 15772115115)) (node (lf 14430150867) (lf 1130511268944838682) (lf 14430150867) (lf 14430150867)) (node (lf 16040943847) (lf 8560289163674697580624) (lf 16040943847) (lf 16040943847)) (lf 100059182333963))) (node (node (node (lf 106663500726404) (lf 7896026204447548293148) (lf 106663500726404) (lf 106663500726404)) (node (lf 32439015923739) (lf 8265123232001670463546) (lf 32439015923739) (lf 32439015923739)) (node (lf 52232909905947) (lf 7674728314962298044424) (lf 52232909905947) (lf 52232909905947)) (lf 3252619)) (node (node (lf 14161240211) (lf 1035922479140667432) (lf 14161240211) (lf 14161240211)) (node (lf 15369674949) (lf 8412697192288196706376) (lf 15369674949) (lf 15369674949)) (node (lf 141302345490649) (lf 7969885237237047148570) (lf 141302345490649) (lf 141302345490649)) (lf 3178801)) (node (node (lf 2885984291) (lf 7896044227642150830124) (lf 2885984291) (lf 2885984291)) (node (lf 12175256455500754599946) (lf 9150639026026098540640) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 66527500738601) (lf 107764891713604) (lf 66527500738601) (lf 66527500738601)) (lf 3539301)) (node (node (lf 130303739076749) (lf 8633941017687197483062) (lf 130303739076749) (lf 130303739076749)) (node (lf 102762974726248130400632852) (lf 138001058676774) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2056371) (lf 11543085067))) (node (node (node (lf 319495) (lf 7379562406379015110684) (lf 319495) (lf 319495)) (node (lf 4094009373) (lf 7822320312737077985344) (lf 4094009373) (lf 4094009373)) (node (lf 1810525) (lf 104465953816588) (lf 1810525) (lf 1810525)) (lf 3260685)) (node (node (lf 14564139145) (lf 12482723880) (lf 14564139145) (lf 14564139145)) (node (lf 126457260597442) (lf 9150548947436481200212) (lf 126457260597442) (lf 126457260597442)) (node (lf 15369789603) (lf 122058542137376) (lf 15369789603) (lf 15369789603)) (lf 3506497)) (node (node (lf 15369347237) (lf 7896107278036934131756) (lf 15369347237) (lf 15369347237)) (node (lf 15906513037) (lf 1130514566271811592) (lf 15906513037) (lf 15906513037)) (node (lf 59930565173291) (lf 1044953873154637912) (lf 59930565173291) (lf 59930565173291)) (lf 3539315)) (node (node (lf 35737416605737) (lf 9150539923744552026166) (lf 35737416605737) (lf 35737416605737)) (node (lf 103367511405016791359471638) (lf 138001058758704) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 7986798647) (lf 1008911876090232843))) (node (node (node (lf 9887652990688889487364) (lf 7896161312436369653788) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1597507) (lf 8412679173491640680512) (lf 1597507) (lf 1597507)) (node (lf 14832803997) (lf 118760007204884) (lf 14832803997) (lf 14832803997)) (lf 3277079)) (node (node (lf 981886983818403986) (lf 1053959967663112232) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 57729796874309) (lf 8412697199984778100822) (lf 57729796874309) (lf 57729796874309)) (node (lf 1062977070778040516) (lf 8560081975002093977638) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3178833)) (node (node (lf 26940786647049) (lf 117659287601196) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449731143) (lf 138003608223764) (lf 7449731143) (lf 7449731143)) (node (lf 1941613) (lf 7969885260326791331908) (lf 1941613) (lf 1941613)) (lf 3506557)) (node (node (lf 12550856883) (lf 9150593966940080570422) (lf 12550856883) (lf 12550856883)) (node (lf 53332287348809) (lf 138002266832970) (lf 53332287348809) (lf 53332287348809)) (lf 141303956054201) (lf 1026943867054456843)))) (node (node (node (node (lf 286731) (lf 7822194192156302082076) (lf 286731) (lf 286731)) (node (lf 9076653869361651925142) (lf 109963645616186) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136904298930389) (lf 828752500516749320) (lf 136904298930389) (lf 136904298930389)) (lf 140754267504860)) (node (node (lf 3288604689) (lf 123155772080156) (lf 3288604689) (lf 3288604689)) (node (lf 13490495683) (lf 9150639008433912496192) (lf 13490495683) (lf 13490495683)) (node (lf 53332690051161) (lf 936853186164686870) (lf 53332690051161) (lf 53332690051161)) (lf 3326247)) (node (node (lf 6375612447) (lf 7084369473998944649260) (lf 6375612447) (lf 6375612447)) (node (lf 119310502109321) (lf 125358956118106) (lf 119310502109321) (lf 119310502109321)) (node (lf 9076870068535266394310) (lf 7674755355251759988778) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3277151)) (node (node (lf 26941055131685) (lf 7822257256844736544822) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698602707) (lf 1130525562596212762) (lf 14698602707) (lf 14698602707)) (node (lf 974931) (lf 8781695136252470034526) (lf 974931) (lf 974931)) (lf 123151745089547))) (node (node (node (lf 1409392645) (lf 8486322014807327686684) (lf 1409392645) (lf 1409392645)) (node (lf 11584825526706189451290) (lf 9150566947541339553850) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 12765570287955625000986) (lf 7969885227341442498568) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3449251)) (node (node (lf 1243008891726479364) (lf 981884780365135912) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 8412670170696942895236) (lf 8634085142770878251080) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1013431976714764496) (lf 792726996127137824) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3522871)) (node (node (lf 11476967587) (lf 8633913990591875072044) (lf 11476967587) (lf 11476967587)) (node (lf 14698504387) (lf 9150639028225121796196) (lf 14698504387) (lf 14698504387)) (node (lf 128108608659657) (lf 122058542874718) (lf 128108608659657) (lf 128108608659657)) (lf 3457387)) (node (node (lf 1062946280693858444) (lf 7896107283534492270646) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 120960776315090) (lf 1130514568285077542) (lf 120960776315090) (lf 120960776315090)) (lf 1126035161941164210) (lf 981884780365135883))) (node (node (node (lf 9740205138888510980100) (lf 8265006121918684200988) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1581121) (lf 109964048269376) (lf 1581121) (lf 1581121)) (node (lf 6510321749) (lf 999903580276899852) (lf 6510321749) (lf 6510321749)) (lf 3244303)) (node (node (lf 14497022088) (lf 1026926274868150312) (lf 14497022088) (lf 14497022088)) (node (lf 1646665) (lf 119860995244116) (lf 1646665) (lf 1646665)) (node (lf 15772442819) (lf 972891874627551264) (lf 15772442819) (lf 15772442819)) (lf 3227973)) (node (node (lf 1368103) (lf 9150485875051465343020) (lf 1368103) (lf 1368103)) (node (lf 1062963874826322060) (lf 1130496974353940492) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 58830516477995) (lf 936857586895552582) (lf 58830516477995) (lf 58830516477995)) (lf 3424633)) (node (node (lf 1369121227708629008) (lf 8634040096878999814198) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 118211661586583) (lf 1130514568956166192) (lf 118211661586583) (lf 118211661586583)) (lf 16712130743) (lf 13422362635))) (node (node (node (lf 11611119757) (lf 8486457122796149047324) (lf 11611119757) (lf 11611119757)) (node (lf 13356277955) (lf 8265123235300205346880) (lf 13356277955) (lf 13356277955)) (node (lf 53332690034767) (lf 855768601662275606) (lf 53332690034767) (lf 53332690034767)) (lf 3244315)) (node (node (lf 18143888236557) (lf 1026940568519524392) (lf 18143888236557) (lf 18143888236557)) (node (lf 57729259970569) (lf 8412724221582542372950) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892455) (lf 909828290939273254) (lf 1892455) (lf 1892455)) (lf 3293521)) (node (node (lf 10920940892388331929608) (lf 8634058105779951190060) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 12396644407632502259728) (lf 1130496975025029142) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1639370194860933164) (lf 8560262135479863541828) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3408255)) (node (node (lf 12550824083) (lf 8634112154473037873206) (lf 12550824083) (lf 12550824083)) (node (lf 66526963769429) (lf 138004280098920) (lf 66526963769429) (lf 66526963769429)) (lf 1121531562716496056) (lf 15301640203)))) (node (node (node (node (lf 548899) (lf 8412490002516081475612) (lf 548899) (lf 548899)) (node (lf 1515703) (lf 8265096210403906191418) (lf 1515703) (lf 1515703)) (node (lf 16711885013) (lf 882806691161735176) (lf 16711885013) (lf 16711885013)) (lf 17249018081)) (node (node (lf 1543675923) (lf 125354795368476) (lf 1543675923) (lf 1543675923)) (node (lf 15369543875) (lf 8265096218100487585864) (lf 15369543875) (lf 15369543875)) (node (lf 53332689952801) (lf 8191327228716233981974) (lf 53332689952801) (lf 53332689952801)) (lf 3244331)) (node (node (lf 35736342749213) (lf 8264961094718503436332) (lf 35736342749213) (lf 35736342749213)) (node (lf 128107668906121) (lf 9150621008329054142554) (lf 128107668906121) (lf 128107668906121)) (node (lf 9076870068535266164902) (lf 1044936280431722544) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3490145)) (node (node (lf 26941055082509) (lf 102266795671606) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698569875) (lf 138000520839200) (lf 14698569875) (lf 14698569875)) (lf 679987) (lf 819749693805658123))) (node (node (node (lf 9463472261) (lf 7379535384781250838556) (lf 9463472261) (lf 9463472261)) (node (lf 1126004372998078618) (lf 9150593969139103825978) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 122610245066907) (lf 8560262102494514708488) (lf 122610245066907) (lf 122610245066907)) (lf 3178761)) (node (node (lf 10256632915856606773254) (lf 12214255656) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 98531217785703672605851654) (lf 126457259802696) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1153045214430691536) (lf 909823886718533664) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3473723)) (node (node (lf 8338730055520019054755) (lf 7822284272944942678060) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 128657491845314) (lf 136355146301546) (lf 128657491845314) (lf 128657491845314)) (node (lf 136355080093924) (lf 972885284000301124) (lf 136355080093924) (lf 136355080093924)) (lf 3244399)) (node (node (lf 1958065) (lf 9150485880549023481910) (lf 1958065) (lf 1958065)) (node (lf 1761367) (lf 1130500274902138922) (lf 1761367) (lf 1761367)) (lf 991351) (lf 864793387331960843))) (node (node (node (lf 13422895236) (lf 9150449837458353291292) (lf 13422895236) (lf 13422895236)) (node (lf 1441187618913386528) (lf 8265096213702441074752) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 15101305051) (lf 792716001010696212) (lf 15101305051) (lf 15101305051)) (lf 3178773)) (node (node (lf 85232590831888008332066826) (lf 13422362664) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 40136939708425) (lf 123159530176596) (lf 40136939708425) (lf 40136939708425)) (node (lf 107598678076773038304280644) (lf 828753601907441700) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3227975)) (node (node (lf 10847144904496058220550) (lf 8412670155297269645356) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5436465227) (lf 1130514566540247052) (lf 5436465227) (lf 5436465227)) (node (lf 13355938164155175485482) (lf 972891881472720976) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3539321)) (node (node (lf 1466419) (lf 8412697182392592056374) (lf 1466419) (lf 1466419)) (node (lf 8191327264458147414166) (lf 1071953476190060592) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2039929) (lf 1008923970718318603))) (node (node (node (lf 647185) (lf 8265105201110486532124) (lf 647185) (lf 647185)) (node (lf 13624729795) (lf 119859653066816) (lf 13624729795) (lf 13624729795)) (node (lf 6510338079) (lf 855777397755428886) (lf 6510338079) (lf 6510338079)) (lf 3473693)) (node (node (lf 18143888187405) (lf 1117012562409111592) (lf 18143888187405) (lf 18143888187405)) (node (lf 57730333745161) (lf 8634103164865969160278) (lf 57730333745161) (lf 57730333745161)) (node (lf 61029808136231) (lf 1044936279760633894) (lf 61029808136231) (lf 61029808136231)) (lf 3490133)) (node (node (lf 10994520700901422022666) (lf 8634085127377715462188) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 15101206729) (lf 1130517865746268182) (lf 15101206729) (lf 15101206729)) (node (lf 1941733) (lf 8560226107782356140102) (lf 1941733) (lf 1941733)) (lf 3539327)) (node (node (lf 1458340) (lf 136351656640566) (lf 1458340) (lf 1458340)) (node (lf 12691900407449987481672) (lf 1130514570432561222) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 2056379) (lf 16643981323)))) (node (node (node (node (lf 1597573) (lf 6863008536317934354460) (lf 1597573) (lf 1597573)) (node (lf 1581241) (lf 8412679170193105797178) (lf 1581241) (lf 1581241)) (node (lf 16711885001) (lf 882809989696618504) (lf 16711885001) (lf 16711885001)) (lf 3187075)) (node (node (lf 10403111059) (lf 136349911810076) (lf 10403111059) (lf 10403111059)) (node (lf 13490495621) (lf 8265105225299742343240) (lf 13490495621) (lf 13490495621)) (node (lf 12986944728738600452128) (lf 828753601236353050) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3391789)) (node (node (lf 10625756950164884652048) (lf 9150404810258172526636) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 8560262142083443769480) (lf 125359358771296) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 57731273498665) (lf 8560181059691454447664) (lf 57731273498665) (lf 57731273498665)) (lf 3391845)) (node (node (lf 90673421238057828838834188) (lf 8043645207327418089526) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 51133264076869) (lf 138003608223776) (lf 51133264076869) (lf 51133264076869)) (lf 2023635) (lf 963864884028997643))) (node (node (node (lf 13221601413) (lf 8264979100320919928860) (lf 13221601413) (lf 13221601413)) (node (lf 4094124077) (lf 126456320278586) (lf 4094124077) (lf 4094124077)) (node (lf 9224371956933029675162) (lf 101164465258508) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3326217)) (node (node (lf 117659959222418) (lf 1008908577555300392) (lf 117659959222418) (lf 117659959222418)) (node (lf 127007083520195) (lf 8265105231896812109908) (lf 127007083520195) (lf 127007083520195)) (node (lf 7181492323) (lf 108864402407456) (lf 7181492323) (lf 7181492323)) (lf 3375425)) (node (node (lf 11611185315) (lf 8412580083304722071596) (lf 11611185315) (lf 11611185315)) (node (lf 14832722061) (lf 1130494775062216712) (lf 14832722061) (lf 14832722061)) (node (lf 1925227) (lf 1071965575314260038) (lf 1925227) (lf 1925227)) (lf 3482023)) (node (node (lf 1564839) (lf 8412670160794827784246) (lf 1564839) (lf 1564839)) (node (lf 48934106488855) (lf 1130514568553513002) (lf 48934106488855) (lf 48934106488855)) (lf 974951) (lf 12482723851))) (node (node (node (lf 614411) (lf 8412616103305648078876) (lf 614411) (lf 614411)) (node (lf 106115624272048) (lf 116561118134336) (lf 106115624272048) (lf 106115624272048)) (node (lf 15101305045) (lf 101166210138132) (lf 15101305045) (lf 15101305045)) (lf 3326229)) (node (node (lf 120409073868947) (lf 1008922871206674472) (lf 120409073868947) (lf 120409073868947)) (node (lf 57730333745223) (lf 9150611997831264501844) (lf 57730333745223) (lf 57730333745223)) (node (lf 107598678076773038304034852) (lf 828755801064947750) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3162443)) (node (node (lf 22542605918217) (lf 9150539918246993887276) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302214727) (lf 137999849668628) (lf 5302214727) (lf 5302214727)) (node (lf 9224444023324234498250) (lf 1044953873557291096) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3391869)) (node (node (lf 1499315) (lf 8412724203990356328502) (lf 1499315) (lf 1499315)) (node (lf 1777753) (lf 138004682702958) (lf 1777753) (lf 1777753)) (lf 1693419988130267224) (lf 1026940568519524363))) (node (node (node (lf 9961593097067841011718) (lf 8412697168098940895260) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 1613893) (lf 123158187999296) (lf 1613893) (lf 1613893)) (node (lf 105784551419033653416149022) (lf 7305703369191469744150) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3211553)) (node (node (lf 121506572230797) (lf 1117015860944044072) (lf 121506572230797) (lf 121506572230797)) (node (lf 110514274869385) (lf 9150639020528540401750) (lf 110514274869385) (lf 110514274869385)) (node (lf 131407277777095) (lf 8560289140584953397286) (lf 131407277777095) (lf 131407277777095)) (lf 3227993)) (node (node (lf 12550774955) (lf 125355869110316) (lf 12550774955) (lf 12550774955)) (node (lf 6107603027) (lf 1130496975293464602) (lf 6107603027) (lf 6107603027)) (node (lf 7449960551) (lf 8781650087062056714310) (lf 7449960551) (lf 7449960551)) (lf 981870486713761803)) (node (node (lf 1396146124410372118) (lf 8043645209526441345082) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 14564384981) (lf 1130534361642156102) (lf 14564384981) (lf 14564384981)) (lf 761917) (lf 1026906483658653724))))) (node (node (node (node (node (lf 286725) (lf 6862963500321660567580) (lf 286725) (lf 286725)) (node (lf 105015777091735) (lf 9150449853951027707962) (lf 105015777091735) (lf 105015777091735)) (node (lf 14564384969) (lf 1130525566220091472) (lf 14564384969) (lf 14564384969)) (lf 2105581)) (node (node (lf 2214731785) (lf 8412724189696705167388) (lf 2214731785) (lf 2214731785)) (node (lf 55531042021381) (lf 9150611986836148224064) (lf 55531042021381) (lf 55531042021381)) (node (lf 15034212566) (lf 882809990636142614) (lf 15034212566) (lf 15034212566)) (lf 3227943)) (node (node (lf 14765236364) (lf 1117021358502264872) (lf 14765236364) (lf 14765236364)) (node (lf 119311039013061) (lf 9150593986731289870426) (lf 119311039013061) (lf 119311039013061)) (node (lf 127008828350631) (lf 972881984525893674) (lf 127008828350631) (lf 127008828350631)) (lf 3539291)) (node (node (lf 129205167022243) (lf 136350985551916) (lf 129205167022243) (lf 129205167022243)) (node (lf 14698586323) (lf 1130512368456482842) (lf 14698586323) (lf 14698586323)) (node (lf 16040935654) (lf 8781695128555888640080) (lf 16040935654) (lf 16040935654)) (lf 102258474024971))) (node (node (node (lf 872488965) (lf 8043600157037493141532) (lf 872488965) (lf 872488965)) (node (lf 1414163272303001642) (lf 8412697184591615311930) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 52232909840411) (lf 7969876220142187741192) (lf 52232909840411) (lf 52232909840411)) (lf 3260675)) (node (node (lf 945853788618670227) (lf 11543085096) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 14295801989) (lf 119860189937736) (lf 14295801989) (lf 14295801989)) (node (lf 141302345490641) (lf 8191327230915257237530) (lf 141302345490641) (lf 141302345490641)) (lf 3359031)) (node (node (lf 2886000675) (lf 8043618180232095678508) (lf 2886000675) (lf 2886000675)) (node (lf 12175328513094792527882) (lf 136354475212896) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 57731139051561) (lf 108864403341382) (lf 57731139051561) (lf 57731139051561)) (lf 3359079)) (node (node (lf 1062946280693907620) (lf 105565330604086) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 102762974726248130400518164) (lf 138001461329958) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1859795) (lf 837769590141796363))) (node (node (node (lf 581639) (lf 7822284264148849655836) (lf 581639) (lf 581639)) (node (lf 12953575611) (lf 7896107289032050409536) (lf 12953575611) (lf 12953575611)) (node (lf 6510321755) (lf 891817189219811340) (lf 6510321755) (lf 6510321755)) (lf 3326221)) (node (node (lf 12349259912) (lf 954868679756480552) (lf 12349259912) (lf 12349259912)) (node (lf 1035945575462789314) (lf 8265123246295321624660) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15772475619) (lf 127556100358176) (lf 15772475619) (lf 15772475619)) (lf 3522881)) (node (node (lf 125905692565637) (lf 8265042159511796252716) (lf 125905692565637) (lf 125905692565637)) (node (lf 15906414733) (lf 137998104690700) (lf 15906414733) (lf 15906414733)) (node (lf 59930564976683) (lf 891820491110137924) (lf 59930564976683) (lf 59930564976683)) (lf 3252619)) (node (node (lf 35737416605713) (lf 8043744286519220420662) (lf 35737416605713) (lf 35737416605713)) (node (lf 122610110881991) (lf 138001461411888) (lf 122610110881991) (lf 122610110881991)) (lf 7986667575) (lf 12885426187))) (node (node (node (lf 95118293049477) (lf 8043735265026314502172) (lf 95118293049477) (lf 95118293049477)) (node (lf 4765294659) (lf 8634040102376557953088) (lf 4765294659) (lf 4765294659)) (node (lf 1810589) (lf 127556100358164) (lf 1810589) (lf 1810589)) (lf 3293463)) (node (node (lf 119859250946194) (lf 14362001448) (lf 119859250946194) (lf 119859250946194)) (node (lf 44535120437257) (lf 8634058128869695373398) (lf 44535120437257) (lf 44535120437257)) (node (lf 1062977070778040484) (lf 104465954029606) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3211601)) (node (node (lf 57727649128457) (lf 9150548925446248644652) (lf 57727649128457) (lf 57727649128457)) (node (lf 7449862223) (lf 1130488178931875862) (lf 7449862223) (lf 7449862223)) (node (lf 7315742821) (lf 8560181070686570725444) (lf 7315742821) (lf 7315742821)) (lf 3539325)) (node (node (lf 12282388643) (lf 8634103147273783115830) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769431) (lf 138002669486160) (lf 66526963769431) (lf 66526963769431)) (lf 1153058410315186392) (lf 15033171979)))) (node (node (node (node (lf 548875) (lf 7895981168451274506268) (lf 548875) (lf 548875)) (node (lf 9076626847213796245654) (lf 9150485882748046737466) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101272277) (lf 828753600028393480) (lf 15101272277) (lf 15101272277)) (lf 210014640652382)) (node (node (lf 5436088337) (lf 9150593952646429409308) (lf 5436088337) (lf 5436088337)) (node (lf 117111478853827) (lf 136352327729216) (lf 117111478853827) (lf 117111478853827)) (node (lf 53332690051105) (lf 972881983183716374) (lf 53332690051105) (lf 53332690051105)) (lf 3424553)) (node (node (lf 2080595991) (lf 7379517379178834346028) (lf 2080595991) (lf 2080595991)) (node (lf 128106595131529) (lf 9150612001129799385178) (lf 128106595131529) (lf 128106595131529)) (node (lf 9076870068535266394278) (lf 7969903260431649685546) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3318163)) (node (node (lf 26941055131661) (lf 8043618185729653817398) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430134467) (lf 1130534358689366042) (lf 14430134467) (lf 14430134467)) (lf 974899) (lf 125351036780555))) (node (node (node (lf 4630618117) (lf 100066027552796) (lf 4630618117) (lf 4630618117)) (node (lf 1414162721943142426) (lf 8412724206189379584058) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 12765570287955624935450) (lf 8560181037701221892104) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3514795)) (node (node (lf 10182981046450943836164) (lf 1008906378532012072) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1630279) (lf 123158724870216) (lf 1630279) (lf 1630279)) (node (lf 1153045214564942040) (lf 909820588183601184) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3359035)) (node (node (lf 12013838499) (lf 102266124582956) (lf 12013838499) (lf 12013838499)) (node (lf 15772246211) (lf 136354743648356) (lf 15772246211) (lf 15772246211)) (node (lf 136904835915977) (lf 127556101013608) (lf 136904835915977) (lf 136904835915977)) (lf 3506539)) (node (node (lf 1450155) (lf 8043681236124437119030) (lf 1450155) (lf 1450155)) (node (lf 118761551708356) (lf 1130517866820010022) (lf 118761551708356) (lf 118761551708356)) (lf 991349) (lf 1008906378532012043))) (node (node (node (lf 79791760605864921497911300) (lf 8412580074508629049372) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 35738221944865) (lf 9150485886046581620800) (lf 35738221944865) (lf 35738221944865)) (node (lf 6510321693) (lf 1044939576550686732) (lf 6510321693) (lf 6510321693)) (lf 3260687)) (node (node (lf 1269787) (lf 12885426216) (lf 1269787) (lf 1269787)) (node (lf 44535120453701) (lf 9150566961834990714964) (lf 44535120453701) (lf 44535120453701)) (node (lf 15772442787) (lf 1044949469739221024) (lf 15772442787) (lf 15772442787)) (lf 3342661)) (node (node (lf 30239321546787) (lf 7896161321232462676012) (lf 30239321546787) (lf 30239321546787)) (node (lf 1062970472298791052) (lf 1130500272888872972) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 13355938164705535475786) (lf 1044943977952641094) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3449251)) (node (node (lf 1369129474381381648) (lf 117659958689846) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 122609976533143) (lf 1130517867491098672) (lf 122609976533143) (lf 122609976533143)) (lf 16577781975) (lf 1053958868151468043))) (node (node (node (lf 94568470126724) (lf 8634031075386093895708) (lf 94568470126724) (lf 94568470126724)) (node (lf 13624713411) (lf 8412697187890150195264) (lf 13624713411) (lf 13624713411)) (node (lf 6510338139) (lf 104463671230486) (lf 6510338139) (lf 6510338139)) (lf 3277083)) (node (node (lf 33537319477275) (lf 1035947767908483112) (lf 33537319477275) (lf 33537319477275)) (node (lf 57730333810761) (lf 8634085150467459645526) (lf 57730333810761) (lf 57730333810761)) (node (lf 61029942616135) (lf 936849888703545382) (lf 61029942616135) (lf 61029942616135)) (lf 3342673)) (node (node (lf 10920940892388331913224) (lf 119858310889516) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1513254010252492816) (lf 1130500273559961622) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 15906726117) (lf 7969903275824812474438) (lf 15906726117) (lf 15906726117)) (lf 3441023)) (node (node (lf 12416606373) (lf 126456051843126) (lf 12416606373) (lf 12416606373)) (node (lf 66526426865737) (lf 138004682752110) (lf 66526426865737) (lf 66526426865737)) (lf 1153058409375531192) (lf 15435874315)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8633850931400998748188) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16711622839) (lf 8412670162993851039802) (lf 16711622839) (lf 16711622839)) (node (lf 136904298930377) (lf 891813890416492552) (lf 136904298930377) (lf 136904298930377)) (lf 17249018049)) (node (node (lf 1812111379) (lf 8634112140179386712092) (lf 1812111379) (lf 1812111379)) (node (lf 125908377182403) (lf 8412670170690432434248) (lf 125908377182403) (lf 125908377182403)) (node (lf 53332287299617) (lf 8560262110191096102934) (lf 53332287299617) (lf 53332287299617)) (lf 3260715)) (node (node (lf 35736342732817) (lf 8412535047308448284716) (lf 35736342732817) (lf 35736342732817)) (node (lf 8560262142083443769540) (lf 128657491050586) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9076870067985174806694) (lf 936853187909517360) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3514795)) (node (node (lf 90671650296583557193433100) (lf 9150422830154240180278) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1744981) (lf 16845881376) (lf 1744981) (lf 1744981)) (lf 13651122103079349665842) (lf 837764092583575563))) (node (node (node (lf 11074084997) (lf 7822257242551085383708) (lf 11074084997) (lf 11074084997)) (node (lf 1126004372998013082) (lf 8634103149472806371386) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 122610245001371) (lf 101164465160204) (lf 122610245001371) (lf 122610245001371)) (lf 3211529)) (node (node (lf 10256777031044682629126) (lf 1116992771199516712) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 98531217821735768226848774) (lf 128656283091016) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1859683) (lf 936845484885409824) (lf 1859683) (lf 1859683)) (lf 3506491)) (node (node (lf 1351717) (lf 7896071249239915102252) (lf 1351717) (lf 1351717)) (node (lf 14027415749) (lf 16845881461) (lf 14027415749) (lf 14027415749)) (node (lf 128108541542600) (lf 1044942878038360132) (lf 128108541542600) (lf 128108541542600)) (lf 3285391)) (node (node (lf 1400999) (lf 7896161326730020814902) (lf 1400999) (lf 1400999)) (node (lf 52232775721043) (lf 138001461362730) (lf 52232775721043) (lf 52232775721043)) (lf 8121147495) (lf 981886979388424203))) (node (node (node (lf 106507) (lf 7822320292945868685340) (lf 106507) (lf 106507)) (node (lf 1441187618913386528) (lf 8412670166292385923136) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 14832853205) (lf 104463671148564) (lf 14832853205) (lf 14832853205)) (lf 3195157)) (node (node (lf 102814874558611) (lf 1117002666804314152) (lf 102814874558611) (lf 102814874558611)) (node (lf 48933703852103) (lf 9150593983432754987092) (lf 48933703852103) (lf 48933703852103)) (node (lf 107598678076773038304280612) (lf 828759099465662500) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3260743)) (node (node (lf 10847144912192706764806) (lf 8486457131592242069548) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 5436465223) (lf 1130525561656688652) (lf 5436465223) (lf 5436465223)) (node (lf 130307900137643) (lf 999913479236993104) (lf 130307900137643) (lf 130307900137643)) (lf 3187075)) (node (node (lf 3959873587) (lf 8634058111277509328950) (lf 3959873587) (lf 3959873587)) (node (lf 9076798002144061571222) (lf 1130534360165761072) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 13872496543863466164312) (lf 1053959967663112203))) (node (node (node (lf 253963) (lf 8412679153700431380508) (lf 253963) (lf 253963)) (node (lf 14161600707) (lf 9150566950839874437184) (lf 14161600707) (lf 14161600707)) (node (lf 6376087639) (lf 7453250300183650320406) (lf 6376087639) (lf 6376087639)) (lf 3490077)) (node (node (lf 33537319477269) (lf 1026943867054456872) (lf 33537319477269) (lf 33537319477269)) (node (lf 114912455614661) (lf 125358687682646) (lf 114912455614661) (lf 114912455614661)) (node (lf 108203214782563847118798886) (lf 1071957877524906022) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3359063)) (node (node (lf 10994736873683535806474) (lf 123156845821996) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 15034097864) (lf 1130534358420930582) (lf 15034097864) (lf 15034097864)) (node (lf 15906676909) (lf 8560262136579375169606) (lf 15906676909) (lf 15906676909)) (lf 819740897712504843)) (node (node (lf 1507492) (lf 7379562422871689527354) (lf 1507492) (lf 1507492)) (node (lf 123709622509781) (lf 1130517868967493702) (lf 123709622509781) (lf 123709622509781)) (lf 958573) (lf 819740897712603164)))) (node (node (node (node (lf 1335443) (lf 7084369465202851627036) (lf 1335443) (lf 1335443)) (node (lf 16711688377) (lf 8634040099078023069754) (lf 16711688377) (lf 16711688377)) (node (lf 9150593986187843240136) (lf 891817188951375880) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 3195139)) (node (node (lf 12013723795) (lf 954857684640038952) (lf 12013723795) (lf 12013723795)) (node (lf 125908377215173) (lf 8412679177889687191624) (lf 125908377215173) (lf 125908377215173)) (node (lf 12986944727638820388896) (lf 104465953931290) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3457325)) (node (node (lf 10625756967207516225552) (lf 7084387488397454164012) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 8560262142083443753096) (lf 9150612004428334268512) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 66527500755017) (lf 8560226095687728234544) (lf 66527500755017) (lf 66527500755017)) (lf 3424613)) (node (node (lf 90673421238059478307602444) (lf 8265006136212335362102) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 48933972254741) (lf 138001461313572) (lf 48933972254741) (lf 48933972254741)) (lf 2023603) (lf 981879282806915083))) (node (node (node (lf 13221798021) (lf 8412553052910864777244) (lf 13221798021) (lf 13221798021)) (node (lf 4094124061) (lf 128655343566906) (lf 4094124061) (lf 4094124061)) (node (lf 9224371956933029609626) (lf 1071933684510359564) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3178765)) (node (node (lf 12416376969) (lf 1026922976333217832) (lf 12416376969) (lf 12416376969)) (node (lf 127008023060679) (lf 8412679184486756958292) (lf 127008023060679) (lf 127008023060679)) (node (lf 15504023779) (lf 111063425695776) (lf 15504023779) (lf 15504023779)) (lf 3408193)) (node (node (lf 125905692565667) (lf 8633941012189639344172) (lf 125905692565667) (lf 125905692565667)) (node (lf 15906463885) (lf 1130496974085505032) (lf 15906463885) (lf 15906463885)) (node (lf 61030211084387) (lf 1044949475108126800) (lf 61030211084387) (lf 61030211084387)) (lf 3359091)) (node (node (lf 1958055) (lf 8486457137089800208438) (lf 1958055) (lf 1958055)) (node (lf 52232641372183) (lf 1130517867088445482) (lf 52232641372183) (lf 52232641372183)) (lf 974935) (lf 954868679756480523))) (node (node (node (lf 1155085) (lf 8633977032190565351452) (lf 1155085) (lf 1155085)) (node (lf 140750441922744) (lf 9150539929242110165056) (lf 140750441922744) (lf 140750441922744)) (node (lf 1843421) (lf 12752191508) (lf 1843421) (lf 1843421)) (lf 3162391)) (node (node (lf 102265051635858) (lf 1026937269984591912) (lf 102265051635858) (lf 102265051635858)) (node (lf 48933166964745) (lf 126458065109076) (lf 48933166964745) (lf 48933166964745)) (node (lf 128108474425509) (lf 8560054953404329705510) (lf 128108474425509) (lf 128108474425509)) (lf 3195211)) (node (node (lf 26940786663433) (lf 8043744281021662281772) (lf 26940786663433) (lf 26940786663433)) (node (lf 6375989323) (lf 138000118136852) (lf 6375989323) (lf 6375989323)) (node (lf 9224444023324234498218) (lf 1071975471321563224) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3416479)) (node (node (lf 1532083) (lf 8486511180285328752694) (lf 1532083) (lf 1532083)) (node (lf 53332287348821) (lf 138001864179780) (lf 53332287348821) (lf 53332287348821)) (lf 141303956299961) (lf 1053962166686400523))) (node (node (node (lf 1140957193) (lf 8486484144393913319452) (lf 1140957193) (lf 1140957193)) (node (lf 55531042021443) (lf 9150593972437638709312) (lf 55531042021443) (lf 55531042021443)) (node (lf 123710025195735) (lf 7969786155846221561878) (lf 123710025195735) (lf 123710025195735)) (lf 3244321)) (node (node (lf 10537353356) (lf 15301640232) (lf 10537353356) (lf 10537353356)) (node (lf 119311039013063) (lf 136353804124246) (lf 119311039013063) (lf 119311039013063)) (node (lf 131407277777063) (lf 8781650069469870669862) (lf 131407277777063) (lf 131407277777063)) (lf 3359067)) (node (node (lf 15772000427) (lf 9150611975841031946284) (lf 15772000427) (lf 15772000427)) (node (lf 5704933443) (lf 1130500273828397082) (lf 5704933443) (lf 5704933443)) (node (lf 7449960527) (lf 8191327260602071187536) (lf 7449960527) (lf 7449960527)) (lf 1026906483658555403)) (node (node (lf 1396180759362289702) (lf 8265006138411358617658) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 123709622509769) (lf 1130517869235929162) (lf 123709622509769) (lf 123709622509769)) (lf 1711431637323710524) (lf 1053928081825529884))))) (node (node (node (node (node (lf 548869) (lf 7084324429206577840156) (lf 548869) (lf 548869)) (node (lf 105015642841239) (lf 7822320309438543102010) (lf 105015642841239) (lf 105015642841239)) (node (lf 16711885015) (lf 1130534362313244752) (lf 16711885015) (lf 16711885015)) (lf 2105565)) (node (node (lf 3288473609) (lf 8486511165991677591580) (lf 3288473609) (lf 3288473609)) (node (lf 11953868501719538221060) (lf 126456722931776) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 14967062742) (lf 891817189890899990) (lf 14967062742) (lf 14967062742)) (lf 3260711)) (node (node (lf 2214846491) (lf 16643981352) (lf 2214846491) (lf 2214846491)) (node (lf 114912455598217) (lf 8486529214475047567450) (lf 114912455598217) (lf 114912455598217)) (node (lf 135805726941383) (lf 7453376411968333201450) (lf 135805726941383) (lf 135805726941383)) (lf 3178845)) (node (node (lf 1053944578930204834) (lf 7084387493895012302902) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 14295916739) (lf 1130514567479771162) (lf 14295916739) (lf 14295916739)) (node (lf 958547) (lf 8560289168072744091736) (lf 958547) (lf 958547)) (lf 105557411561479))) (node (node (node (lf 1409359877) (lf 8264961085922410414108) (lf 1409359877) (lf 1409359877)) (node (lf 1414163272303001626) (lf 8634058113476532584506) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 50033349713947) (lf 8560172030501967134728) (lf 50033349713947) (lf 50033349713947)) (lf 3318163)) (node (node (lf 46731190509587) (lf 1116987273641295912) (lf 46731190509587) (lf 46731190509587)) (node (lf 15369543813) (lf 9150566955237920948296) (lf 15369543813) (lf 15369543813)) (node (lf 123709890961617) (lf 101166210138144) (lf 123709890961617) (lf 123709890961617)) (lf 3408183)) (node (node (lf 3422871587) (lf 8264979109117012951084) (lf 3422871587) (lf 3422871587)) (node (lf 12175328519692063694858) (lf 126459138850916) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 66527500509225) (lf 114361961480272) (lf 66527500509225) (lf 66527500509225)) (lf 3457383)) (node (node (lf 1062946280693907596) (lf 9150449851752004452406) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 119311307530437) (lf 1130511269750145062) (lf 119311307530437) (lf 119311307530437)) (lf 1859763) (lf 864791188308672523))) (node (node (node (lf 1122313) (lf 7896071240443822080028) (lf 1122313) (lf 1122313)) (node (lf 12819325111) (lf 8265042170506912530496) (lf 12819325111) (lf 12819325111)) (node (lf 6241869909) (lf 936853185493598220) (lf 6241869909) (lf 6241869909)) (lf 3162383)) (node (node (lf 14496743560) (lf 963875879145439272) (lf 14496743560) (lf 14496743560)) (node (lf 126458200129735) (lf 8412697198885266473044) (lf 126458200129735) (lf 126458200129735)) (node (lf 15504007363) (lf 130854635290656) (lf 15504007363) (lf 15504007363)) (lf 3547567)) (node (node (lf 15369281669) (lf 8633977040986658373676) (lf 15369281669) (lf 15369281669)) (node (lf 1062970472298791108) (lf 1130488178260787212) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 61030076801099) (lf 1044942878441013316) (lf 61030076801099) (lf 61030076801099)) (lf 3375481)) (node (node (lf 35737416572945) (lf 8265105215404137693238) (lf 35737416572945) (lf 35737416572945)) (node (lf 122610110881943) (lf 1130511270421233712) (lf 122610110881943) (lf 122610110881943)) (lf 16712130791) (lf 1116998268757737479))) (node (node (node (lf 10537246853) (lf 8265096193911231774748) (lf 10537246853) (lf 10537246853)) (node (lf 5033730115) (lf 117660629778496) (lf 5033730115) (lf 5033730115)) (node (lf 1826911) (lf 1044949469739221012) (lf 1826911) (lf 1826911)) (lf 3162395)) (node (node (lf 1286173) (lf 1117010363385823272) (lf 1286173) (lf 1286173)) (node (lf 57730333745221) (lf 119861129461846) (lf 57730333745221) (lf 57730333745221)) (node (lf 1062975421309026468) (lf 882806693175001126) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3244369)) (node (node (lf 10920940892388331929636) (lf 8412697176895033917484) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1712209) (lf 137998775877654) (lf 1712209) (lf 1712209)) (node (lf 7315742765) (lf 7969930296323065118788) (lf 7315742765) (lf 7315742765)) (lf 3359103)) (node (node (lf 12282388627) (lf 125356540198966) (lf 12282388627) (lf 12282388627)) (node (lf 66526426882121) (lf 138003206357080) (lf 66526426882121) (lf 66526426882121)) (lf 1153058410315186360) (lf 1117015860944044043)))) (node (node (node (node (lf 286739) (lf 8043555121041219354652) (lf 286739) (lf 286739)) (node (lf 9076653868811560468630) (lf 7896161328929044070458) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136903762026697) (lf 828759097586614280) (lf 136903762026697) (lf 136903762026697)) (lf 25636552814)) (node (node (lf 5436219409) (lf 8486529180390187106332) (lf 5436219409) (lf 5436219409)) (node (lf 125907571876035) (lf 7896161336625625464904) (lf 125907571876035) (lf 125907571876035)) (node (lf 53332690018385) (lf 1044939577221775382) (lf 53332690018385) (lf 53332690018385)) (lf 3457321)) (node (node (lf 6375596059) (lf 7822239236948668891180) (lf 6375596059) (lf 6375596059)) (node (lf 119311039013001) (lf 8634112174264247173210) (lf 119311039013001) (lf 119311039013001)) (node (lf 8781695141208057757862) (lf 8560226092389193351210) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3408225)) (node (node (lf 59926672416811) (lf 8412553067204515938358) (lf 59926672416811) (lf 59926672416811)) (node (lf 14430134419) (lf 137999849668640) (lf 14430134419) (lf 14430134419)) (lf 811091) (lf 327687))) (node (node (node (lf 4630683653) (lf 9150404801462079504412) (lf 4630683653) (lf 4630683653)) (node (lf 105015911211163) (lf 8634085135074296856634) (lf 105015911211163) (lf 105015911211163)) (node (lf 12765561280206010400794) (lf 7969930263337716285448) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3547567)) (node (node (lf 1243039678052057092) (lf 1026920777309929512) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 56630687899719) (lf 9150593976835685220424) (lf 56630687899719) (lf 56630687899719)) (node (lf 1153045214564942032) (lf 104465416192032) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3391803)) (node (node (lf 15235063971) (lf 9150422824656682041388) (lf 15235063971) (lf 15235063971)) (node (lf 15772377291) (lf 128658296356966) (lf 15772377291) (lf 15772377291)) (node (lf 136904835899593) (lf 891820490707484740) (lf 136904835899593) (lf 136904835899593)) (lf 3539307)) (node (node (lf 1450151) (lf 8265042165009354391606) (lf 1450151) (lf 1450151)) (node (lf 120960574963908) (lf 1130522264866586662) (lf 120960574963908) (lf 120960574963908)) (lf 958565) (lf 1026920777309929479))) (node (node (node (lf 9740205152083120300038) (lf 8486367050803601473564) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 175926223011888) (lf 7896161332227578953792) (lf 175926223011888) (lf 175926223011888)) (node (lf 6241820701) (lf 8781587004781436207116) (lf 6241820701) (lf 6241820701)) (lf 3293455)) (node (node (lf 50031738724379) (lf 1116998268757737512) (lf 50031738724379) (lf 50031738724379)) (node (lf 48933166964805) (lf 8412724220483030745172) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876069) (lf 1044953867785797664) (lf 1876069) (lf 1876069)) (lf 3162439)) (node (node (lf 56628540153895) (lf 8043735273822407524396) (lf 56628540153895) (lf 56628540153895)) (node (lf 1062970471896088716) (lf 138001461116940) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 13355938164705535475754) (lf 1071965575716913222) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3473785)) (node (node (lf 12953460909) (lf 9150548930943806783542) (lf 12953460909) (lf 12953460909)) (node (lf 135804116066455) (lf 1130525564072607792) (lf 135804116066455) (lf 135804116066455)) (lf 16577781943) (lf 14227767307))) (node (node (node (lf 139275) (lf 116558702215196) (lf 139275) (lf 139275)) (node (lf 14161584323) (lf 8486484164185122619456) (lf 14161584323) (lf 14161584323)) (node (lf 6510338135) (lf 936831191234117654) (lf 6510338135) (lf 6510338135)) (lf 3375389)) (node (node (lf 51129505521691) (lf 1053962166686400552) (lf 51129505521691) (lf 51129505521691)) (node (lf 48933703852041) (lf 123159664394326) (lf 48933703852041) (lf 48933703852041)) (node (lf 61029942616103) (lf 972878685722574886) (lf 61029942616103) (lf 61029942616103)) (lf 3391829)) (node (node (lf 1400875) (lf 9150566939844758159404) (lf 1400875) (lf 1400875)) (node (lf 1513262256791076880) (lf 138001461198870) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 1941739) (lf 8781560015069509140550) (lf 1941739) (lf 1941739)) (lf 3473791)) (node (node (lf 12349489316) (lf 128655075131446) (lf 12349489316) (lf 12349489316)) (node (lf 66526963769417) (lf 1130512371275055172) (lf 66526963769417) (lf 66526963769417)) (lf 2056427) (lf 15704342535)))) (node (node (node (node (lf 1204357) (lf 94568469331996) (lf 1204357) (lf 1204357)) (node (lf 136902151184567) (lf 116560715481146) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101272265) (lf 936849886690279432) (lf 15101272265) (lf 15101272265)) (lf 17248821441)) (node (node (lf 1812127763) (lf 126454307012636) (lf 1812127763) (lf 1812127763)) (node (lf 14295834821) (lf 116561655005256) (lf 14295834821) (lf 14295834821)) (node (lf 12986944728738600517712) (lf 101165404782618) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3309867)) (node (node (lf 53330676293661) (lf 8633895976193365557292) (lf 53330676293661) (lf 53330676293661)) (node (lf 7969930299079227113608) (lf 9150639022727563657306) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1908841) (lf 972881984928546864) (lf 1908841) (lf 1908841)) (lf 3539297)) (node (node (lf 90673421238059478307651620) (lf 7822284278442500816950) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 51132995625029) (lf 138001997414432) (lf 51132995625029) (lf 51132995625029)) (lf 2056439) (lf 864785690750451723))) (node (node (node (lf 13221568645) (lf 7896044218846057807900) (lf 13221568645) (lf 13221568645)) (node (lf 1126002723126591642) (lf 125356808634426) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 120410684874907) (lf 855766401967898636) (lf 120410684874907) (lf 120410684874907)) (lf 3227913)) (node (node (lf 14429642899) (lf 954865381221548072) (lf 14429642899) (lf 14429642899)) (node (lf 98531217821735768159698950) (lf 9150639012831959007304) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6913040483) (lf 1071953475719790624) (lf 6913040483) (lf 6913040483)) (lf 3522875)) (node (node (lf 55528088969251) (lf 8043645201829859950636) (lf 55528088969251) (lf 55528088969251)) (node (lf 14027415693) (lf 1130488177992351752) (lf 14027415693) (lf 14027415693)) (node (lf 136355080093896) (lf 936857586492899398) (lf 136355080093896) (lf 136355080093896)) (lf 3309935)) (node (node (lf 1564843) (lf 8043735279319965663286) (lf 1564843) (lf 1564843)) (node (lf 52232775721031) (lf 1130511270018580522) (lf 52232775721031) (lf 52232775721031)) (lf 8121147479) (lf 1026922976333217803))) (node (node (node (lf 221195) (lf 7896107269240841109532) (lf 221195) (lf 221195)) (node (lf 106115691389105) (lf 8486457142587358347328) (lf 106115691389105) (lf 106115691389105)) (node (lf 1810651) (lf 101165404733460) (lf 1810651) (lf 1810651)) (lf 3227925)) (node (node (lf 120407060603027) (lf 963886874261880872) (lf 120407060603027) (lf 120407060603027)) (node (lf 57729796874311) (lf 8634103163766457532500) (lf 57729796874311) (lf 57729796874311)) (node (lf 107598678058756990325784612) (lf 855780697229885476) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3293511)) (node (node (lf 126456052375714) (lf 8634031084182186917932) (lf 126456052375714) (lf 126456052375714)) (node (lf 6376005711) (lf 137999044263956) (lf 6376005711) (lf 6376005711)) (node (lf 131407411765419) (lf 1071971073275052112) (lf 131407411765419) (lf 131407411765419)) (lf 3219847)) (node (node (lf 3691405347) (lf 119858981978166) (lf 3691405347) (lf 3691405347)) (node (lf 9076770979996205891734) (lf 16845881528) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1693419988264583272) (lf 14362001419))) (node (node (node (lf 647179) (lf 117658213859356) (lf 647179) (lf 647179)) (node (lf 15235342531) (lf 8412724209487914467392) (lf 15235342531) (lf 15235342531)) (node (lf 6376087631) (lf 855780696290361366) (lf 6376087631) (lf 6376087631)) (lf 3522845)) (node (node (lf 51129505521685) (lf 1053965465221333032) (lf 51129505521685) (lf 51129505521685)) (node (lf 119310502125765) (lf 9150611998930776129622) (lf 119310502125765) (lf 119310502125765)) (node (lf 108203214755541699262988326) (lf 1044939578295517222) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3490135)) (node (node (lf 10994736881380184383498) (lf 9150593961442522431532) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 1728595) (lf 137999044313114) (lf 1728595) (lf 1728595)) (node (lf 1941677) (lf 8781623065464292442182) (lf 1941677) (lf 1941677)) (lf 837755296490422283)) (node (node (lf 1499191) (lf 7822284280641524072506) (lf 1499191) (lf 1499191)) (node (lf 119311441764553) (lf 1130522267014070342) (lf 119311441764553) (lf 119311441764553)) (lf 893021) (lf 954848888546983964)))) (node (node (node (node (lf 1597587) (lf 7379517370382741323804) (lf 1597587) (lf 1597587)) (node (lf 2039993) (lf 117660227125306) (lf 2039993) (lf 2039993)) (node (lf 1794139) (lf 1044939576282251272) (lf 1794139) (lf 1794139)) (lf 3219847)) (node (node (lf 14161207443) (lf 963864884028997672) (lf 14161207443) (lf 14161207443)) (node (lf 117111478853765) (lf 117661166649416) (lf 117111478853765) (lf 117111478853765)) (node (lf 123710025212113) (lf 972881983452151834) (lf 123710025212113) (lf 123710025212113)) (lf 3506477)) (node (node (lf 1335331) (lf 7379535393577343860780) (lf 1335331) (lf 1335331)) (node (lf 1663051) (lf 126458870415456) (lf 1663051) (lf 1663051)) (node (lf 66527500754985) (lf 8191327243009885143088) (lf 66527500754985) (lf 66527500754985)) (lf 3457381)) (node (node (lf 95119232770189) (lf 8412580088802280210486) (lf 95119232770189) (lf 95119232770189)) (node (lf 51132995510293) (lf 1130496976098770982) (lf 51132995510293) (lf 51132995510293)) (lf 2056419) (lf 1008900880973791243))) (node (node (node (lf 73735) (lf 8633913981795782049820) (lf 73735) (lf 73735)) (node (lf 4362575917) (lf 9150639005135377612858) (lf 4362575917) (lf 4362575917)) (node (lf 9224362949183415074970) (lf 828753600296828940) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3195149)) (node (node (lf 14563860617) (lf 1035930175722176552) (lf 14563860617) (lf 14563860617)) (node (lf 127008023044291) (lf 8486466160781729382484) (lf 127008023044291) (lf 127008023044291)) (node (lf 15772459235) (lf 114361960628256) (lf 15772459235) (lf 15772459235)) (lf 3440961)) (node (node (lf 15369281699) (lf 105564659515436) (lf 15369281699) (lf 15369281699)) (node (lf 14027366541) (lf 138001461084168) (lf 14027366541) (lf 14027366541)) (node (lf 61030211084363) (lf 1071971072872398928) (lf 61030211084363) (lf 61030211084363)) (lf 3391859)) (node (node (lf 1958079) (lf 8634031089679745056822) (lf 1958079) (lf 1958079)) (node (lf 103367511432038939215151174) (lf 1130525563669954602) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 974903) (lf 963875879145439243))) (node (node (node (lf 80999653353768227677749252) (lf 109961632350236) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 140750441922736) (lf 8043744292016778559552) (lf 140750441922736) (lf 140750441922736)) (node (lf 15101304989) (lf 111063425695764) (lf 15101304989) (lf 15101304989)) (lf 3211543)) (node (node (lf 119857237680274) (lf 14227767336) (lf 119857237680274) (lf 119857237680274)) (node (lf 57729259986953) (lf 128657088397396) (lf 57729259986953) (lf 57729259986953)) (node (lf 130307766132901) (lf 828759099599880230) (lf 130307766132901) (lf 130307766132901)) (lf 3244363)) (node (node (lf 57727649128487) (lf 8265105209906579554348) (lf 57727649128487) (lf 57727649128487)) (node (lf 7449731147) (lf 16845881364) (lf 7449731147) (lf 7449731147)) (node (lf 9224444023324234301610) (lf 1044957172092174430) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3441021)) (node (node (lf 1466531) (lf 8634085132875273601078) (lf 1466531) (lf 1466531)) (node (lf 48934106603593) (lf 138001998397510) (lf 48934106603593) (lf 48934106603593)) (lf 141303956185305) (lf 14630469643))) (node (node (node (lf 2214731789) (lf 8634058096983858167836) (lf 2214731789) (lf 2214731789)) (node (lf 55531042054213) (lf 8486529200181396406336) (lf 55531042054213) (lf 55531042054213)) (node (lf 123160269373654) (lf 8560081966206000955414) (lf 123160269373654) (lf 123160269373654)) (lf 3277089)) (node (node (lf 14765236378) (lf 1053968763756265512) (lf 14765236378) (lf 14765236378)) (node (lf 114912455614601) (lf 8412724223781565628506) (lf 114912455614601) (lf 114912455614601)) (node (lf 135805324288167) (lf 8560081977201117233194) (lf 135805324288167) (lf 135805324288167)) (lf 3391835)) (node (node (lf 129204227498147) (lf 126455380754476) (lf 129204227498147) (lf 129204227498147)) (node (lf 5704933395) (lf 138001058578458) (lf 5704933395) (lf 5704933395)) (node (lf 7449927759) (lf 8560262142076933308496) (lf 7449927759) (lf 7449927759)) (lf 10469212171)) (node (node (lf 1396180759362289686) (lf 8412580091001303466042) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 136904298930391) (lf 1130522267282505802) (lf 136904298930391) (lf 136904298930391)) (lf 2105595) (lf 10469310492))))))
set_option maxRecDepth 524288 in
private def p26669 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7541134b478ed21d9c71e4b4596f615245c34b4381a211e45c54b4196822d0c5a280e9168d2d0e07980eb16ad2d065ac8b7701e22d2259ecb9902122dc259bceb916ca041c5b346a39722041c0848b7b1cb22daa311c5f30426398230dc5f10bde2eec6fd8bb8839b010c03d864b0c461a14323861b0d4617cc72a81f70492092c0e642058e8a1a1208cc5f3040a092412581b7023202f475d41199cb239fc59b8b911cb22dec05e80c1167a2d7408c8b3b167319f431bc7450c6d2cde72c8b39017a2cdc5a08b571cc62cea59cc0bd01822d0430d86330cf2046459c8b3b16b104662f88119023a03a42448b61090612445b14b418086191c341807b06be0d8c5a0815d0afe3a5a5a0c5f10bde2d0c6fd8b409677010c0ae8e5081672f6c0dd85f31d863af476280b31cb208145bc8249171e092c08380bd16762d6c01f80e91cd502ce0dd8ec51d7a2da40598109171d3b1602c81b7173d3af60458b8e816706ec5b4804117b63b0c03d86470c96186c31186790cc22e3c75e80410be617c405980b503ee0ecc124824b023a1224240846f17613b0e2f885ef06be0d8c5d58dfb17513af604880971d793b06047807a9d7f1da43564ebd9c8a2de25a8c5f10bde37ec5a8833717e93aee045808716713ae6084810d16ed3ade2778b2e9ca3009c0244bf3975613cc5f9463f8eae18fa0e5ce5103953ad62f885ef16f22e1c2798dfb170937162ca85fd1b8a1cf2759ceaf0c213ac62d68e3d1d5f17f46e287668c6318c43b386109d5b2fd474a8c049d5700e403641c980b63ab40218e95177e17cc0878eab00f60724325824b0c46092434281f702a93ab60458b909d573a545df8425021e016c0218e590312187c03d808701022cf45a58ea51d4d187e02d80430c92192c30f86230dba1a140a9801380260c8a741ce830d0937de5d58b431d2e021c6fb4ea980f6018432387550c793a9e019806c9d4b180c07f4ea38c0600cc0814ea186be0d8c5f94e818db218a603d86290ca1189e34186890c36189c31986d71d013a7e3118e9d8c9601ea74dc07b0c8e192c30d86230c661b4c740ce8100993a663a286d29d2f04940a9420d8bfe17cc2d18597041a09841244e958be23a4e1e684869d2317c42f7835f06c62f2c6fd8bc89d1f37ec5fc4e8d8092000c0594e8b806a3782744c7450cc13a1e2f78a890af62a1a742c6611d071d143254e81800e0aca73fc05700b22dea73ecb7d021a2db273dcb7b021a2daa73cc7550cb9393e03d8e4f0c6519b639a866c9cef17cc0b8857b117d19a63ab86689ceb18040db81a68d9f1d543674e7386aa0114087807b0c8e192c30d86230dc61b4c1b58469056139c63ab86489cdf186c736c679023539ae08c807b1c9e19e2734c5f30be20382733c0b30092399632e8e638eaa18ca730c21b0491397e33d86558eae19525edce5f04362f6a72fc5f30492084c5ed4e5d8ed61ca63ae87289cb71a2403d86270c9d39662f985f11ca5395e32086230cae02aa72ac12502a1394e04d80e483930724728c07b0d46393e3aa86469c9b17c42f7836106ba392e5fd8dfb1805392620083d49c8f00dc1834e458be617c40724dbb8b6636ea721c2970d5711841d4462f8c5e1aaa720c52d0bc918b631687509c7f02e41064e3d8b661842705ce0b0d5918ae3a5862b1c771afc1274e398382093a71bc1db03e138d62e582150bd1085e2e58615042e17a2719c7130c5a38c636182509c5f18c435d4e2d825600e40a44e2b8b7e1842714c3831c39389e12881ff1c4b1aec352c7690d49388e0ee8e21843e07c270fc38307f6387623183aa9c3718ac35f4e19843607c270bc1dd03e117662d685d89c2b115c3054e138b92101c708c615043a17a23a0c7410b291bc63a686f09c1f1c0c38a86b48dfb1da437e4e0d8dfa382e3b487469c1318ac35481fe8deb1da437a4e078ade115c19783469c0b125c388c74b0e9a1c42701c4e30c120ea2700c5bf03f937fe2d883df06f20e826fec233036e08da6fdc273066537e66fc8c2f05ae30aa2f6c6130bd937e66f98c3105b630a26fbc1cb0d061d5435142378be608da6fac3cd08fd37ce17682d5185937c636a8def8e6a198a6f6c1dd03dd37ae2fe871d0e9a1d7a096c12d025e16aa1e9c5cd05860f4a6f4c45d0699379e2cc85a507a937962e385ea9bc711741a84de18622014a6efc5770c15377618680529bb70dac3678dd98eaa1b8a6eac59707aa37521ecc3d90b360f4a6ebc5ff0c0612ca24fc4a5093e182a6eac5ef0be628726e9c2f504d60b0a183c30700a5374617f82c09b9f0bfc1ba4dcd871a0e3c2d48dc903dd372e2fe824f0eb61d7435e4dc9828e04fc0114dc788ca182a6e2c7690eb1370e2d685d709aa37063a4871b8eba1c6a6dfc45d0c1536f6222842a9b77175c6dcc60f1b6f1d1c6dac7690ecd36ce30982191b6310642f44daf8146037a6d6c5a50b3614440de850a9b5736ac56983e115dd36ae1f283eb158136a62d685b90bb1369e6d38239048221026d3c851047a280a6d2ca5b047e25626d1c241048624fa6d0c851047e205a6cfc3870712008a6cdcd9b1b3b159c4814d9b828622926ccc1d51b2f08e41124d95888a11a46c9c381085136466c883e507ce291a6c8ca4507de29826c7cd8f13560fbc4e34d8f87ca0f9c4d74d8d829e059a2eac5ad0ba9) (q (ReplayFast.packedGroup 6 0x2ec40688bc700f52ec65d88bf097a30b641aa803f037e06e45da8ba5178a04940ae8bd10562098c1348bff17c52f462f786d70e1a1a245db8152968706bc5a14b5589d62f425a1c15100ae00fc0d98ec906c62fe415a86d30e8a192c03d810703622e5215ac363055a17c424383b3090600fc5a1826304d22ffc5f98b5505692ffe2f885ef06652d0e1b185f1090e0ecc241803f05620adc16e84f316852fe60d98ec906c617c40a884830912015c01f82d9178e2fe4279807b020e2e3a5fcc03f02a217c424383b3090612240d98ec905b22fc61b18bd19bb60ad25e3c3631bb12efe28a815d175f24042bd8902974f0b741698bf097370b941b54b739d5a2dca5ccc03f09d6396c0ae816117a12d5616e82d917fe12845fe4b4b8ed618325a1cbaf09422eb20a8c5f10bde2f1c0a88b431bf62fe45d38b5517d22d2c6048b9906c6015c01f8125036213cc5cd8e5a96ab01f40448b54976317bc2f9857b14792e9e0a88bbf036e2fa25cdc15d179d2d0e0a88b43010a2e6a5a1cbc702a23024600835f17d206dc5df854916862e660dd8bb0968705440db8bbf00ae03342f785f303622f3c0ae81cd168623025a5c107173505460a88b4b00fa02240dd8eba96972d2c5e381511c9a043c02b803f00f6191c3aa863d0dc62e640dd8bc51da239cc5a68eba973306bc0a84b4d831a018a0a8cb9902a2021c03e80891d7606c45a64151978e2e645a58ec90be217bc199826d04c637ec726810f00ae00fc03d864b0e8a1b4c0a881b11d362e9c2798ece82a32f1c764803f1da22e940a88bdc9d9f02cc5d14e9b97be2ea476c8bc89ce70b6476b4b4b969606d40dd8bb496972f1c7648b991c9a043c02b85f10bde2d2c0db81ad06663b445d28bc504da13cc043815d1d362f725a5cbb51d9e2e642f885ef03620ccc131826d1ce62d2a5a6cb4d066e2f32031c02500c52e662128bc71c9a043c02b8ed517762f8c0dd81b117323b6a76ac4251da92e660428b989db72eac5e58ed982ba073276ac1b717c52f1e5e38ed49d3f00fc16c82b2980b01ec76c8646978f015c2f885ef021e10940d981bd037e06e476d8bb51da22f8c5e283350666021c1318ba7176f13ac2c24ba7807e0d8474f8ba6969b021c03e8b4c974f00fc369868505660b4c5d38bc7024a05740a94b4b884a043c02b803f16962ecc30d8b9f176e01f4012836102ba301276dc1bf084a17c42f78ed117c62f9419982631ce530161698c0500f53b663aa86e306d93a6e1698e9a9daf11b41b54ed5837e2fa2739c05701120b647394c058c9618dc0264b5596aa0cdc6024ebb97d22f945a784251d752d2e5df8b4b177a109419b8bba9da737ec5ac4b5197f62e5c601835901d62d425f6cbed17be37ec1938be296eb194403d4b7196ea0d7c5b84bc18c360d7c5e04e4b8be217bc7254ed18be217bc5ef8be91bf610945f14ecf8c3610945df4ecd807e02d2765cb63168b2d145c643298a920ca2764cbdb17d939462498e509d8f18dc3734e9b807e3a6a750c29309cd300e7508bfb06b6300a762c1b517693af6323807a9d770cdc5f14eb983962ed40c58b9c9cff39fc5bd81251cb52f465e884fb17913aae2f885ef06ba0d845f18e8f9bf62f7a746ce8f1801054627981509d07015c1b28be3084a0c9e2a483269ce302145ca4e5b9cb6054a731c5f10bde0d7c1b18e629cd71d7439f85949ccf393c0274005810a0574002420b8426082a31cc05d0209054616982b2801f124c1b84005807e18e4386868902a2003c0028e668c7300fc31c86651d1939361b28e4c82ab3a0c0aa4e63973237ec5cb4e619d1219aa30ec01500f639c430e46978e1a1a5a365c7450d951b6635c86d89cab192403d4e5180f637661b88dd90c8d392601f807d00be012c717c6370c81386e222838108d210aa0b9c05902e537565d081670d1e1d3a5d0c5ad1c5d095611f81c304a92dfe70d868c96ef08e41274b6384ae289c02382131cb2031257dc76b147f1d743574a358be2121a517c6ed0d721912513c25704262dfa0d0c1a11d5528763a586be8c5318a43764a01826a07ca4d1c5d70e2317f43a4875d0eb51a3e39d868e81c7005c019810501c518b631686f28d5b1c4424c425795f617cc2f885a30d5a095c5c081f30436038430181050342074212bc5f304ae0922356c5f10bde17cc3568a2716c6168c2d081f30c462d9c59a8bc50162086c10f8a01147e070c4958143146a148c71787470ed21d9c71e846708ea11b450e8dd5080228ba356c5ef0d5a2e845bb89a29c5f16cc2eb4ba18d5a17cc7178b7704922f5c5b380b1166a16fc5b185ef043e2a2c5d084671c7a1d9c3b587690eba1d1c35785d71692148c11d8a81028624f25d0c5f10bde29c42cb85a117d211d42368a651c9229e2059c0b3174138be2d181f29773086c0f74b918ed61bfe3ae86fe96ef086c57dc5a303e11ab65b185f3049608e41248b67166a02c45eb8b7703aa089c35686b10d6e1da43a686c70d761d1c35487731716087c71585ef0be22c5c2cb85a108ce11d42368afb1c922c8a5c5c5b90bae07f40af824e96ef17bc4f7474b8e9a1d2a327c64f00f52d9e5c08e5916dd2d9637b87150ee11bbe3ae86ee96c717bc4814b61849e38bc3564b5b8b7a11bc3084b5997c60d7c5f64b578bde17cc0c3801d1c89047e08f81869693) (ReplayFast.packedGroup 6 0x1b3c3194003800602140438b93036239c40014013974a3b242f8859f0b2e17bc28a8bdf09e62c3a001c00301a2004c080810f17b606ec0e483631d8606dc5e0815d008d043e0df810180260404726810f0be217bc0a84101837a19845a18327002601e401f85f102023aac5d28be917be057424383cd07662dbc04b8ecd0cba198c3aa87350c661a1c0248e97005213ac08f41018cc2004c00180cd0c0617c41ad836117d22f8c2418b95066e0cd4250837302022d3c5d380eb10b10c9e009810f0be217bc5a88e4d02a33b241b1835f064e1a540a843278be217bc74641c99d222f52009c0d10006188c0098b4d17b606ec0e48327008f00fc02385f10b3e165c2f785f3117223bc2bd81710a9223b46fb8dfb0a2907260098b4d03762f6c311800300ae033401f85f10b3e165c2f781b7173e0574477857b11da1454156861b039239ec30f807a969b06fc009c00300ae00fc2f885ef16d601ec32487570dba2d540098bed00262d540878b6b00ae00fc311807b0c921d5c36e86470eaa18f40018be51d920ca45f18337169a2d3a009cec500252d560de8012823f374c5ee4013823e043c5b58057007e01ec32487570dba188c00185f10bde2f945ef8ba51bf605745f180131ba62f741338322802701ec32487570dba13ac0098e5a823f2dac02b803f16aa01ec32587450d0a188c08f8ba51d9205742798e96823f2d545b5862300ae00fc2f785f3174a2ed4764815d09e6047a5aacb5516d7041c5ca4b5596a2188c02b803f00f62e9432587450d0a00fc2f7815d166f2edc74b4661821e2f92311c0d11686188c5e1410f8be217bc087835506b20d4c72581bf0cc21a566fd8be28cc30d545ef410f81a2000c2f88b6b0cc206ec08788f1064f0574767410f8d2a03445b5866103762f6c5c78057019a00fc193807b021e39f474a8bce864f19243ab86dd064e06dc5d943278bde17c46fd8bcb0006015c193466196d61a540018b7116d61a5400185f116aa2cdc0868b6d0cc12cde5b58b430d2a000c02b803f0bde17cc7648ba5166e1b4c0ae84eb023f072c72d8189023d2dc60da8b378be217bc7648bdf176a37ec59b4b558b3e165c5aa8bfa96d706fc0de86950be22dac086866117be2db67498b6e96d71a5406880570bde2e940dc8bb5024a2e642c246958006167c2cb82ad16d61a540dd8bdb16ab1454369469596d60b64001803f0be21a543308ec9090e120c36983b309122d525b5c1bf01a206f42f88b6b0cc2121c1d98bd096d70b6402b803f00f6191c3aa863316862e940ae804e96a306e45da4b4381a22f1259bcbe30a922c5236cc6d905611b4e2f885ef162a15ec588469580ae00fc03d86470eaa1b8c16c836c81a306bc06840b380f602cc324432984d20ca2330c10f17d103460d880d08643124c581420d8b5a36ea0aac15500f5034600185f10bde03440d98b59039a3a3a068c00300ae00fc2f880d117d22e5408381b3090e07341d9807b17be192c74a874516de19845cb40d18006015c01f85f10bde043c0d98ec900f619243ab86dd039a2f7c6fd8be3035a03420e6cec9174a17c42cf8597055a13cc28a8b1082a317c42418003019a180c6018bf5066e0cd4250837302022fbc5a88bf705d2216208cc7570db903461938bb481671d5c36e83228007000c002c085010e2e540d88b928007000c0dd800301a217c42f78bdf1bf606f45ac8b4280071b4c06885f102a2120c24484870766119c06685ef0be60c842bc869517622dcc25081191bf63a5459b820d0166000c7318e9116e2025c0028ecd03ee19741248755049619e408e400380ae00fc03d86470c961d543a286330cc206dc5b6815d039a01245b5800301692db65b68b97812e3b3208cc5970b422ea45cb8bc907ae041c08c8bd896e7015c2f885ef175a2f345fa8b7302ba37ec0868bfd06be07340db8bbc976306c434ac3210af203442f885ef17be3b4c5a143219d9206fc0a885f1090e120c06884890766015c2f78ba517be2e546fd8e950372041c5f18b6f176a2d0c1908097024a3b3432e86630eaa1cd433c86950236033c0bc46d38da606f4764835903762d0a369c36701a217c40a88483090e180c2ff86d31d920d645a181b1171e0f142594b8f8b3e165c2f78ba9177e2f225a1c0d102a217c424383b300ae00fc5ef8e9516de025c08688bf80f63a1405a46d3836603442f885ef037e2f7c3698dfb06a62f8a369c0d102a217c42438057007e2e945ef8bc502ba3a541e28b6f17ce04341778e6681a305442f884870766120c02b803f176203440de8ec903760d8c5f88b9505ba041c15ac07b0c8e192c3aa87450c661b4c0258007056103465d88b43055a054402b803f0b3e165c2f98bc71d9214541b182b50da61d14325807b020e03445c98b8f09e6057445f4bc7976217c40a8848317e62d0c5d88bc706b605442f88483019a180c30081bf03722f945e28be3176a0cdc5a781a702022e541b980eb031a20225e3cbb102a217c42418bc717e70b740df8bf197ca12845f34bc7968605442f884870766015c01f8bc700f6191c32587550e8a18cc36982b104c6001c1348bff009a2f2c0ae8baa978f041c0df8b94976317c40a884830912121c1d98057007e0d5416c8bc7037a2ec25e3c2d906aa2d0c2f881510906122424383b300ae00fc5e88bb19d92))) (q (q (ReplayFast.packedGroup 6 0x1d7433844418e8a110233ac7450df5195e3a286568ccf1d5475e46658eaa1b6a331c6c70d89198636386b68cbb1b1c35046598d8e19da328c7150e25193638a87028c971c5437b46498e2a1bca323c7150ce9189e39d872a8c4b1cec39346238e761c7a2a2c7690a8918863b487248c3f1ae439c461b8d721bb2301c6b90d99180638687368bff1cd438545fd8e6a19fa257c757095d16563ab86c88ad71d942fe45618ec617f22afc75b0bf915763ac85fc8ab71d842fe454b8ebe17f22a3c7430b29151639e8594895f1cc42b544518e0e114200ac625002911063108014887f17bc2ae42338be608ca21dc5f1087510f62f78560887317c421e44278be210fa210c5f108710c9e2f7855e864317bc2ad42358be608d2118c5f304610c1e2f8844084bf09cc16042578ae6182a126c4cb0045083e30c860a839b1cec34e41558c2e36fa093c577034904062bb834681c7120c242838b087d03462b881a680f711bc4ae40718d721b82009c7550ccd000e5eb800301a22cfc0618be7002603345b38b95024e2f140458be300b6000c59f80e30212010473480e702022f94029830705fe0b2c0388bdd17be01ec13383bb0db21942038c1bd00e20bfc60140d1824e004c72c80cd00062d9c59f8be3178a038c0618e690c0616841d58be7172a2d7c5d28003167e0424068859f0b2e039c029810117ca0c1c18882ff17ba2fac5ef851107ae0e7427883bb157d0406045805b020212547378646824f06bc0098be3035a033472c85a30b2e083c12b8bb50a9206cc7644121892a0daa071c6030be217cc07140d18082010c5b4401397022f8c00981b5176a06f476485490c0617c42f785f3147a2c5406780ff11310246094814880e30d4c1af8c0680330af41eb40139702004c5f180570bfe097c5ca810701222d640688127178a2e540458ba5008601ec32487570d223b240018b3f00e2048400c8bb4824f3b245e2808b020e2e940218b3500ae167c2cb85ef0a1a2fac0e6815f09de3adc21384211d0e396c0aa85470a7e093409385bf1b8904860018b3f0c0604942a48175031206345a780ff1d4d03465f18003167e2fa421280d1024200640e6cec90b3e165c28686d2803318042f785f306223a2c0298019006606ac0c3412197d23b245ca810700ae2f140458ba500862d6403d86490eae1b747418bb481a32fa45ca86030be217fc5f284af064102465eb8bc5172a2e940018b3f01a201c404881cd04462e74090832706b615145ef432783720c9a2a2c107008617c42f7858509d6121c74a815307662dbc34480970e1a199405a4327820e015c045804300062cfc0e68eb9044700d402941cd80062cfc0ac8053006a2e72038c6030be217fc03840d1972a041c02b8be906ba109406881b9178a022c021807b0c961d143428bb500062cfc5e280430be218042f785f30b0a28a458a84eb02e23a5c4b681a502be3a2c5f540d1972a041c02b8bc50116010c5f4835d00f6193439a870b0c8e1d5438384250af217fc12f8b350c0617c42f98be5095e03442498a6b144611ec12685bd0c1e1d9c3b587690eba1d64357873f039a366410989d0839b15142a582230bfa1654077837908a102462cf85970bde0bfc1888090823f193403d410186a63b02048c5110b0901c62418487080212ca026c4170965004e0d680030c0617c42ff86010bde06cc0388bb500262cfc5f18ec90a9201342418487078a12cc17f8053006a00cc7518b4103522e745a78191102901360018b3f055a17c42f78ed101a20bfc02980331d462d0443f4013976a06cc0388597009a000c2d08b3f17c63b242a48013084a2fa45eb80c307ae28d2026cbb5036601c40488e95055a01342f885ef17c62e547688ec90a92034417f8ea5000a21fc0758b4e81a32fa45ca86030be217fc2f784af17ca124c58040918b2e167c28a86030bde17cc5f18ba517be3b240e684f30a9228e406780ff112901c65a28a26809b000c59f40058066014a001c091037617c42f785f3009a07240488003000a06dc5bd40058202000c5be8b7902ba17bc2f8804d1bf62e1418f800500f201c40488b63007e167c2cb811f17b6145475a8e7711463a5c73a8627066e0b645c4404d812206dc0688e590122047c0268bda821f02ac39a8658809b00140018b630d46152459e4005812200140dd810f0be217bc2f9804d039303940a8c01f0665013608781010bde17c46fd8091000600fc5bc8b8516fa05740268bdb06c613cc0db8e7e821f02440dd8091021e06c40a8410f821e02440018b63023e15f45ed411f837e0242087c091036e043c02c805b1775043e0018b63020202440db81bf03922f6c01f807b0c8e1d54319811f0a923b645d540d1812206dc0df80d0820306c4048c0030be217bc2f98b8101ca007c087800316c602445d281b5176a15240de8ec88123000c5b3809102122e52048c101178a000c5b38b810be217cc0728b5f02a22cec31987550cba191c02d8091007e01ec05a835d0766121c5f4404d8bde17c46fd8003007e06e45ff801f04da39145c18b7d170a2de45bd802905a6021c0ae804d0c661d543418b3683932f2c5d9854917a9054604280871725047e5d98b5d16762e7a080c00316c617c42f785f303662e0476480e5003e04042a4810f86662f8a080c1ad176903460018eca808f) (ReplayFast.packedGroup 6 0x15143a346d58daa3a646f78e9d001202d2762c2d118453b0e25c856509a93b0625e84e49d7b16942cc83d68a2714e429b84bd09cd143e28985990a1d3aee2308b509a630b4c6984eb98b66183275bc32f06413ad621a84829d5f15dc03583508167016c13480b29b17118c1d74d7b84d20c8a60acc151a5f0b641728d2e9af315d43054cfd86f20e8267dc595050d33e66bc8cfb19f213b467e4d799b1635e42778d7a9b1713c42798d8a9d5b38ac755c24f1d4b198c3b94ea388b2036407f4cd588b2182a0adc15d02b633525c7cb8f03dd3a7e25e85109c4f04347134e9b88b2041274bc265059e0ac274ac01b0042367c1d64e9386a60c8c14386cb0dbd10ce21980e49d230104088864e9d1f043404b80e90d9905d60ba86990c3e16026fecdfd0b013a3645c85da89a71d2438d84d29d0f17cc3054e858ba216aa741c27f1cff12e42694e7d842638da1ccc58f0732136273dc32f069d393625e8e4c9cef07840f94e75888a11b42144e73851e0a840114e718ad208fc09c819d83860672737c40d16e139b66068ce705a633a2733c57b09e9398e66d8ceb0a9233d2730c5c70bcf18542f34e5b8b5a0fbc2268df69caf117430b86b89c9b14ac2714e4b88062ff2724c5a903e10ffe1ff8bfc9c5f19241d04e0988ca0d3262cc0cf1691315e2af87490bb530d662c8c5701d630d2701c5231b852f9622d8be49bfb18043274df98b5a2fda6fbc75b0a9537ce25c84d49bbb0dec1d14ddb816207fa6ecc4671c55374e2ad862309a533760a78cdc9b7707fc31785d69b473abc3074bf784762fda6d0c5a703e5300e2dc8c02981328fc3534c079c121db2601c1ff0bb218be3178752980311b42154063804a012c71780628c5b18b41d14bfd8b9217a2343c6870ed92e265c483a0912b16b444a4bfb8ace2fe62bd855f0ed62fc25fbc56702e2157475f822497eb01643274bf380b60d743334bf18b76183a5f7c4b91b852fb66e085d697d308fc1284b3b87162cea5f3c45f17cb0fd45a84be3897213625eec5ad0b1b36a411f8710808f011c1584203972210aa0fdc1fb0b1a080a5edc54906492f66336864300c12f56717805e8da700bc3694bd19bf62f3e2b7843e979b028407248bf808222fa5e5c03d00452f262638bc78b9e16aa0c5c123031605d25e2c36309da0aca5e1c09b01752f0623b857d0c1918c63188da8977f11940358104977b06c41304bb7883217b25dac835048227da5d9c4b709a92ec66da8b5a975b12645d5c6510ee12ea630a860a974f116c1d44ba5871610ea5cfc37309652e762ce8e2097370ea42d284e297330e147214b97847208a25cac27305852e4e5c483a4971f169c2734b898c9215825c1c6130c152e0610f85e896fb1dc43084b73888a12625b8c455070a0eaa5b7c32f0e6d1d8e2b2876296db1bbc38d84d30b1e0e82218c47508612dae2bc860e96d30e141d74b67828607ca5b1c1dd03e52d7e10d81f496b3115c2d984bf065e10845ac832096bb0a741d84b598af2119c3064b558ab6189c2a84b5187060eaa5a7c2a307612d3615184e6968b060411b4b4388ce10ea378c6f10d612d0625f8320967f185c12e4b3d88ae0cbc210470f8e1e125a59dc0d908752cde14e8e02966b130c0114b0f88da10b255fc3eb147316cc2ec8a358b6618c63188746944f16cc2ec425788ae095a50ec4c30982008a3b0c44d0ec123b61c284208eab111c3aa48b9943a0942451c181087d225638885d48ed30604118476783021d960ee82308ec7016c02c87588ec3015c02a82410ebf045c07c475d9c361c043adc74b0bb11d6625c85508eaf185c305422d83aa08b23aac37b085d1d3602d835f0ccd1d1622b84268e8709ac17b82c08e831314190473f88be0412023c04700951cf604d80dc8e7715dc1a744b1882e12ae258860709551ce601b8ddc8e6f0e2c229847d08411cd60a481df03e11cc613583cd0581141e01a831300a50936266824c8a07140c28385aa8e57118c305427784ee09d42d54727877202d2392c37b08511c7e0ed81ee8e3b0d5c333470b804a0b9438547158ade10f2389ce25049d1c3625f84e28e171bb4025470788c2182a381c3f70706390a37dc26505611a2e30f868a8def13ac161467b8236018431f867a879713bc2c0412d879604b2379c64100c11b6e36d80aa8ddb18d431f80608dc3125408d4015816a37bc00a46dd8346182a096c12d02911b6e73c86528db3199c73646d3873a02b2366c0b51cc2034a364c26b05911b1e2b881a48d8b09ac17c82aa8d7315bc30546b79cae017a138c56b0cc60942137c27104de16aa357c30304451aa60218e5a87a70f4c1ea46a381122e6a007c357001d0ca602d83288d430154724469d8a2e37e234dc5f31bf91a560848ecc8d230d5474f406380aa018a346c2ef1be5012601f8048809700fc025404f807e013a26bc5af09ad13662d784d882eb01640ba40d380ae034a159c0450565017e02a805e864b016c19242b1808a0ac215bc045056d054e0218152816b010405a432380b60c8a030c05500c10e962d883a4874716c41d1417980b205e22ebc5ad0bad176e2d685da874316c41d0417780b205da344cda31b41136e2d784da89a716bc26944d58b5e1352343c74d0e811a163a686a88d071d34346467f8e9a1c722afc75d0abd19de3ae869a8ce3)) (q (ReplayFast.packedGroup 6 0x70c7564b4b8abe2d2a7edc36708ce125a0b9c4bd1fb5048e09184410d2605ca7edc2bd1ed5381670285d89fb30dec6de4bc7897a2f1a600c37b18013f5e56f856712b13f564f183e913653f4e22584471609361e6c38a529fa3070c1274f1f960a0dec56a4d8787de290a578c9b907da26ba54dc44b088e29aa547c23f17f50f8e54d8f1f151e0f8a55dcd7f199e124c6c34aaf9f9a08c254dcabb15362aba55dcabb15aa0f9c5494a9b87c20fb454d4ac38582143a387c4450e1d2abe55783df15e10f8e56183e315311c3e70d84690e1d35562d68df684673f341194cc392de386c4b24cbf997e355424a8cc2997f12442478cbe9f9f33046a984931ab13f360f481eb004526662dc85b713313f2e0568e5f02353656234870f1b292fc62bd8bf09f932c542b3896c9f8f2ccc2b389849f8b14a42f54fc38ace24627e0c46308220ec2755ceab0c1d3c5623a8f149f7f159c4ba4f498ae63d227dec5731f153eee066842e9bcb106c6f24fb99d4e0c627dbc44b088a2b227dacb290ad226027d9c46d1d653ec6226844510fd3d7e2368f5e9f5f11b47154b1d961a111458e4fad93b611144e94fab8a420fbc7cd84d49f532124222884a9f4f11d45754fa58b4e08c27d1c6ad0bb13e861f38aea9f3f09ec1d74f9d84f62fb27cdcdc10ba93e662e685aa9f2f15942b388129efb15947be4e318c8e38c27cac41107553e4e1288ea51c553e466d48f290e8e123479a4f8f88da1db471e4f598386372a72ec57b0a9a39745f84ac5936e11144dc486590ca1114224886690cb2b1422688649c5f3d641e84bed8aca2fb473f4e03826a380a5f1c5690abd1c8613f8be31c5e1c8243cc44f10f11b5e30086d69f1b111c2258b0090f3111c22588789f1717cc6e34f898cfe1afa7c3c57b0b7618327c2c37b17113e0e09c8dc29f0316cc11f8df68ac308fc2b04f7f87d6276a7bec56712752ece33f8bb29e7311bc3064b358896209a310c6210e8d192e27484e5054e2cd2324c6510c9619242de8f389ef711bc7594f3986f211bc79c4b898b622e227bcc3ed1b513dde2908be29edb16d47b64f7587c20fac575454d897615ec2a64f73822e09c23afc1c10349094e32c8663022e090411b80cd0ebe094c02e81c1034d3dc66e085da9edf0e4c06d843a9edb14642eb4af7963a0f7457b4f6b8b9a142a7b4c5f303c62f227b3c3e110e53d9625c85651bd737ac26a4f638b9a1452572cb0107ca2b9242dc0cf10b53d862de84751d653d7e2378ae29ebb118415283ae9eb716cc3ad4aed87de0f9c5764ed78b6e3b5a387c6ff0e1d3d662d2850a8eb315943ac4f578b7e183a7aac5cd07a13d4e25d85b51cd63d0a7a8ce0f0ea93d3e773876c9e9b0e3c0114f4b87d60fb45564f49853239327a3c27b09c53d1604d80de9e871d242eb4f418b8e142a79fc57b163d3cf62bd8adc951f0f941f78a8e9e770dec73a4e0d86f639d42d98e0c9e730e841df82cd092d3cde01181eb0d3b0e3c2d5468d8d3a1a3279acdb51c553cce0478c049e63159453b4e0d9c1a175a2a9c4bb0af6154a797c27f1bfd3cb6296850c9e570a6c1a84f29917236a2793c2a7028a139a792c55f0e922e82791c5af16a93c8608b8a8c9e3f0fa41f583dd15413c762b288929e37159458d4f1996923c0657d860e9dcb159456c4b558aca12e45aa4ee18b6637da76bc3e51bed18c62df863096b315bc5ac40af805e02ba269c51909a53b3603f8ee09d27099c7494ec5810a046a1e1c5b707853abe1b38ecc9d0715c47804e7b85be3b126b1ced71ac52f8e2b28e8297ab115c73d4b8d81060182218c38108612c3e2228b0e8e17020c385400f811a003a194c35b06511a8601286a0970f116478d4b8586a62f525bdc02b1dc92de62328eae967715945f1459f88b22cea2cbc0570bde17c402d8b871bf62e1402c8b7b036a2de40dc8b8d0b3e165c78c4b418ada2d021ffc61307fd3c6e06c84389e3313cc28a87ec9e2f0f143a14f158b7a183215ac51b027215a45d940af873a02ba023c2b5000200340234f138252055a732c4bf0ada139234ac093004e1a54732804a9e2307741194bb5976a08e411e88449e1f08e411e884687870f841bc83c29dab116c1d54ecd85b2358234ececd0d391a367668c310d1a30ca766ced51d99012601280488867028c2194f0d80663782785c12b02913c261c2843a9e0f13240114f0584d60b025eac2670645012603e8bd5009110de051843701c93c0e2b784cb065a0c82780c1810349134e2da84b709a6175a77fc46502093bf623083ae9df7111c1bd83a09de3111c1bd8ef09df318346db85d89dc300ac7704ef7886a037a77ac4a109093bce084808b117d3b7676e83749de31bbc1d04eef8c2612ca776c4671da13bae1288ee98d7e3b9e3a58ba0894f12a4253860a9acb04441de80b49ac3358417282eb1ae535866b082f11ac90dbe30d836e9dbb129c76e4ee581e601fc0304ee38cae19aa770c0f30cf53b7e2d283ae9dbb12a41a1860a9d8b0b5c7624edb8c520dba76cc1711b3135d62db85d8893b045c24e42db85b60b9c6104d639aea358c1798d649aeb0ba41758d749daf0b4c16f82dd1ad53b5616e82d905be35fa769c1250d513b4651a8ba09d9f30b41678c269bbb111c6ee4ecd9d9a0bbc1788d749d9b35c41798d729d9712841ba4ec98baa) (ReplayFast.packedGroup 6 0x18367118e190c1925f67f1855c8c1b1f842d78ae11d462c642238a8d130a183457e44738b8e11ca306c23f1ec111ce30984151c81080e2de84750702080c306404d86e601320e2c1c508e63fac58d4973847e3d62239c1c51fd611cc4be89731612388c59581dd0d3603343ae8e1f15e525ce231838501b225cc213497d9fd6388c0e2847316562b5c7518abf161111ce0ee847292b712ec2a74587837606d43b244739c3207742c384731c3e07147f58ffd201911ce2398e1f0b0d11ce23981c51fd63ff44e585671cfa25f44ad89f09397254c55f896692b716e42d68df707d6256a2c3ce7d0b0d25f64f49003047e2afc4a9458788e607147f58ffd0b0e17ec7d6844514da272c57145879ffa11cc0e28feb0d3603344be85870ace258481089668b0f27545718587139129661f28abc93e326ec55f89d293d3295455f8a6c93ab16b476b497da0061d74531823f12c111ce0e28e231fd6077434d80d9163a2c34066897d0ace11cc11f85871cfa27a22c3c46d0b7e38ac3b58eb30dfe161c6de41c583ba07124e5c3e51f2125ce23183af0672040a4a5c5cd0b5623462638f06838b071446885b31396252c4b98ff508c63fa41ed8b5107622bb414b8aaa939738640e2894b12e615a456888d10b5e29e411f8ffd11ee3e342918f24929712e42b288d10b6607140f981351b86241629188f891f711d451a48f38b721f9a471c291075d2366010814891a3388c0e28b2487832d941e0489f8b2610aa44ec565027240aa3f3c4b90aca1f9a33fcf7109a9163622588d889b32d6c7ad876c89170f941f5894c838b13640e2848b1c32227226cc1f1043613640f9869b019a16343ae846d088a04d42318e7d1c3e19fc44f85231da119fe2d9867f11c629944e588c7847e3f72453c565204d19fe2b484b911f6229a2c6c4d903e61a6c06c81350b5e39f470f867f12d629c44ea8ae50ad208fc7c8858c914f370c29188c68ebb0f943ae467f9c3e19fc2db85b9138919fe25c85651b863eac291900711a113660f8821b11e611b471181f309b22a2c4c18905047e070c7568e7d13e113662228e230fc21a6c06c80cd026a16bc25c84d909aa3d9438c86fd1509136625c846d088a1f8423185af1c3e229c52c88fb0a4a29a45268e1b1f821c0413d867f09b123ee2d7823f0ac2152c326867f08562cec1bb8f9e91e707cc34d80d9026a388c4a58b1712de29d43f088f3038638ec33f8df3167609ec47d4a859c36387c534823f12c9252e53a823f12dd229e70f8cc3114e1c04292867f1296136413d8fc094b3233c80488e691f723cc2928fc1154d22761f58ffd157e23ec4b58a710ad208fc7fc8523113923ee1f585b30aca40bc2b28ffd157e148c450889d88960fac7fe8abf0b5a3e04464448b9c323ff481481c50b6616b42458ac914b2255c7db846d047e3aca245cffd2052071473e84b90b6623ec542889d158a122c7684ac58b6616b45f781391fce2312542c5b30a46231444e823f12b6111446c495b8b6616b47d9895a91f716cc542895b08da2b1447d8da511292b16318890e950b17ec2228ac51f22294247dc52311f5256e2d6902c91f716b446c88c5115211142c647e78a463e0a354c1bf0376143a239ce19150907160e28e231fd62cb20e2cfed1c4611cc59184b912ee1f844ad85af14fa08fc47d8fd3160a3c7c2af876b17e2071473e89e2838b08fc2af876b0d4e1f9c2df8e2b1b8a2f046e58f6108f2075c0ec81c3038a1aa445f81fa91f7388c239897714fa08fc0ee87e101b208dc0b788fb0272070c802824e93b319dc35e447383ba386471187e11cfa11ca3f0c5690aca260a239c1dd12b6388c751847312de246c3f08ad488e7388c4ad8ea3089607742d78473134e27c44ec85610c9a30043f0c0cd0d3511ce22585af1c063a8c22585af01ce2ba47888765019a05bc2df8a8d047e15ac2ad8b551d662d8c56a865d0c46016c2398471026a1f840cd8197167602040168ea895d33a8c22581dd0b5e2d8c09a869b019a06fc0dd85bf15aa29d411f855b17f63d9475986231626145c2378b3b0a1e2ba413f82bd154d2b56225846d18022e44715495b9fda388c56a895b14ba08fc81485af1d462b34222846d0abe1dac7158e7d138540c6332863ca05f2804813462d8c5a176a701ca8b047e372c0e189049b8304e46e085da913b07cc701889ca05b253c528823f1b96070c46c502b8a46409a814c5690aca255a813c5d51b8337046f950258e3628046f95023847e243a2ffc11f0bfe11ea810c5bd070211d41018610a03f11d4715501d80ce3bfa80dc0cd01fd1b7e36f8322975b2eb4308501983d61a6a80bc4030bd53ed67da85670aca25ea80ac46d08de2b9a562c44b158901ee236807aa027104c1d550118af625fa807c44b088a2b2a806c44b088a2b1a805c1c311a513d60a784f4a013386c3268560a00f0a5c7e050058d7a19dc0cb500394da08fc4b35001926e04e4464427784ee0b227ffc5af1ec93ff606c869a8ac3159c2b04ffb83ba1a6a6dccdb90bb13fe62d8844b18ad1d762db875c9fef0e346e44ff59c3229e27f9cdb516d53fc61c685aa9fdf28d42ed4feb9fd63fb60ee8e189fd7388c30c8fbc9fd308fc3ad88f70d7e3f427f3c23f1e492afe2368abe9fcb085471b4fe38dfa10aa7f0c14703e53f7e01d81029fbb)))) (q (q (ReplayFast.packedGroup 6 0x27c05d46458c0619127e7c57115c91b8604686e0997f32fc7e74887904e1fe40a78886a05f12f429484e4a05b09cc164412185aa048236bc6d70b01125e1b28359092d3e362b68f8c840301040218200a057146427b5029865e1d125b9c46916e5405e1a9836ca027172480b44d987ca1362804c1dd0b5518b61bc83e10c59401620883ac8d0f1a1c3084ff9848209427fbc5a90b3a0f523b7c6250edd3fd619884209fe3084471b4feb88923fa611e855e9fcf084438f4e158be238527f1c03d14113f76707842a9e4f0f847938a26980f16fc6038e2a9fab060c0bd81c48cd3009c04a80e9010a034c334804a9be704441dc8df29fa70d8474b4fb784e637ec5e884c505913ece1ad826905613eb617a87309f57025408380d29f4b026c77b4fa384ca0b3c7cac39d050d3e3625f843e9e1311547844f85898a228a7c1c31f06413e062318f94877f0de41df4f719672012a7b2c2d31ad13d6e22583eb1f453d4e0e985449e9f07540fe4f278e923c7e3778cfc9e23228c0c08fa4914715c4451473b80d61cea43cc4632025219643c88649cff15dc7934e3b8aca39fa5a6c57316992f562b78bd49c4f114c71d4a8b88b22a2a261c575098536ce2e58db2971716b45c546d5820e389a1a5c0410da90d261a5860906913c1e0848df29e030b94014804a97c716bc5f14ef9881a3b5245cc8b90bad126608b844d09313b8621f81b50a2930ae6b18c25185630ca5e0c1e517813b5e7e6802301aa0e3c7204ea9888e3e124e1c0fd17860312334c6690c6926be4d789c296270aa458944c3898604f427241e783ce0392742c02301aa08ca721c38d04f1390605b80a495e7078c57945d18ba23fc271fc1471985065e0b8819693e327c41f083ed148938ee23e8ba49c13014c0634d95888a3652701c295070e0eba34ec5cd0d39143e2878ab704bd2a2e06b8a8a95872adc5614df7835a06cc21f4b8d805a2e32095c12b030d28261368022940f281c50483ed1425281e1f58a068ccf02d400486669be7024c05a4af197fe000a4d7caf107de26ba6d0cdf31b41303e11f8c0e9be72f047fb4dd5847e3f42211ca3f1cd6108c1134c578b5a315a6e2c23904a136e611c8b489b43076c7424d8784762d22689c32b068d30ae1688c2a935f26a44d783eb1365330e5b281f09833173c0f285aa946728cc2378a209817024c08488be82c709ac5b2415b82c6302c0ad8cd2981f070c0ca4a0787de281a5f7c14f0a3e37525e0c5d10d392e7e6d084e496cb077c0f08022968f16b477041e583ca2d1a5aac5ad1ea52bb61c58ac882c7058c5764b4783ce008a595c5b31b712c8e2d98ef88f0f349c24a8cb882d7010c01f816b0f0d2c7611c861115f608a2589c295161b39dc0f981df0045058e0b1815918192c1611c8f2882bb3064689815d19e52a162338a8495e7174471f4a5d80d63822526c2391e0208a24e1cfd51385291e5238a4d14ba0fa453e4a479b0e0fb41f58a4695db337c0ad8c0e808f01140234a1987423bec1bc8a1895d31a143b64ae588be2e0a0b2c463020905860b28cdf02c2303a39dc4650e752b5e4698ab30a3e2ae2564c45908412b160ea8aab829e3802547c14f19ed2a2e1c9843a82cb057c0b28c0c950b3d3c75c49eb88be1d5a097cfed025d260e2d988ff8b5e2fb41cd8f24825f39f4097456186e612c2269c523114904be0e281dd0ac2174c80e860d1f6a0f6c54284d303e61cfc29c89cb000a04d42c38149018e04bc09580b10eca06fc55b85b30bae370c3a38591097212dc35281ff13d5134e0e2860d0ac23ed454287e103ba40741ed845f06e612ac4c184670c0a07cc09a858702920084097812b06661d941a381bf04f6134c54584db1676145c2918ab711fd2a2e5a38718950b071480e83db08be2a141b98a8a93e3290c1f38a4e92fb2e644f8489d86f6111c4be45619c4626147118b3303ba183444e85611556388c57081c50fc22c64223901d0b5e14e40f98587029204bc0958765037e2adc5468a8f16612ade2e6850c95570f6c0e2845f203a2a2e07f80531786031a2b0c89d03ba18341ed81c506e62a1471184ab15c2119c34d8b33019a1f844c285af1632111c1bd842b0c9a15845464a8583ba0714255869b01b2121a53acbc301fd27c622f829706e6390c1c389f10c0a0ccc1a349f188be12ca2a8c16f0aa101260c980488aa30c7c2a842c584d60b124e5c5210a46234a306c60d1cfa22760ee869b01b207145f3889d090e077434d81c517ce2f0c22f83b1018e391c255489d881a0712306c1dd1c3207747da860d1ffa272c44e8447162a25b42d98a74913b16bc44e89f11f0226024f8ca8512da16cc3ad87010eda27c473e891893e307146d48e2b0e9211d438d89631eee27c44a44a85913a16bc7c0489d951224fc2d9889d119929d644e88f094d3148c4664a6586f60de452f49cb95be25642d9889d11bd18360ee860c93070ff45cf47e188fa167a306c60d1c463fb43f085af038a3ff457089cb13062a2c58b823f088e15747c286fd04fe2adc4f8c3fd06e61a6c4f4c37b088e03344ea842a93972b847fe89cb1309275623384aa93971f840e289cb06e62a3411f8b19088e0dec5c4827f1571272e3f085af038a117c546823f1632111c1bd85611712193413d827f0d3603343aa831f068e2ae430283fd0965) (q (ReplayFast.packedGroup 6 0xf7c32440198b9a0062334c1070cd1423604690b0824302340904f398b7a3ce216bc2d7211941ae195906a832f159c0cb412f899e04ba306c4cf0c1925f6204897c9af70d6c6bd50ff8c2e43fa285c2190a151bee1aa86faa21f15dc70a44c78b9a131a716c19f1c59443601a809091c711844714fcf8bde3f3a81ac07d20693f4e1db8fd29f5703a47d548ed88aa23b2386c56d0e192f7e5ef85f1000617bc6fd49838aca260a7c8c5fb1f21344e22b8d12809b11740264c01888e3002885c1b90879442621a847ea0eb01fc83a503d821a40f284dc45d096618141a34333886a0cca69bc2d12135305660a8d369f1711742b9837305320d1a5bcc311061a2de25aec41116b935d66ba81c49c371a140fe4bab975612626bac5771f151ab63568d7481db386c0768b729cc314b4730410f821e047a324c44b0c9143ee08b90faa20f074c73551058c2e2cfe5de8b3ea207103470e510186f6406c2154e2f8b9a0af47174f258b5a3c9287fc45f09593a1e2bb8e86a1fb18042c050fb9c563a947fc4de58a5a379287ccb310af62cca1ebc5cd07ad24f62b285691279399e25d8e66a1ef042c7f750f58b5e16c454a50f3887a06e419047878f0e34a27ccc4bd1f3104ce0c281328e3f085438f50f183de16742f44da183b63682712ce2503f943be2b78f8aa15f15b485750ed83aa39aa875c135177143a61c58b3c96d716440fe464586aa0db2016c02d050e19140304589896a16245b5843ea1cf42f42d290289b8b2d1c5138a390ea612343318dc492b715ec4ad4bfd880e2ff25ecc04517b1409e1f290268b83042408d4547896e17042a3489f897e42f42b990af17aa00e40cf806c90630a6482448079c7a1dac51f86ff113e089a402c831100e08e44024831847e08ec4184bdb8486090449c4b938b622e4a03cc35f17b501ce1f886f90cea1b3c33e82b100f201cc08d505b86c212441db82b120b60fc223dc35d092211ea72fc6e11cbe1b4a872c0390205438e50e8143219943861c983911b912bc65b28af10b5500662028018a1bf10f419c81a89d6f15bc75b40218042061c0dc8f029d030fac44a4bd9a1360d8c74040eb805a01fc0758bd901a5437600e80170291436e2b881810351172e0a38b628a17106c2e585ea898f131c15f850a9d3f0af474f50d982822d8a86bc241047220e286ac3731bc5434e80a8b0283cf078c0f350d1837a10fa1d4c38307512d461fd8b50a19f07845b34297852e4112866c57509cd432e2bc8f8ca19314e428750c78116072a862c1ff077238aa5a1cd87019a2d0c51c50c39baa236a860c23f17c542fe2b88181087942f61978714a17705040f950b98c0e1814036834e8e5717cc395489d8b62227252ec57714b942de0458e9c8e3b023438e4bdb84ce2f6a1a8c45706a142d62b78740a1670f941f58a4ea0e709a48395099a132014a858c35502120b541dd90b1001a4252858c2d502120eec1a550af897e139a5f9c10b17e542b621a8486a157128423f4dd182163742854c35306d5429e042804a86970d2c15846fb859a1bea5b0c23916c1155e26285570a19429622d83ae9ca313145e74dd186ae3942333c6e70dc63a243334bcb84e63742137c26f1795428e0478370a1430bec8454ed380b23b4a84fceff1f491a2e3458152a05729dc1f58a5498730fac48746219eda18848154c35987230d2815c4b7205542762328346a13709945e2412186aa048284cc01b05850c9680b85490dca0464192509786e23b1c0254a2f945e0db284ac8bf0696058600882b082bb05840ae509381420372848c241047220ca847c23f04822022846c2d9059a309a845c03700a5422622e8b82a10f084c38f508586f20f841d14e0b9b52382c6cc508388123b5275dc3fb1d75420610f9012a0ff114c305507d8aee371a83dce0f085d41e62ce85a70a15358628b82df1ac1018e03e8062a0ef114c213507581d6046a18dc373063541ce74c82b28c9715cc32550718b3a07ba76fc57309c52d3623082a31dbe2d32837c5210b6e3e6a836d06d1076112c41a506d889a113c509506b803e0e443a2c0dd0e8941a6529844d10893e6e7cd8e3aa0cf148464b5065889a112c4345063a0c6288c2268838a0c71124222883a9f533ea4226844914d53ec601180db04652c067d8888908922c02830c243089a157a82fc467167902d60498111016941760bd8230a0b71b3c37c4f0181123c0282cc5b91171415e00280c69f4700bc7d14f63956e3d8c15e8538a0ab15c42e1c4c5087d13d62e184f4a0a7131c2d54e399c7206923afc2391b32093c0b7875ea0a30f1412f41978476065a827c1bb0a29413611f824ea097077c0f750478aea050c76044e58aea13921d4c46105460ea25e0cbc100452e1e1978b868c5f16e428f90470c5e2e82823c14f1e9d3ae62368eb887830de42de8b5b08de0f741e04fcb881a0ec277bc09302123f2a64bcf7707da3e6a112c1d5044908d62b88181046a08c42d380a11dee10f261cd047192e30e2824c57309d1411e0798c3896c32d846cc504588c20ec261dc5b1089e157a61ccc3b01d230e264bc0f1192d41068219041120d410e82188fd0a322402821c51f0a462c9a820cb2d0a362cc281fc525165940f604b80b4a077148c3ff5039883e037a81bc2f51e0940d6012804aa06716e42db89aa813f) (ReplayFast.packedGroup 6 0x1b8429581ed09f2068c2438311096206bc048850106260c441658b79016204340c68cc1197e318c64f80e910e5027604e81f10b52140403980b101ba141c0dd8019200a082a0c6c04105760ef46be8ca51b12063468f42bb9ae2328c6bb8d19031b015c0c6420b98ba34a46918d2507760e74560409d806a07c40de82ba80e700d4039820b017a2bc40f8809d03b6330c0de84c70175082e1058af0857741e4132c2bb16c9082e09480dd00e606ec105832917ea06bc01a86dd036a1d940de82cb18da30141328bd91921099663f8c7b18fa31e4629850b04ca0e740178cfb0da12f660458c8f190e32145ec8c72980b042c6468c8518aa0e744e090b1142d2f6602c8bd8865304a406e81bb006a1b8436e8bf505fe142428282bb16ca068c24380c90962087c1944bf580e60c040618d1d03e1082e2e781db041501ce0398af19cfa3c4a3a6c5b7204d068e2f8874c80e700d409480dd0dba01cc37081bb0a5a141c18881a308ce12c419441a3806a04a406e81a30dbb367c80241a3806a04a403986e106221b740d184870961068e09481bb006a06d43b284f909fe068c040906b15e11b7601a812900e61b8427c852d09fe141c36e85f1019207b43a6c5ab01030e4c04046e180320e347a646dd88fe426464941a3825200d403984f909fe141c0d14329a13232320d1c4590be2032407f81ed01ae16ac040c391004501ce01a852b012213f427c852d09fe141c28083110a2e03740dd80bd1cfa385c0f881b5035e16a404e8b6520aa0ca480280bb1c860f44233808116f2068c13181d30b460b2c09a8d1306761b740398e171b4e1b843a68fff089e1124565474d93de28f458a8fdd15bd1b8660389e68ccf0fac46f4073876618642448c5d1a5232e46918d25073a01ca040ce9b212631746808c9d1a22020462140a3803e028c578450b990231ec69b8c7887af15dc86a40dd861a319c06e8f130a160a64820436987c20fac47040dd9cfa0c3417d8035025206f41b48fe311a23d0406e4369861a06d40dd8035053202443b281bd035e322c633836907ad03761868129037a0a640da81bb006a02443b28c8b035e319c06e83d7861a318206ec0351c8e0c3417d830b1b5a0f5c27583690046098c14680dc8653086c12d40dd99920b2c5fa9099091212c4637848701ba107c0738329195e02341b886e70dd23a642fe82b30dc2042463d43299992428c37386e50dd23a6408c85fd056632ec19481090dc10da601a82fb061a41e47238dad0616007c66180a51c42086c5348577034e0ce468482cb19922974070841f06d2023c1b686e50232199c65d8d7b1979199e664808f06da1b9408c86e3065201040848c050cce1d341dd8d028e9b353c3a68d48865332446438c73065232221b4ca5d01c2107c66483d709d60b2c5fa909909120da437281191a2a32ac0468d05021231da655ccb7196232cc1948caa9a2b01040228c7a9a133e045b880e09a0b0b2c84c8a5d096230146d384671d5a1ec2681c05900b63432665c24104e133261aa835906a635ba5faccc11aba32341ac808d008204246648d6d1a122fd42a490fc99930424020808d1aa23414839912e99170c346c24c6f896241dc2434c619c8e31bc0dd8c6098df322c6818d8518ce0c2c17d8e47028639f47898dad037a006483c8e2118de332c66483bb15ea23942918afc9a070a648864c8b9b0a0c2c17d8e47036a06bc0dd81bd1916024c6814a69950629a45464d03991634546a58d571a06354c084808b06c601641dd88be9b0b0bec05e8e3703e23c4c68ec1bd20f1319e0de8e7d18ce3c4c68e82fb20f207c268ec1bb017a323a687c35906e1319e63381bb1989319e17d830b18ce06ec6ad908d1a99319e084830b05f6391c6338d7f1ae6024c1dd81b5035e343c68e81bd00b2022c45f83631b0944862979120a26f12fc87950999b562c9457e83dd15c13f6e58d846f15e93266525885f022e2ab2635c571099a05fc21f410d98d604340848c9898d731ac0838c6c81a306040684f3f9e7e2c824d1c5ad13453cce06d8de787260292280c3030a02426255bcde7156d381e23a8fdc9b6f381c7ed8b3c999b36a46db8f568d6f1adc666848f15751ade2488aba831b0d6479940f184923f3434d4081805602040c6809501e21ada89ac1a103e91bce05586570de53a6e74d80fca26703f4082845901c944c61458d129d373a6c729512f80b23a7245ac8ad116a0fac454512d8c121814259512b83023e325ffce45003e2ffa894c32f2169449e2088296a24b10445cc51239cca0a6429b461188da1842712ce2504a11c4e3898ac498132d246048ac49b7b0fe41d44227947e1bfc11385931b79383e7078b0ea2430a64386511f87d63772779c5b50a3e175a27ac4bb09e911ae0ea8da91e52300c3a487530216024c7838a3f0cc63a246cc8b49049e19f402c80e91d1e022c779846b023544762b28f24a237160c3a04fdd889e033c1bd8fdd1691201e0678449100d1b1601e84e10d893dce2268f728c4316d43105119947e08aa88bc1171ff141a6834844f0896212a798cacf0aca2b425d5cbab1c5529e67988a78a22b32fc17f80c6a227279c2b289eea2232a0c2b28a889e432c94790889a87a70e2c5d2873d07a542c60ea8c06a0eb027405d4e67820e41d26bac5bb1ccd19268778d7487bf))) (q (q (ReplayFast.packedGroup 6 0x25c42d894507b60f847a58a9f08a6389c23e873707a61cf413983d8928b282c5588a970bb61d2451f89b116920894066816f10be30ec8738c66812f068c04b445183aa16cc6668da91e521d243a387530c62042c51f86a50cc60d9411281fd16ee022c7694097952e040c04b83e108a2216c50589451692033422c80fe928b3b9c358445187b626bc22889aa812f282c081845910b643d455889b10b66176c3a48fef147e119c5a48225019a05bc04b843a90b7251442d49478af2119c2804945941608ec486cbbf1291114623e87370e7e108e19b84aa82072ae40d1890d020611442118a971e96174630b821b167d108e87a89b10b72282c0ea85db0e9228fc5a485d1152e108c552490d8206216e505823d10bd040e0d1810315710f8e2bc816f179d040e1f184510206086c42d442388463fba081c9b10b7217540818a0b152e07542dc90f50c622a94211c5d50e921bbc77d84470846134479241038e921bfc3778a951546111c1bd8efb18ae09ec0818c0290b70f6c0fa822301950f8e1f18ab88d2b09ec08143e397421d1c35284510d2a24342dc885b03aa07fc0588eed07b643fc1f18ff71c31216e1ed885b140d24361ed89af10b72ec4768469588a22e8455887490d2a282c5528a9721ea2e843a485b9047617ec2fc8b6d06f609ec87684b90e8e36d43a486ff08ca040c4a38faf0bde15bc42d410388ca040a42dc75712891a5637f85fb0bf226a44c489ad16da08ec1bd846504f6040c4864451834611422e8c85b154511462e88ab908a22e843a48a3f1362282c5528c5910bd174612485d10d2a0f6c0d18c7f148e2ae47688eeb09222ab234ac3db034614e463f89b28ba309240d185390ba20ecc6ad86951a5926ce30c8beb20fa247a34ac0c1018633146478c1f18ca021434a485788be03fc72980c88ba314e40d185d108a2215c6398a91141a26ca548c3db08a209244f885b30bae1d4c331825110b3319407980e9189a3284002873d018d215e29c81a30ba211441248beb21ea215c42c8d5b1522107463c8c0308ba377c2518d5f15432a9423a8a9e8ba309242e88d5b18fe0f8a506ca99141a2a9c7038aa09807300c5584c7398e62152548c44f08922a4263cc55d0abe36d43a48c79154e407c5504859936626b464089aa90af218442c8857190311d47f74c7f88be1cfc07f80051ca6031a2e8c0e704921074244845f0e7e03fc0028e53183e31946478cc5010a009c08485d098fb16bc6e940a5814a3d74011481f903e11244d64c43875e2ba41c48387028227d609d802288a3424422889f480c730440318c4298f707d40f881410b52238c6614c79a0661752629c17116c1247e62989f5047e247a63bc0df21ba2d8a639c86107c2215a637c5b7134531b612688a298cf159455a475b8b6e0f843ad4931a11e210c1218930980715a44a441978386065a36ac23b1aa9114611c823d1085025e8738377156a12e4876401383aa2d2460186d504a2025c07780d300261142630cb890b16355262ac5b91aa9040e035873b02060c7c7dd4723898a3b82188c3111d8506a62bb806b03510c46188872298a708ec11c8930985b00e45b1422f980a08bc8144c058ade0cbc0df832697eb02047fa802297b305bc8654bc18ade3852355c2910d55173e1e785cf059105562b981549763119c87f4b9b97621d1a574cae903e52da60f985a91b152cde11e8fdc95e307cc2d48ed488ab11545b442b186aa0ac2574c5a9075d21ce2b8860a8d5b0f9435646dd8b72268a315c2410c551b4620b80c68cbb1af412744ff889e13fa2f2c447220117467b8811a8a1739246c54509889e3c9a283c3791d9114162b290248a033adc2d28b3c89ff0f8467e44fd866a12aa263c185046d12ce2638e1903c216a42598b5f043611841d7803d0046380c39a42d785ae30c47b28d72898f38640f085a909662d7c0a084c689f3169c2ce8d1d0a210b5e75782d71859131e47180228967077c70c448b85323b7a207c52f053a103c2f286050c0e2e6a1ddc46307610d2e2cc859b081e2cda1a0c48b12be0f844a843299d4e117408040b981720322189c5a903e50c4632e81968347068c0ddc9cb1562069e29388fc83472ae481f8906831b334424a8d8282532c947a58ad281bb2ba471540a38ae63b02020c0350082014a006d095001a0d2a04ec0cf204101ce1f08af880832bc404e812901ba028c0d7818d06ce07b40dd8073016200d402080c3043e1b8418a81a70a1214140d18487222a2c9215dc1c31309082e2d785b115b5010604e80a3031a0d9c01a8f4901220aec1808297034e06ec15e80dd0aee01cc02082cb06220d1c0da84570902174c84c8d0304163562188c129037a00d404e85050a120af40f681a3036a3eda15dc0dd01860c52105ccc11a2e022c6e841a788ba0374051818d06ce0c542828509025206f404e81ed006a12cc3028e4d012243540cf81a317a2426a0c6c18d06e602740c68035037606d40d7821f04363d240488577034e0cdc1a08003041d063601a812901ba028c04e86dd00e602c4370821f018607b40dd83150a1214140d18d53090e12c484c410d8ba22f02051c09d025200d40f684f90a5a13fc18881bb00e602c406e81b50eca1b8436e81a3090e12c405190990219028e05180e4821b13f427f809d037604a401a80730162) (ReplayFast.packedGroup 6 0x101667d80a30a2e352c56c8b1b1aa20fac6d482bd080a1d446d684f90ca23d5423384991c3244426a8ccfb1a963ed405185171b5636a43a986631aa2444410d8b5f03e20504132c26509f1354658d8d4f822e09426a5c5230aca240a6a4c4670961347e4f083eb1381347681d88929a33276c22688289a2f205c49f911712e934563ff851f112d329673e8ca5116533ee73e89e70a4622ca64fcc9f0a46332224ecb1b093a224a668ccd110de11345694cd18896113c4454073993e147c0398adc99932b641f08af48b6f16dc2dc89cc994b147c4f64be79ebe2f9a52ccfd50ec9287609d81f2941b33244dd491d99f6247218ecf7514b10c562d38599143a09de0f88277063a0c5405e8a0d1bf509de20280c304ed1976551865d109926f68168fb893430334720482b934226f44d4882a93bb27741f589bc8a17036c80c41eb83d63cca14fc23b13f90a3628581f1053e0a345b244c9899214424dcc9b9047e08e448449b9930e08ec48548c1918226e422688209503090411f881109b220324f2c9e5122a159448b49e58ace15a44f2493d927a3df45404c618b5a16cc6d14c558b9a3a7a4d5d06513562b3a409c4091731028e051851c834f112c6aa40a3834e028c73e85d30a2e204c0bb4c29827e367a610c3891b9124ee4f387e90fd606241208cd114711c1e2bb8706923f112458545219652279c4bd8a3719ba2a0a0d3c517034e204c05141a78a42069a448cd611cf630841718c28902712f4652445194ee114451646d59026224442688851f2e3e445ee465d848624ea0ddc5b30c1d028e28b81bb208e028c54b80a30a4e237a051c1bb097a145c36a8c550cba028c630891f07b632dc684c45f1b92041407f80050136031a48fc45f11de145c76f8cb704f6372407f80d701aa247c7548aa498c3145c7a581c5123e23bc76f8aad04f6112c630465d8daa315447789311496252442f88d31876070c32e4c5583762d7c0a3821b097a145c65b8cc28dab06ec73e85170a4e0fb468486d5119a2294459890319ba2f74461844f088e077434d87ff01b223c2051c517014606ea42cc859047208fc4964859927e08ec50146d590b2149c0dd86d50c2e22947de88c30476315422388f10ae6385262ace7d0a4e06ec45985b90a2e34241f68d548dab149c6468859038a145c0dd85271a120fb473e88a51166230c2dc86d49327246411d899290b306ec62a844f0896111c44588810ae6216262ac5170376149c62a8d098ac6366c7604c558a4e31543ff82431149341648c8243105931561f685271cfa31544594b35a25a2ad619f873e91ef07145908a7b13c225d466e8a3091df2ad42b389488ff3113c22587f88d531aa43b248c1889e2cd23fec8f711821ff411388ee9a07298c5ee896099f708e411f892899bb05c47054cd19b521d4c3318ccd06ca3ca4127810b218d332622389d2998b08e42284cbb89f20afc5b24cb785263b7a659c8df0a3e2b72658c8d70a3e322a657c039020932ae466851f150d32961518ede86332b2439e427784ee0c62651cd9f1df1328614c83731f161c346fd8314975f2ebc3074c9f91be0f844724c998a3e25fa649cc930ccf199c47c4c938a3e2c7c1f58adc9923145c8244c8f991a147c56e844b163d323647c844b11bd322e6ce88a491af2cbc2b3897e8a3b1474469851f15651476293851d12010da61b488d682530fbc0944c89836a4342643c93704862122642c5171ce628742714c81853a3f0263cc51709c60c740288a1c941f283c1f28a1298db42cc53083e114a531667b38866883b12cc20e43fb88de12621d4c3fb07512a8e11f82411025247649d823b13fd20164028aa3047a090c48e4be79f4e2bfa41bc241106d296652c8ace91af235c1f288da8413091c1044bb9847e249a5d8c46107562db62308d9f054a0ec25a8c4630b4a0eaa59fd08b018d2a9e41b847510712a8e12088049447111c2258a22947708ec51d4aa19c2e230a54ac1c316ed2a4630b804c813b112404e48078482201a523c44f088e21ea506c0d71bcd1d7606680d90eba2c2a503c579165526ce26c8a62935b11bc1f28b229357419422788849353090461d47cb871a252a0bbc0971fda05da3e4c1dd17711a5e76181cb84f604d45b441779496068c4d889a915622e841068ed10e921d4c1b2866310be09047fc8113022a093c64c8177152e116c5a88e6f154105de3e487cb0c9e180434b8579012e08842278c3b17c6300c6338565039605dc7c28c6b0302160429c815719b926a604b8ea3034626a44d88aa517421d1c6da8e2b1f5e11d45568be7153d26a60d18097156226c45258ba10e8e36d43a4871b1eae15e45528a97088e2d8c09a8ec3156a26246018949047e3c924c4c1dd21b22d1406a8c6c928b186432444ad826a2d8a113c23d1f5e11b406782270ed50fd6233845b07ea12b242cc5f108a61d5a1ecc24317c5025e04b8ab8820736d475f8e2b08ce2d240668f08812f068c04b84b313620f640818249128a0f6c42f8a4b20b214e442c4945936216e41ec8a0b0206025c2ea8749147e2d240668fef08ce3c2442f80cf15490f660d18097096626c404b81031416118c1ec83db16e20eac1dd81650b420d1463f885b8c32371a1ecc5b908c617543a48a3f20362d22081c097141608e42598a4a812f2ae40d18a970206)) (q (ReplayFast.packedGroup 6 0x3540784c29985236e2687c44d18ad32de4328619221d32ae5f88a8691ef010449f88f70ace2842652c9a3193f159c49f4c9793ee05c449945458b721512649c565192507e61bc85b903f12e7e2ba8b9e9927229c25c8f9b192304d413d81a892472f7462b823912452d56120823f10150f0e0468ef683f312ec5aa82af09ee07e41e14c8f808216b43a3874914b620f4541481b848208e440d4803848208fc4014c8592c23b6450d4c79926a211c5308c598ace418262ac9631db2287a614c0e91609307e73b90e3219a169c85d42658b5209920bbc5d302ed302620680ca977b08e46044baf811e343a325cb2f0c952c4e5898b68971714ac62a4b518bde395a1a5c52f06952cbe2608cb6841716b41054207840e41d2471c38711c52b3e2de90c4864b0d4c1924a138be63cda129c44d04a528462258e808a8f16bc2a3447b821611ea38ec10b0e391cee1f3906e8aa338fc0fa41a98352154439d49c39a6a34e41668d3c936f31641f583e510c520fe1218956902b2054121823b107d2056495823d102920de787883710b11c862fd8c970b161c824c3c987126608ec4fb4987847e08e4490490b903a090c485484b97b6212a41ec4b9107924164c3823d103922fe425823d13f9216678789f8907b0de47a98504906324cc121884485a7353460f82d31a8d14562e685a70a2a2d923aec8950dba363a094c5d302511b86668875d1b561b822a2c5d50ea6198c3a38bed072e0a1413e81d503ae076450187b908823334794824f0afa43dc85b43978b5a12e45f683970a891d760e28cd08eb7278422589c08e032a0c56c89a911251b8647b844b14b6270456f895919ba285a28ac2bf0a291aa6568844d10d9136e09a8f9f09b51a560b1894a8b6f16dc2278447104916de4db8449104116662d488e304c91446426844d14ed13a6414844913a5130e426844914d90a864dd844b13b509de401844d122509967ae8b6482e728442228a12814740345674091949e30ec42340739b3e420a020c073008205cc05140738082028c03985750a2e050c27482a1012101ce020807301463d24655823f0b6d03f6437824114b501062e9904101fa010464f80a2808339f407e80730146145c2e9904114d208fc12082391a3a117c20b80ff04ee28745e180c700a209940f980410986357c1f084c90a222efc3064511977e25ea264c8c30a4628da261ce1d1f822d442cd82fb0a2109de03985d314d2090468e80fd08be41040518517057a13e437081f310b21aa46578f0a81fb33ec2e99041014639f407e859904ee03f42cc85230b7201cc2fd80a30a2e174c2028d5114d208e446181dd21b22d8c09a813b0992130c6ab8d5f143a17641bc875b0e921c0438d8ea316761a5447845998a4601cc2cc821b1a3a08f455047119132090c4c045998ba629a41208d1c81fb2c6c03980a31cfa145c2cc8a3703ba1c4444981c521b22d8c09d84c3143a1d7411b8e2d01f91c461208fed1505166611c823d150609dc44944c99b3e3e02261c5f3057a173476b8dad20a506f60de883d048227fa202c1c510b10fde531908514a90ebe0e2891c862b22141208a76837b08e411e884c834f20f42268a2c8123130c8678e7321c501ce0398cfb00e6028c7a48ca480e706f404880730146069c5df8fb4834f16e480389051aae069c6af42778a2e086c70c8b5f09f2099415e80350072270a0dec0910b72028c4188c811e9201cc6478c931aa905ce10d8e1916be077c0f08147190a18145de825c812301cc051809102e6449c2024173a086024603983af1ab216b44188d1500e60fdc226855f0e9216e464985d880e7024467d8091014632940b9807281230c545f283150146145c2e981bd08be09dc82085cd057a1b8427c81f3195e052404884c884ef06f418a80a3082e145c0b9837305323b7c7c585731bae31e42d3859904ed06f63888315076616cc2e981bd208206f44188cb31956345422785ad165e157c3a4856b0cc615743528db51996093c7ab8baf022a044c0af857b0afa2e2c0fd87ed03b222fa388ca9101450c560518315200e028c0398a1d0b66357c1f083730bb212c43a384671e690c5603980a30ba6410489381bc80e716cc051851700e6117c6488f490146105c28b837305323b7c7c58dd7062901ce2d68831075e06f40398d1519661764227871096d32da46c58147185132c62bd8ccc99331fc43b187ea99230a8465790488b6f326445243f791f2147c58f43af81460a74648813f028e367c1d78e7d19620fdc2db83db106235521d7c443075d32c614e83ac965f240c28f8b2e9063028c28b8f491962050c4184a1d91ca148c57a431b8892275a0dec0a31e920c6a0b9c51702e606f462a46e18dc2287218dc31b1a3a113c6afcad90a46237a64fc4170436032c10d805104ca07c218dcd59193e0c6c50e4d4b91fa37544bd4a1d8a2e028c15e84f903e10c6e05182bd0b9a105c28b831b017a3af47b581bd0a210c6e051851706351b8628b80a3057a13e420b8d4b00a202f450e86e09a97145c05182bd0635327e2d98d4b193e35526a5c0a31a960dcc6648d49147135764ac8ed9142d356e4168899102e214476c88409ab3028c7a4840484cb145c132440599a233ec2dc8d571aaa35442028f1c9aaf241433383eb0a462b62482c9051635354659485231205) (ReplayFast.packedGroup 6 0x248a22dc5b90bae1d1c453813503e6074c1cb845519ba256222ac92111e622da051c0a3201a111c57f445188aa33f2215c3790823382c2a190ec875f2d6c493431590ce2d6c43141238ec6048c3ac41cb9d0a345401140a5812202940e5912708b610341d882a3008216e413d8bed1f6a0a94551845113450a9622d8a751269072e22d840d07620a940d3caf10276328a052c3bf014903d608b8b04814b010404880f503960c5405285b90bae1d1c6da81a7074f159c4b08b5b12e1069e020809101ea072c18a80a5008216e42eb87530cc61b5468789711fa223d2052c46111c6029482283ab054a16a41c489f503e502960e58315014a3c7478d80c1822e3a32052c8e308c216e42eb8749147e1b74621826518f60a941d380c10822029401180cd1b72069c06d842b15fe112444243158b7215947cd88a70dba09ec09a844315d1072e12085b90bae1d1c6da860910ea2d6c18a40f58b72024402085d70e9228fc0e58bbf075e071464285b90082175c3a986630e8e36d465880f516b637544b8451196b628b21f3cac107ce2a5a18bc573082e3d2414c8f8b06e643548168ea7062d130e893817707ce21d42248ae288a339bc48f88928857343c44941f983f22bac1f78a9c83f30f9c5ad8aa881eb2d6c22840918b7210ac07a8091098601042eb874903f20fda27fc44710910fde27f885083f314442dc85d7028615d40fc83f7097a139c13d8a5b0a12299a1fbc3f714cd07e62ba81430b72175c3a386f50e9e18940fc84bd09ce39fc1498b0c8a2316e42eb874910a235cc27fcc9f14b61a2461d44c3881a116c5a743f782861d3c31287490dde16e41fb84ff08ab09ec60f4091950616e425c80410aca370c09a85d70e92115421585ad16c607cc0e98e6b0986216404844c386f2296a22ac0f50856103422d83ab076239bc2dc827b070e01045f684c3054a2db4208893d0cba268a208c13b161903d62088d91085616e402085ad0baa1d243a880f5077e41a422a8c79194a20c442583df1261115653380f5028610ac20883bf0ba6214452d850904f627e21fbca4314ae347446243bf85462d344718c211df903d602085b9082236441fb85d50e921c6c07a8a4514c63ddc52740f588560fdc83480410b7210446c885d50e8e1bd43a486ef01ea1d742b28a79149229546ff846f077e0b3470240f58b72364483485e50baa1d2437780f50baa1d1c6da87490b5a20f45ad8a5287ef16e4208842b01db3644020845501da24f44d186090cb903b602080ed1b2229845228a63108e15943048e5a81db010422a8d9101da0fda22acfa908aa09ec5f6851087ef01041fb875c81db17543a886510e921bfc3048a77109a06f40768e1716c64364536813b16e203040f588e3004518262fc84b917da19fc13d813508c22ba2208c6970856010420890690b7235cc6528d730d11104634b83ad88220a745ae83ad1d2a18242d283891b92139a34bca67008216e48938c8f0bad0fde2b289b314f103d653b83f701ea11bc3564621829e18822f2c5d70e8e1d242d68847109a20f442241f99086211c42281f9109d10ae34b845f0b7201042e9842b0bca1c8408280ff1786227400280c7177e407464f89a3088e29cc4f8c0d70c9627c42708a6493e315cc0f9851305262d92325cb2f1b92192a49cc5f108be15d40a18b670c1601945868b9f0a2616a4251826d1591227622f80ff1f160dcc85684b08bcb16e402085e5072a22744f885d50e921c6c0bb8f771505227634b842b0bca117c07f80cd0b72010420b85d70e921c6c1b98bbf096244b449e8467113a2a0c71d8ec3200209ec21a83468bcb10ac34b845f0b72010407f80cd178617945df893514aa27c430685d513ee325c3a481d5223124d62068b3f077517965df897d126510ae34b845f0b7201042fd85d70e921d1c3778db508560aa4390893513e2041407f8bc3000a031c49c8a6708be03fc2e987490dfe1bbc2fd8cfd04f615cc4fc8a0914ca35d423a85e494cb15cc2f880d7094e344c6e44a0988be03fc06685f31d46129c1a3831f0eaa29ca4fcc5730a26412249cc45f219e2d9c03290e30b52168c0ef827b141235e41d084a31592299249acf4919551c8652d82a988be10345ae80ff07762f0c1548e08885716e402085d70e921bfc38d86970bf610ac49c893513e2324c5df872114c6247475188fb14d924d634b845f127203fc1b98bbf096224d41f08a66926b119c2dc80410bae1d2437f8a3f0e361d1c2d685e515063b0c41e812f200224d44fc8433168524e602086970bf616e42eb87490e361bfc52d842b88be440c2068e6f06ee041407f83bb019a09ec71d8a6d0856119c19f84aa8d2f16e434b8c6d177e23da14fc29f127135d64fd823b126d35ce0a190cf16ce169c0ef8e7321991a5e34b90071b211a5e6b980410b7217543a4871b1aea29dc34b8e3a9aeb01044d985b90395324e02085d50e921ca42e980971492324c3064d7385462da20e5c8a703962fb2499c5b9126629543f388c49ae30a8c8224d6f847e20426b6c9031baa26026b0c5731ab30a4c6894d578ace37023fac8ad1a1e1fd26aac143169935463f287610efd322e46f88a519163b645ee88c3088e07747fe88f09a8f16e447bca5b080a23da69ec14f1ae934e62b389a89a6b37544084d1d8976053c15784f69a2b))))) (q (q (q (ReplayFast.packedGroup 6 0xc5c1f58a7a862f16b42ea83170e910d06106854104490c5e25c91070a0909be2eb87490e521c6c137429fa0ce2fb40bb827b07ad09be25c8bed19223b0a0fcc4010e6e11f421140fd87da3772052c1430aea10048678b9f16c607cc39f8d730a6e31fc2d485a300ca144c34a847d1ea902464a585368027261c1f5829f04722ee2001c5b90082174c04885d70e921d4c51f866300060f6c009845d014a35c407e819d062e0f9c1f083ed18e634e44a1419d8e7e03fc5e1889d20ad03f61ed8d710ae6050c3af83a7142e0f8450f40a58122000c00985b90082175c3a480a501fa09bc0ce81f907c20a5c43a8d3912c10a5e2b288fe83f3024400180a507ce01042dc80130bae1d1c6da81f884df01040488003002611741ed85b90bae1d1c6da873f01fe2f0c063800503f30dcc0d4cdd9096103f607e8565199103f65df85b90bae1d2407e89a303520f844d4839b17da21d20d4ccc90aee0f6c2dc85d70ea6198c3a4872909722fb46e1827b026a38e40b78759063e426c1b983e681fb090407e83e110ed029600983db0b72010414b904504f62fb405282a5154606a47da86dc83530f6c5b884c2814b0f6c76a83890b5216842cd904515e204ec137401387b616e402085d70ea6198c05280131ae20d046ea8368814b07e418e80a50b7207e418e84b90aca370c09a8bed04f6175c3a986630e921ca451f857703521d7c4db89a916c6283a0fcc3db0b72175c3a38db5052e41147ce81f8833b090411f8b5507c22032052c34111e60da2009cd551b55000e04880410006067400980a5089e16e42eb87530cc607ae40b8dd50ffd02960ce80a50b720244060c0410bae1d4c33189591baa237a009c013033a000c06080a50b72024402085d70e921bbc51f845d0ae60c5c1a885671fae23bc4b188171bfe421413d8c29125a17cc0ee8b630b96182c34d90b9019a2f0c18f845b03d60cac6e443518b72075e34489a28027067400180a50b72024402085d70e9228fc7da81d70026113c1d78d5b062b01041a84013808202440528003033a3ed40eb85fb018212242dc85d70ea6198c3a48a3f075e0c54228844900261152228c83519ba202a1d7c5b90bae1c043a443158b720d420ebc5b913461274551419d800602942dc80910082175c3a986630e9228fc0ce81430aea1d7c18a83a703ae113c42041d78b72175c3a48a3f0aea1d4c331814303ad0c562dc80410bae1d2451f85750ea6198c0a1875f0dde0c541d38a16862b050c2288b63143d067600180a50b72024402085d70e921ca40ce85fb0bee0c54380876306a2151218ac5770b72175c3a986630e9228fc38088a706a204d40ebc75f142d067600180c1014a16e404880410bae1d4c33187471b6a1d243948a3f0b5a11740ce83150bf2159478e8c9915ea1fa449d8ccd1c5615f4794824f08ea43dc3168379038e14f42338b0b185202a40538e6b146e075c86c8f6f16c6187409d826300450c562dc85d70e8e1d242d689a910ee20f4449419d8b723b9407e89a28007030405285b9012201042eb87490dde28fc2e9845f0e7e03fc0668bc31b722efc80e83150ae622742158005027e031c4f8819d075e116c18f85210492000c253909d04f62862290c5730be6072c25382932139067629084470bee17ec2e980c1062a117c07f8bc3113a407439f8005018e27c42158135177e017405285b9012201042eb8749147e19dc645819d12d914862fb85fb01820c542158135177e1cfc02e80a50b72024402085d70e9228fc33b8c8b033a256222dc5b90082175c3a486ff075e1d547e48bdd12d90ebe2dc80411fae36944d14315977e024402080a51f6a0c541d7845b0a410ebe2dc85d70e8e1d242d689231346261c41e891c862b16e402085d70ea6198c3068ea3062a0ebc22389671baa23aa1d7c9531baa237218acfb50b7201042eb89a31a0623ec801425382862d9c49c8b63179903060208091014a0ebc129854301820c54225844f0b72175c3a986631a6a1fe218ac2530082150c2dc85d70ea6198c3a38db50e9216b434b831518b2430a060c041012202941d782530a8616e430489a30ace205c0608fbe8d2f25445ad894c8c132a0404845438ae616e42eb87530cc61d243778a3f02861d7c1d3906d142e287c228c14308a10e9e0a18b6284a7094c02083a70bf617dc4d585430ff2113c22588f31021150e2a18d0f11b623cc4a845438fee23cc40543a78b7201042eb87471b6a127455183a7134512762dc85d70e8e1d242d6856521821b741208b55107a2032129c0410aee094c24e85b90bae1d4c3318749147e26ac83688a70a2304d43af449d8b7201042eb87471b6a1d2424e81bd1346150c2888a1b10ea03d4575451186f21444208c5b90b5a10422a1ca151e6203d4434449d8b72175c3a387490b5a159436e8bb5107a20da129c5b90082094c4d58351895a229a129c1dd0aee16e402085d70ea219443a486ef0ea62d8c09a88a70a8618244d18f1d1e362bd424e811704a633f41b38b73033e09ec1a88b0a8c1316e445385d70e9217962fc87008a873b9443482410db90ebe0528bbf0dc20eba215c57303e6169c0f081df09ce0a4c1538022875f010404880a5177e07142dc85d70e9228fc2d683af1346159c7eb892d085631521d7c1c50b7201042eb87471b6a17e411c823f075e) (q (ReplayFast.packedGroup 6 0x26407680fd024e065c22180ff020a2efc09781c8824f000c04c80ed01fa049c0cbc9c1089e20b2093c00313ce03b404c800301fa01045df84b90bee16b42d985d71b861d243a381351b6a07cc0e983971cd626d409383b51c7903f6221840d1cde2f941d8827b01fa13a4893881f0e762714224882281fb2f944be82a481db000c02080ed22263c92076c00301da267c120823f10522efc48a40ed8bf2000c02084b901da071c0ee85b31402370a076cbbf025e26e204cc0ed0132000c1df875a81df209c22489d081db02642fd8003008203b407e80ef0542260c04c800301de23040e282970082174c487898b116a04e40e1831081fb0104001809901da03f415081270896244c6ab88ac824f243c6ab88a881fb010400185db0e92026407685f70bf603f468c82771aae1fd207ec8e30cee1c6c0e2826503e604d4761899f115e24540cb898e81db03b407788c1054216cc09340ef9d76449c6c740ed8886176c0768749177e1c6c68c8e3b04f6310a076c5db0e921ca438d85f711820a8425c867f192238ea04cc0030082174c04c83bf050a03bc07689af1e9227742da89a30ace03f2076c0030082026414280ef1f86315a04cc0030082174c07681eb013227940d38c56813307ac0768003008209bc88e8098852f26741f5899684df03b400180410bb6315c3a985650cc6267c4ed8bbf1a9e20a20f5c0ed0006010475d91271b1e176c62b87510aca2794328899f13b627245df83fb105103b6001804101de03b40f5826f07d626741208bbf104d09be4cb8241177e20820f5c5db0e922efc0e381dd03d60904282882883d70774282899e81df03bc07a40ed9d7617e45df80ec838f206c48241a781323ffc45a813901fb30e448940f59006242a076c003008203b440d824116c6208c4138829026a1d32076c999224e03b2077c1c5137102667bf89ba80271aa4225844f1111000e04c80030b72010400985d70ea6198c6b64099850a000c5df801311322ca42dc80410bae1d4c33187470d4a36d43f889030fde3d5c7158ff906ca04540898098818310340d34099823e2dd46f7861f0b022aac310814f03b235940fd40139512000e001801301de03d41d4809901fa030424485b90082175c3a986630e8e36d43a486ff0dde0ecc34481eb089e26a42b387a30f42093c7758f571c56022c08990110afa14fc7a485ff12920dec3aa83ed01d20e8a060c5b9018103f604c800301ea03bc1d485b90082175c3a98663038e159c68b4099800603d41d485b9002601042eb87471b6a1d2437f8a3f0ba6119404c840101fe041421580cd03f204fc6dc80fd18fe285c1b989e9145103f6232901d01fe10042f981dd01aa3b5c32587cb0a6e0dcc6ec84aa8133000c07a83a901de004c1d98099038a16e402085d70e9228fc6ae4099838a039c2dc80410bae1d1c352874901fa159c7df892d07d6026207ac5b9002601042eb874901de3ed413789a9000603d475d8a3f0d121c046ad8297062909be00180ef01ea3aec7da80410b72175c3a4870112b223cc46f41c799a2075a07ac0ef0b72004c02085d70ea6198c001846501ea071c07f8105039307e41b441c78006004c2dc80410bae1d4c33180ef01ea387c7da80fd8b7201042eb8749147e10146ae8a1114623b644ba40f5825e352a077c285000616e400980410bae1d1c6da8749147e2efc07e80ef0aca072451b40ef8b72175c2bb8ebb01ea369c077824908021d244d183af17da0a5c1cf8c6281df16e42eb87530cc61d2451f80ef038d03d62dc85d70ea6198c3a48a3f0e3609bc0e38da70dba159478d8f1d146e0fac07a41c7976a3b9436e40ef942e21bc6dc80ef1ff103f65df80030b72004c02085d70ea6198c3a38db50e921ca437f86ef07660e6c1ca8389091210041a885e5075e3c7464c87e911fa093c7758f571c56071c089857d0a7e119c2ff84ab0eaa0dcc07480fd02ed0ebe1ca870086a301042eb87490e360d421c4c3950b72175c3a986630ba60e241d78cb713450ebe78d8d4f1e390e261ca85b90bae1d2438d85f907110e6e5df80030b7201042eb87490e363aec77283898e020d462568ec2813328fc6dc8b05020e28fc2dc81d51b7210440ff809906f61b3214fc005181907260e48d9884df26ac83685111d8507262a08f56824f159413740138026049c0018ebb008216e42eb83f70e91004e14f81270006119421583510026100439f80ff03f231fc0e48f8a8027049c64f80031d7616e40208a5b0026284453d401380063aec093829f08560d440098d4686a304fc0a38ebb0b7201042e985f3038a1f840ee869b1dae100406a8b2f0f96175c29b874914b60dcc37f89e914e50a7e2dc80030082175c3a4829f024e3aec1fb429f824e000c232829f0e7e03fc0fc835106d32f3407290dd03e50d460978a82853f0a7c09381c500063aec2dc804111ee40ac0098296853f049c0018ebb1265049e0938285828615dc0f982850b4e3a82142c14303e62c342d38e7e82d7113c27f412780060d440208a830b72175c3a7868f0e921ca438d8ebb0aee296c22e81890b5a12e414f906717da3b0c0bb827b050a09f409a8373068e0c7c3ac816f024e07041b48e6b21da07640b5812286d30dcc09a80690aee0dec539913116190d4602080031d76296c54185b90ba618648878a7306f6) (ReplayFast.packedGroup 6 0x31dc070446b847211aa2d0c2391b890c9613383248a9f119c35b40eb820e03aa283c7290a9d0f862d683e10a0d134e269897a87332454317892884ef09dc06189c2846715e47c140f18bde27ac22f80d907323f7c07882328afb387c54f455b8302437a2a6c5cd1425056666c8ce502b234422a2c2850a87421c5b185730a86006c14c821b171d150e0018021092e07ca29fc37716b114f64ba844b12b1144e289890685c70b8c48145219b9242ba28ac2411ee5144e15d8a8c8a2327646ea45059b5e1a6a281c1dd18ee08da211cc570846268a27fc5b903aa36ea27cca31047a222a103c139040d13c60ab8f13209513a657b8ada89c3448c85744c387ee3ea44d144ad853a40121b4d0dd06d1129e28b870d008105ee0bd8764893b2ccc2b28b2c892f15cc2d38b65054e139a238c6f11b310f9e1f383e107da2a7a22dc56912fd02de05b844f088e220222ac4291b260dec55e431b863620b2228c3b50ad20fac4ac443f946e15a4496442b9b7209b46cc44238b6a16e44ee441d9462112c50b441193fa112c4fb4405a01e2c0c2238ad287f70ec408b83b487ef24fc2b48a8287af125c2388b2284db05bc06690e684a709b44a0826d04a50f4e19790f2872f140c3a04097812e2612175c46104c10b4e1d4839685a30b4c1688c1b05be3512168c2eb05a230721dac56912e90ec62b48816875f11f45fa43ab851615bc196837321390ea611d823f14090e6606c845907220cc42134397925e08e44a0438d85da112c79f42ed9e7a2b7a16bc5f119a90afe2ad8b931712188c1cc4021899600840d042a98b7e183c70d876c852f12dc26b4253848220620b5c253159a112443840a582d60292137c4130756181c2f4426d848608fc42942618bde1ae212dc1dd16ca00840f542078b5e37aa0f5c5a716ca06861968714832f21ac1218954812f15a4596401b84360a4c10d910500362efc04b401b9fda065c7098097043606842a8801f003609841ba86050c0e03fc6ac80e48037086c0d08551003e192c10d81a10aa2006c0cb81f1035e14dc0d98514839f0a5c16b41a19c322d7c0ef8149007207840ee9133012f025c10d81970802032a04bc1971c263fc40e784b30436068404b8b9506ea07d470b81f1026a169c0b1834900722d9483585371e263b7c0ae81a30e6a081c7168577071a10f412d4097839e086c0cb82bf03ea385c0f881e102c6372429c809706ea09bc16b41a1839e086c1ba81f51c2e07c40d081e102c60d241398dc90a72025c17682d6839f07ac10d853716be073c01e81471c2e025c1ba8276839f0dd425981eb0a6e2d7c789821b1c2e07c40f0864b16ca077c0a48577039e057404b85a704ee1a3413683db034641ac09a90f304b5073e10d81f103be073c0a4425b90ca241c15485b305c6229c44a87fb047a22f20f5c21b03e2086c2598b5f032e169c0f081dd09f214e41428dc92126096c1ba81ea84b7065c2e68397209e096a1cbc1bf04b507ae83585a709f214e42708e43065a21940e981a103d630d4404883310ba37e443042ed8436065c137c3c90189058e1378162852f0a5c15542d7872e0b5c17982e705da308a16dc4bf0ada43ca132cc2b1ac60b6c132439f8bde13141cd4175824a05d21cdc69d0f96008a1cbc2d7071b0e3417482e118610e3661382ef1ad10c461a38b9504ed0b8e2b288fc840f05dc46a419784360a4c1888197083a185c10342d785ae0e3417182e518650e3661782eb1afd0d461a88c0c87130e2427784f11a750e2667484ed19e90da6785831486a333a416c8cec862b093421f43118c2a081a16bcd6b1ace0bc4612425d843a41c42f342078436081c12e419199a630fc0c88cda85531ff445842a191b20aaa14bc26b0d1909b67f1826d027e0aaa149c22303e9081e0f88207018909de44882d684df00f40fa42659ac63b3a0f5cc1503d634c460b41f9a02a07e2129c44f088e220a0fccaef08ea434a0f5cd2f059a304a093c21b024e38420e4c5c51ef5069e10d8615033b106c09385e8832f086c0654129850a3f1a093c59d03e103b67a58129152d02de565844910dd0296422844914a102465238ac7089221a2001c003012227ba04cc13509ad02460018041013203b40938197080202942fb8443033a02442db85f108fa1cdc1c5832b07a60c7c05b84bd0b9a402205bc5b31e861ca42a6882a8123067405284430132065c20080ed0ba6407477f80ff000a10ac06580c71a1207b405b8e59071a0244597419d81da02647a485b306e6000c02084b108ce175c3a38db51f0e27b2052c0ed04a602640cb840101da174c80e8eff085607e40528d0918fe007c1c68b2f0be6077404840a5832e02642e980ed014a3bfc0fc845f01fe000c7e18401024e01041b985b31346175c0d387490dfe27a40e489a4832f06740938003032e07aa0cec1eb088603b404c80030ba6067407f841704ca111c80e89f113ad09960938003138107ae0f580ed04a7000c020828501ea3f0c79241eb824e03b404c80030082174c22f819d01fe04141ed8417019a094c7e18c570bb626e43a485cb16c6036406a86ff027e37242b9852105260c7c0d38a090eaa072611f8910834f408c4cb4127877e03b207ece1f055103b604c800301da110c07e81270802069c4dd8a0d089e11f439b882909560cdc08241a78006))) (q (q (ReplayFast.packedGroup 6 0x18646ef81310ece06040df832703620cec0684131806a004c00185ef0ba603d430c8707221e16cc2eb87471b6a1d2437f86ef0d2a04c41f084cb0daa08ba098c0f5006a004c2e98619221e055c34a40f58026000c01a85d30b66175c3a38db50e921c6c26785330ade117407a876703020a6c31081bf064e04d426b8e1703623b4413d80d108ce0cdc25584b101860c440bb40f58026369c0988013006a174c1248489000616cc2eb87471b6a133c29981571c563d5c07a905882af004c5438a030c5e2332098c013006a174c12484890006133c29981c7134a08347688eeb01eb15e4233810b1e0631ac6328ecd189a01a465185610ba614cc0bb800505560b0c168403580261a2400980030ba600d430c8261088603bc1758bc10b66133c261842307f64162077c01301ea1a32052c0ef0d1900d62678259006a07742d1869a806b00d41b985b30bae1d1c6da81a903ad00d612c845d0ba6004c2d985d70e8e36d43a4871b099e14cc001856f02ee0294281826101ee3d5c2bc8f0316c63c2c716803d006a0b0c6f184a904c903de26785030026000c0c280f50d1a17dc20485b6814b133c05284890ba6004c2d985d70ea6198c3a38db50a66000c402824900420b0c0eb824f1c563d5c82c8d4d06c215e4085808b008a04c40ab845b0fda1b7436c80f718c9075e009880504b20c6c34640a584b2004c2d985d70e921c6c267800307ee0fac2818185081202940eb440988ba2d8c2068b6d09b50fae40289a310a2112453942598026000c2b7825907a50f860e382410472435c7d7883a82af35342798cf68263055c0da8131179d0f663a383d79b6a048a1d8cb9908120ec218bc42b0bfe3ada14dc1811d06436c0d0806903622aba13ec8491f5e207212cced10b4a417a0bdc0690555048e7ab89471c5500c60c28aae8027174c26780130a4601045a885b319f61ffc82088f9089a00c42ec874907b2134c00c845101331aa4478403191f20fac2da40198ade0cbc88d401389660a6c0098ba10e921c6c7618135031200643e4801b17421d2438d8ec30b662fb401887290ec615943a886510b5e2a44668855f1fd213e43dc88c3142e1b841f5813704fa107c1eb8099062d0066009801b17421d2438d8ec3026a1d3c25c86250ffe20b469e889700322d8c420401990de2e843a485b30b5e075487684ff07c20ddc058801910ed02661bf84410dbe048a009c29b0132174400984b302f62c8456f8abf162905ee887817b04b2385a26ac1dd048a4172009c099053618442e884d5031212cc5d087510ca2004c5908adf07d60f5c51e823d0d6e240a26ac4cf0ba2135411e8fed1321184604c889889ab277c889844d1e490a6e04c8ba10e921c6c2d784cf1f6a0a6c30884d51d8604d42e88ba10e921aac7f487c91259135614d86110132133c7da8ba10b5e1d243a38fed125620547f58c3b09a9184600d829b099e02647da8ba10e9216cc2d7824307b2418461d84490c221f9c46f88f1102623e2308cba10e92133c04c8fb50536090c61d85af20c20f6400d85d11602449456844d5925625ac48b810312ad0a6e40b8099113216cc3f387fe8133184404c84d5047a17e400d867f05361bc2308c09909aa08f433f8b5108a228c226ac4d5013217e400d867f05362e843a38db50b66184444044d596a2222a14dcba10e921c6c35c906b05362d9432584b514021352325d0bd0c9605fc040429b80d20a6c5ea467f96a202645d0874b0dea1c04121823d0e423e3c33f472196a23fb4493470197421d2c4458f8f11011bd604c85f917421d2438d8697096a169c87584d48d9b3ae41198e748d2f15bc1e9409996a2006c04c86cd0d5903be077844d0d2d1b3666883b1865e1c0c24288ec8133006c5a88ba10e922f8c79280990d2a1b341d886d50de31144370cba10e921bfc37784b3045d1b565d087470d4a36d42d981d507c63ebc0fe84c511e2053c588422f8b6628a44208a1708da08ba1d8c4cf076225b41138fed087d1b364ba84cb08a309143b3422f9eb63f64074911e813308bc22886b9099644945d0874917c614ec3668099041a1adc1b28ed081332e843a886510e921c6c50b83eb0132192c75b838b0af226b450f46cd97421d4432887490e36237c46183eb01320f8a265c8f9099628c235cc181180a1d9a265c3e30c5e131458f445197421d4432887490e362784228809907b62dc468f44518c963adc1c58579135a273204cc5a5096a169c6db81f304f60262117cf2517421d245f184cf0d1a0ed4452822f07b62e64228422f9e4a15bc29d8ba10ea219441eb86b7087e0f4c2d284cb099a36dc117829b1f611ade5d087470d4a1d2451f85b3041a08940ea862f02ea07f2356c6ad088a112444546ad9606113444046ab92ea113440b46a9844e230a34bc44510491a565d087471b6a16cc4eb861113c11a365d0874917c6246233fcfed1249192e75b8b3d0af22a121f1cba10e9228fc10683e304490e161c2905e8c5b160c7c2462390962f6c6b746218ae206042c4461d907e21b230bc31f1ce904ce0f481328c1b3bdc0ff46099b6a1a9456745ff8af219843b98f568bcf31bc4af45e5898a30622eac16f1b2d17162d68ccb022604546308eb106ca37f22dac4b311bd04ce2668132881f077484941a1899606821c3c3870d550d2e1a5840e8b47) (ReplayFast.packedGroup 6 0x183c3b58a3f044a09b45a444c39b920cac85c42a79ede227c25f90bd030a0a9c5fa445b8a5e006a119c46d1e7608cc5a5443f8ed20f9e0df898887af021436c434f83ba0d3a1e7c41f09010e7e1088e1684df02c40644159880e0f3a081c42b04dd03f63098db081db056455c843f1cfa05dc02080ed01fa0f9c28b8ad701e33994386803d027e32ec1cf40ed81fa2a5c0ac8ab9087e39f40bb80410ada0f5c42f85ef01da27ac52585170e1a09ec4d885b90bb21d243a986ef0cc63bec552844101e2234c4a48a95141503f60ac8ab91cfa05dc1eb885f01fa03b61eb885f02b22ae455680ed098610fc0768159157239f40bb80410ada0f5c42f810314161cac00d86188207056455c8a270e8e03b45568e7d1362116c3188103099503b6556843f0a2e056455c8e7d02ee0104386827b152e03b42258a270e921d1c3778db51df60e8429f8aa489870f942be443f887e056455c84c3047e252422084d28987056455c8ba109861d4c33188d302b22ae42208fd11291130e0ac84d315710f5e0ac8ab907ae130c269ce7d02ed130e0ac8ab911a6006c5258ba10ea6198c2208dd512910f5e0ac8ab90b66234c00d8a4b0482145c02081a315ae12fc220894903863aac5978579158606d47c64159887e056454f83d710be38842cc84d3152d05661eb885f09862ab40ac8ab10b5e387c7098a971496112c26d8949180608fc8058dca89b70f5c5df885e89a7130c5568b5b0ed60564558844b218224321ebc01b14960f5c73e89b087af130c5568117089a056455885af21f63fe4665846d0d76319c1eb8aa4899711b455244c38832184c0ac821f0bda17a4254c5c70a69116e11c843e88a3087c1ff443f8036292a0acce7d02b102e620380b882b3087c4d88e231416075400d8249087e2a7c0ac86bb1b6a18245ad8d2908322ab20acc8d30036292c71182491416087c5bb8a950382056221fc8d31c46006c12489b1043e17242038fc5087e2aca222c575097e156c85741599292050c2ba902f09e2056206ec5bf01ba07f2220c1430a8910fe0a784f119c910ae2d48e2088130b44541414592da070c478413d828a04f401143fb808a016c1ad8e9c87ef13bc0af890087d714a427243e3968a169c85f43e18b2217542c443d38e921d1c37f8db50d990f3e2e485ea876b13ec16343b1836a2b0a1d5c3530d450d86166864482c339e436783bd06c205846b2438d92b2070c52d434f836208c218dc0df0d350c462b98dbe85d733a41b08cf085a323f40e1897a857f3d241b98f8b0ae60a644de8de2855717bc2b689ea854b0cbc3a242a1897e0f4a14dc57905220e32141c32b05050a4625f8eb685170f7c3b842838722115c242842084fb2c942258ae084ef09dc46d844711d109de222858c842f085c20d801a84cb29ec2258a5a84c316bc15f42598ad22292117c57b1695081e12f8f05069d071e54d81c6839f17bc2f2417f82fe055a0d4c5ef10e5067e23081a105220cb40cf834e825b15bc196828b213903be23281a881af093407740bd80262efc05e40c79c3e0a9205ec0bd040e04b400940bd840e04c400180bd07b615bc009846501ae0dcc80e810501fe014c19b80c701360934879406788ca019c79540bd80262efc1038013017a04b670f9007054902f6098822f040e004c0e88489000611942f780e70ba6133c06b837302ee14e44e58d431a42333c045901d01fe2ad4029825b017a031c0f98bc3079e04b206bc22f040e004c09880030ade174c267901d01ae0cb41d58de902ee14e400281ce81af004c0988003203a035c2b78465099e096c07f81f321ba0da407281bf006108be10380130262000c2b785ef045e12a46e3422f840e105c4e584cf0ba614e40bb81310006103420080130ade08bc80e825b054207ca05ec2651ad602f4141827f192a3bdc634422fa13a097c13b40d78ade0cbc87985a5049a035c81442078262000c2b785ef0026174c42d41d7865a008a0e3ca51088a294a0d4d01d01aa03ba0abc45915162fd2098c013099e03de10d81f5203a2efc39a40d581aa03fa07ac531062103be7818bcf030a008a071c5ef08ca0cbc5c380d901c500c60188e8480f715a41034035819e3002009c5d3099e004c001853b006a146429189cb19f64104534878f0f221ffc120807b11e211242e2856909a603bc31684c881df3314403822707b6119c47c80a586e612aa03dc2410ba6133c82084c519f6272c1d88123062e357c3b584c9089e1ae45f184d2806b174c0098003014a00d431684c5099e2e843a487471b6a006428181b501ea1864130844301de03dc7ab8e2b218215e47b1807b0c460ed42f340f797421d2c2d984c30c463e3c64340f58ba6004c05284cf000600d431680190a0606d45d087471b6a1d2438d84c501ee3d5c715857908ce04c485a40a58026000c01a84c50ba615bc2f78ba10e921d1c37f8db504b203d430c80a50e0e1a540ab83e1176a22fc13e823d13f60dec366415797421d2437f86ef07c608bc26540a581ea09640098003006a13142678805014a0f8c831843f1e4903d607a80130ba6000c01a84c5099e0834768857908ce42d482a81b50263158486440f584b2004c0018035098a133c40280f507c610fc79280b71da22f945538449145103d612c831b01dd00d62e98013000615bc2f7803501ea)) (q (ReplayFast.packedGroup 6 0x97c6744049876600ac673800f0d9e39e437d8ce9078a02d467840379cda01f2019c049001d00ae62d8339187e0cd401b8010801f316c0078c9b005603a4653402b805630fc019806b00b900ce62d8cef005630fc19c8ce7073a00bc19b8ced05c2003c64d8095006601b407386d30cb6180c14484cf0e6a07d2019cc5b19de00cc057400f801e33c421a805301ce385c070405380a633b4677802b187e0ce46738c5b073a00bc0308c71194e12541e14061819600ac61f800f19e23e9465384351ca6026c19c8ce700a633b46778033067a01841998183006206fc18a406185c2316c1ce802f04c609cc1438ce900bf1b2c01ec6e70241003e0298ced005630fc677803d194e003c19c8ce6801f0234247810b02361a0430d82e1001d01766778c5b0672339c822839d10dd00f60158c3f063e014c676803d006633bc247835718b6039c19c8ce7005e0e74170805d06d61b9c74c8e890d9619d47e98df3050e0a241f98ce918e2098c009873d0b9e0794104405d80a633b40158c3f01ce023c89a8cde807b3034044803c80a700ac19b8c3e805733bc62d805d0056329c03f80f300a60044678805f19360cd4673839d213e31c477b84891d69017e6538c5b01e6004402f865705ed017e33e80d280a7316c0158cef00fe042c07984910cf5012617e825f016a197c31f82c3194d00f66778ceb18b63034013803d19da0bbc2478357212d00f66778c0d18b6009c19b8335187e339c174807d006f03cc653402d802204e41a440118022316c055809318e200b40ad801102723032008cced005a004401e805305f633a4185806119dd004602e8cd3002206440c981ad19bd0046676808318b600ac02f86411d3205cc679802d009200dc055801100a60b2c17d8ce906aa013e159804f071105ce0248739005901260248c0d18b602ac0498c71005a1a840adc2cb06a20ad4782404980ba01240d68190815733b462d808300561bca016cced18b600ac673870b171a30343208657005a0b84055402d99da339c5c686410cae1c2c6068c5b005600b4055ccef0156316c0498172805b2e34320865701060e743698011005904e662d802b00f901861aa8c5b00560b5403040b598b60ecc1e480b518e101266068cd319be056c02440ad98b603cc015836718e2024c08482eb0272195c0568b7b1d9a18f424483dd0cca1c3c6bd8dcf19d10bae62d809301e600ac36d8f0681d7316c18f8335066e0b0c6738c3f0c82190c31f805500fe3a242fe80eb19360bac05f8bcb18e20ecc78340eb98b60f6c1b380951cce03ac6ca903d02e50bae62d82eb086a42ac1d983c71e0e31c2175cce9008a33c4175810b1ca90bde62d80e9012a33bc36982f68587316c19b81b396f630fa069c0d319be06c467240d398b60254083866b01a6107c0278cf50116046c67281b7036633bc17c8ce904e60bf46fd8bd1098a0b0a17cc10700ae01141b190b68367122419a8ce718b602540d986d30922194c67886cf08fe37d41d98ce906c63a5a17bc33519cd06ce1ed80c882bb0edc1de817319dd040608090a1020209ac1608ced181a022462d802709120b2c17c82f7009633cc2f6863b0c360dc41ac86c919ea160c02081b302ba241a080c10119ce12246768ca706de0eac606436f8602097c0b98ced19d60d4c046848918b604247668c3f0652039c2e0836f0d010eae1818ceb082e097a181cf011d8e0eaa080cc5b19ce00bc6768cef073a0b840808c710126329c25581091cbe03a41818c9a815f303478086350caa02ba080cce719da33bc1708c5b073a00bc255810108be03fc181c487083e10d47498cea820312ac6538ce719da33bc1708c5b073a032c0808855060633cc2f687f710e2148c020870d10d1040662d80e9193611747d28100805300a48534405867233ac1a982cb05f63034044862904f90d267238c0c84fb0ce413e42b599da30341778351079233ba03ed03500fa1bb213ed0a919d506ae04681aa809f06fc672400799e60ab46068e990c6e012c027800702ba1a440d9838884ef0ba4076426d8cca0c8a132c33f187d071e1d982c082030d240808ea680c3020c51780608273190409c41ab807e1b9c37186370e3a00040254173817e31c209ccb7b18b5028e051827d04c9028e09c81ab014605c415a8b6103863232051c0a3099504e666881ab0312028c0e2841c81c7074410f8d10814733440d581890146038c20240a3856a09b409c82b504fa06ac2fd81c702e6028c2df827703862d845ec8eaa827309f415a81f7049210440e38173097636e406682b504fa071c2df84cf0ade06ac0c48cd1088617ec13b81c3027207447558cd70af243941b444bb84fa071c0d58a3f0d7a375413b4411856a09b6208832f0ade17ec13685790a020c9c233816f1c562bec1124411856a09f40d5841109a637547528122856b39f43ad429b952a3e2415a427d84fa0a6a150c32f05b509f613e8f49003509f6646827d053703dc668427d99a210140d5818901c6107413e829b163e18bc7f8875a8537101414d8573035609f42fb844b19662b741508ba109961d240b884bb0a0d09f613e8cd1088610142f88ba90ae603da269c8bb089622da265cadf08962c820d5ccd1177e14f20bfc21d1cc2006a071c0e3038901962b881ab0d8e01940bf4173944605ca136c5bf0bf6) (ReplayFast.packedGroup 6 0x33ac62d802719ce00bc014802b05960c3c17e8c0d19d20214025863707f500ae014800f021600346758c5b005600cc61f807f16f63b34320863d08d23a245f98f0700b900ce0198028805700a40068ceb004e339c62d800f06ba00ac61f803397463b72015c26716f640c41914029801a33ac0138ce7001e0d74085805b18b633bc1ce8029181a00cc64d802b083e00dc064803d1e8a394c1dd8045059e33a46e78cef004e339c0068ceb18b60e740078033193600dc02d835d021600a460680c9007a00ac20f8f451ca60eec02282e719e63c3439f4045801e33bc248800d153e2a4c57983ff220a2a6400182db02ed00de0068ceb00b6009c673800f06ba042c0148c0d18b60e7413382cb05fe416c674402b801a33ac02d802719ce003c1ae810b19de00a46068c5b073a124401b86f9008a0b2c01583f0808b33bc62d800d19d6003c0138ce70066326c1ae8267019200f423d870902320c8a01ec467001a2e8c1d983b7178633a416082c704ea2f247b4831903cd00de0068ceb004e339c007835d04ce09b2019c09501d210943698ee31f5500b60ae800e80570bfc1878ce9076e33ba013c0271c8e0312013c027059600ac0068ceb001e0d74085805b1c8e303401f8085005a326c01b8cf3008a33bc019803d19d2107c1348f451ca60f5c1fd848908d23a6415b84eb0a6e177c3244045807e0034675800f06ba042c02d849107ad00f60198ce9001a33ac7238c0d010a00fc007835d021602ca01bc2f305be33bc6748033879240da016cc0d010a316c01f800d19d6003c1ae810b00b610947d5866d023d009e0168cef006601140068ceb001e316c01f8027010a012c5f986328067003c62d8c71006e30340138085009618cc73c8161006500de01b800d19d602b41324037805a33bc007800d19d6316c04a84250cd23eac606866b1d1202fc6388d6500673c1c67483b3206d00b6015800f0216316c2488349004e429c59c8ec48057316c0798264801f00346758c5b19e2003c016835b06a60d7c6748ced19ea00ac0198c0d004e429c3198e79006e339c17a873104d631c40e38f06806f33c4007800d19d600b41ad8ce906be33d40158cef18b600cc6068027214e18d42ca839d04ce0a1a019ccf1001e0034675802d06b633a41a98ced05fe03241e682c1003e39f405d402b99de0b2c0158ce705ce33cc1da83cd019100b60168ce4805300fc17480851c9e00a2016c00f019600b40df8cf4805b00b401981b7001e06c40068ceb19b615246738cdf006e3a2c669818b0d3201c403c403799b60034675854919de339c67982e7006e33a417f80ec806f34dc27686d6805b00cc1a48cf10066003c677800d19d6016c62d8085005a0b7467490371f5a0ecc6058c70805b316c019833f187e03cc0164033801e33bc0068ceb18b633b4008808d092a30fc0198c0d004e0c0c17790a719ce18ec30d827c8067003c6778ced092a02346788c5b00660124674803719ce017c7d14037801e33bc6768cf1037e33d4019808d092a0124674800d19d609a401e8cf3061a00da01ec03d178900de0088036807b3a6401e4049837e33d40068ceb009e06dc0d88cdb19be2ebc37583250c02339c2c0826b05f61bda019ccef05960b8416a8ce719d200ae39880c8801f33c4007802b00660124008803706a1013e00681bf036e398a024ccf100563b2a01bc005187d00ce6788c5b006600dc6068027010a012c31a863f00920cfc0d9404999e233b40078ce918b600dc6068027010a012c31d861b001a33ac1ad836c806f00cc015908a8023316c0798010806700cc015804906e900ce0068ceb001e33a41ad82690066012401b86e519da023480b404999ce0034675800f19d20d6c62d8489094233b4046830306d6303437286e90c7e17f45bd8c3f0652039c05f85c118e100de08c800d19d60f3c1914033801e33a40068ceb006e316a015c00f19d200346758c5b059600cc20b802b006f0ecc1e38fb300c231c2019c2cb001a33ac0078ce904d20d6c62d830506160c246768c0d19e60234013804b0c661b3c027402b9dea003c673800d19d633b40468ce906c21b9408c83cf1709003e0068ceb1e2e339c0078ced011a00ac1658301181a3c0431d861b202d00ae00783c51e2e0b0413a802b214a0402015c3c50909003e25082fd06e9003662d800f194e003461f80f3002200ac17e803320a233c2015c00d187e329c62d80f3002200ac673802f001e03ac01b8c0c8067329c0068c3f18b603cc0198010801b329c0368cf102160cdc6768ca700da33c42498049011a0cf419d800f17460474125800d0802101c107400d866e33b4653806d19e2124c1ab800d19d20234007805304be0dac18081ab181901b60068ce9194e003c62d9051078a01b4165830119363034334841f090d01b61e290ac80bb00fc6388045817e3032006cca7066e33b462d802b19ce003464d8057012a041c0748355008a0234017810e801b017419b8ced0056339c1668355194e023419e833b001e2e8c30584a322120ecc1e38c710212003202ec33719da00ac67382cd06aa329c0468cf109260dac37381ab1d32017460640619be23c1a024c02b19ce003c33e86790c6e01247808c0d00c233a4180825e80c300ac673867d0c6e3c046068e9919e201760ae86fa80a700ac67382cb059a)))) (q (q (q (ReplayFast.packedGroup 6 0x3f3c83e805b00aa17c42cb806b021e2d4a08fc05b00b2047c2cb8b5717fe2eea08fcae508321cfc19e8343068a426a08ec12b030e077c0f9411b8f2616fc58e41198f661e944638784821f054472241099cd2165a081c06d0fe504062b985ef10b5019622c8065195e055a079c1dd087d00ce1f2803281e33fc409840eb9cfa004a06bc5ef072e0b22069c4b70a3601ea063c129093903160da81af034902fe1ee8d40816b03b41f780b4817739f400140b9812a05948818bbf067e03fc0978433095502d67d080ec8133050c0f7408f847209c203ecb7f1b19018e5db84a901f900be2cd8b80800b006448380051c46230a002c2210032241c10f800511f201f446680370ffe0904226806301da00bc45981f51c4204d42d4859d03c2040c46f85b107d2023c47e827f04c209641718141054a07ac478816f08e23bea047c02f1166075400288f9006e1ffc2268143028e229412d8bf7120500de00c8907006e087c0f885a910f100de03e802f0032241c10f8e1700c603b400288f911be0fa412480371a52101c472406380fa233401788b30032241c00288f90836087c03188e5011e237c1468e17224a02643ff408f84de0f0203ec019120e01b630a821d033a006a017c0191fca241a00cc01911ca001426c88f88033001447c8019119a006c10d84b31fe2237c09888fd0a8a37340a38cc309820ae41478279094e0c7c706832b11e1006600c8e7d1165006600288f903ee00641ed866707de38a41c180ed002612b447e40198ba60014125861911f2289c51c875308ce11b433188f1222e1ffc16b859f0ac6168446140058ba2001473e88cd0ffe22cc120807d120e16e4009802f11fa23c42a28441027e051c4528ca311be00641278ead0d7e11d43a588e50bae100428b8ca100d901f600287ff005e023c47888c3089211444729021019a3fea00fc5bf003d0096012807c8167086405c40b18aee067a057ce7d018d02b62238724815712f41f5409588c63f2a049c5a90a09023e01788f1000a1ffc0678449043e0ffc81088e4805f023c4618093005e241a049c5d1119a39f445980050026000c47e84bf062d023e00287ff1cde237c2e888cd08a639f44598241005e241c009800311fa15140a188a500323ab423382a6805f00143ff8e6f11be113c2d885d1119a114c2f882410c26106410f8b8321e217a45db856309be04d42e385170a9623f45d98900800b39f4002841708be00bc04789070ba2000c0fa8e1703e203fc65780c910ae07840ef83af1785001622f802f011e0014483408f87fe023a002c0ed000a237c01785d1119a0fb473e88b300063de43a48a390dde024c4788ddd08ea11ac5504093800a237c1ec8f78800b00bc0498c09000a0592049c28d005f39f4459845f0ba2024c10f873f01fe241c066802f037638f42bc80950d4e1d245d08a270156074c0ea81f3118632bc06a80d681570f6c28b84670af216fc70081ff029602c41dc84ef11ca2adc480409581fe033445988cd147e36e446180d5185a035a017c907119a22cc3b5876d0ee628fc3a586631b722e8446181dd087e2294017904c8127174473e8003043e241a047cbb7083236cc77780cb1bc2032400b80ba80c7087c8098e4b0c0e0ffc47c805311fa17240fb82cb04960174051808f1c5643ec3b587ff2182388c452824916f201ac031408f8a5a2404029846708da23c41c58421063e2cf41718e5d12050236343876b09a23c7a044c21f21e1021673e80bc8107090445c407f819e28c203cc0cf20f62e5a038c1d11a3501b628b80410a3a03c40d1402f8032237c0c48513017a102415184a6803322cc0c48513000601c42b48409097e00bc28b84a7091609ec076851d1ef20fb400c87491de20512017c1890a26000c0388569081212fc0c78563116616e42eb87490e8e28fc3778db50a8604fc6cc814711863d5c0918579028a23ec78188e50a9a00bc03680ec80e322cc0c48513047e000c03881890a2608fc28b8003017a102425f84a7091609ec076851d07da0064754814480e316e42eb87471b6a3c940918447028900be0c48513116616e42eb87471b6a000c03884bf0ada38ac017870311bd00be23385d70d2e051401788f907fa0292038c513017a1022036c2cb07da14dc7a38efa800f086c003402b89e200aa030c529208d017e10f81f480bb087c081404f853a013a029c52f2101013e295870c809715ec69e876f1ead012659888e7055e2352022c245046100fe0f08dc9092d00f62de846f0b623aca01bc28b16b500ce5cd85da805f0dec1e9402d86ce3582015c14f000d00a62788006804f116c12e401f847e070c75540119f7e2c82007c54f031a2aea006c21b003e330a003cca7004e004461f8007001a00fc14f400d801e009c6768493011a0034675835d0216016c76d4007801e009c6768493011a0034675835d18b60b2c0038ce90052339c017826706060dac60686e706021b2c7ca8cee8053001c6748027002230fc0078ced0926042c0068ceb00b60bec606803f0809001e1658027002230fc0078ced092602340068ceb04d200ac673800719de0edc1588e99005100ae0068ceb04d2003c0138ced092602341ae830306d63034373802d1d320ac2003c2cb004e004461f800f19da124c046830b0612001c014c6e704f9009e007810b001a) (ReplayFast.packedGroup 6 0x28fc02d406b805a000405e877d19461d843f1405b80d600b2007c7cf001e1bfc02b805b0eaa022405080810fb60214000408180de15c4016824b0002174c35c813b0282443c0409029167a02ac835873d081e18640378b3d065e016c02c8b6f0946129406b8de91c5a343463a8d071a16423465640ab80de0cbc2b885ef005a092c00085d314ba127c42d40a180b6015c37f8755147e00b402c80a1172e2d8c3da40a180de1ae45df8313065e40a43a280a103e5022600784410001003e37f806f00ae016c04484bf001e04d4055875501921e7414881b92179032609a8677005a015402c80b3847e04a40ca40ab8cee00b402a80590f3208fc0ca81c30f1102263f58677005a01543d18e71000901e65cb87b680df0004016824b017500b6016806f0f8900b6000802d00e700142d985d70a4e129c14c80ec805b1f14016806f800203c43f5402d8e8e36d43a486ff0e960004016801b0882151409f814700de1f7c870807316b21f943d180010b5a1fc40e28c590efd01ce2f9815480df000402b805b0eaa3e3c3e780730fc900b63dd80010e9200b437f8a3f0cee015c02d805500b211047f381350f4608ec115819b0b2617dc2b3842f0fe20a843ef402d8002110451f87bb00de00b43c9406f80ae016411d822b03aa1ec2016c05700b208b2007c5450003000408187c48003003c3d180050192090402b805500b2070c000806f033217dc07c86470d860952000c02d026a070c00080c90fe6016408b808900f2087c6f68b61146101e63f9802d026a01e2044c7ad00f3184c20c808880df07343608254805b03240e1824100aa016428881948003000409a871f0fe5000606482410fe6000402a8059000a070c0ca869f0c8e36cc6a8400f801e01bc01680c901562b4c3ec844902061f0c3f9805700b6016420980b314622e5c03c90210d620ddc2c585930fa61a1458e85c91cfa119c1ea8ddb0f5902ce71187f28157040c3f983951c46047a037c0ab0ae21fcc000806e81571fcc30980c9005a015c02d805901661cbc39686610c9a03ec055810f08921d5408482411e461faa084c7f30c26000408481030e0e1ef2087c02d0206015c02d80590f821f6c1208b971e461ed42218e8681f7015c02d87dd08921d54218842d0f9a0fd43ea40b3993202ae3f9861300020424188406f82124222007c02d0002015c02d806f0ef62c3c00787050eea198405987f3042a385a037c02d0fe6040c03782410f823f9400787a680df00b43f9810301561f047f28e230f4e089c3d9402d82061f1402b805900de03243b0866f1d7e2e5c01686b90f750326000877e80df00b42b887f300020424037907f0fc900b63f8802d0206032402b80590f762e5c3e240c980b6016435986270ec6154c3f687f300c21faa059c0010206015c02c8777172e1de2037c6130fc900b608187c50fe6115c00081090aee2e0c0168393072201ba016c50b0166119c3f98457000204242bb8b83005a028c037838707f20a0a016c00100b601643bf87e50fe235440378241022e196479187170fd600b424d40b38fe6115c00081090aee2e0c7b78421065601ba055c1171c621d82037c7f30002016c02c877f0fca1fc46a88241089a19cc79186270fd6154c09e80aa800300043f9406b80ae01645cb4001820601ac000400f80ae016c5878b911f5d00067118fe50f762efc00780b30492015c02d8059172e19845f0877318be32f40008e2b0f61000602b8059172e19843b986b50c9a016c23380010f5a2c3c5ad87ab15da1ea2000c46700ae01645cb86610ee61ad432686b10d0a039c02d85bf00021e7c5878b5b0f3a2bb43cd400183aa08e403780010192028c24683950c1903262b58bf70ad21fc416d87ea8167015c02d87970f661f0c3d3823b16921ad4330864d0ee62c3c7158b5b0f82119c57687be801f2efc02b800f08ce3f9405987970f661e9c11d8b4915f638aa059cfe5001e119c5df805700b202cc08c8b1d0b7e1ec2059c05700b2046c3ca400f801e3f9410f824900b23402007c00f177e0472007c10f036e2efc0dc81b50ab2003c09087e50166032407d812b0fda33e48168403197d03ee28787ed172a33e2064cb570aaa03ec30581b90ab2177c2f080c88167003c0594121801e0cdc059c055036e312a007cbbf021e003c09080b28257171c79641218ab206e40da81210b8e14342968374824310dc2ac81b703722d5c75b8e53179a16ac2e4902d024102ce00787e5036e02cc09587e481670154059848f189102ce02a8c46801f04e42ac8555177e06e40da810f16ae03ec19b860b0fca37dc059812b02a2123c6548cb5019217742f0800f0aae0fda064c0c91d6e394a095c407025505460db8cc0816704ac2488493080e02cc1248d52827315545df81b9021e2d5c3f2813901f60cdc3058151092612446c085e31a7d05460db8cc6827304e43f281b900aa0544627848f080e31420a8c13900aa1f940dc8c3d037201542488c5108060dd209cc7e5025711bc3eb410f80ae016409587e5021e1f143dd8459174a2c742de87d682630f2c277815f0d1504ae3f2810f08de11645d287d68253070c002412180aa312c6228c37077a1f4c23687d0823f015c02d80590f861f645188ad31ea22e5a055c0ab0fd9043e02b805b00b21f143dd87df1c1e2e5a035c11f0c26)) (q (ReplayFast.packedGroup 6 0x24a030cfed1451014e2208b18809f03dc006402f83c6091c0c18230804f091452c401384fe03b2006c02f043e00bc0068de5005e087c0098005162200ac4eb40139fca00ba006c00d163203b40098027009e0fa410f80631605013e02e8aca804f01745658005110203b4029801b004e01840278a730b7e113c292827f1f263fe435e86bf0e361bbc3428f2f074a0e8405380a90b1e164c1be84d703fe080409b80d680c3014c00d8a73022e03b413f821f00c2106458140619a66422c0654053843e017400d8013004e21ec536809100a6045c57f841900de032a029c01b14da39f44e988eb0b62332c7fc86bd0d7e1aec51f86851b6a3d5c7118a25044a2b1404c8b068027003458c8e7d002601840028b1100ae275a017c00d1631004e0068b190026009c297834b00a644847a482bf1f92028c5658ae7162a2c440fc85b10b7a08ba009c00d000a004c01783bf02d500be00280130d5a00bc05b4013803629cc0068013014a0efc56640a59cfa25b44eb8acb118e36f46b8840b03f1004e4b6800d1cfa16c458c8573004e25cc6ea8fc90d7a275c2f784bf147e007c46385791e063e340b782251452007484481f90b92172c509400d814a00140068a291cfa004c4eb8b0b0c5e024a052c0a5004e03b400d802c814b39f42208013161502660b785630af215042e18b08801b03ac585800d021201045d087471b6a2c545f880939e922c42006c00d1cfa006c049804313a5024e00d80ed004e1104016407d96d613da016c00514e605142938ee9049d0036016807d0a8a04fc0a382db001a075a03ec545026a12fc220896d000a29cc7a480f9162201f4027ce7d13ad00b670b8fed0086084c4e94027805a009c585402d805a03ac58c402d910201b41208a72804f00b486b804f0882050c049823d1092009c441409393f6009c515404f809e203c11e8924809f08ec1218838805b220404c8093048609044b58937073e15b400d8911005a25bc2c38007014a013c7268b8b129e09ec284895c800f22840a78006805b090c12089370ba605fc01680a48133024c0ee844102860264222887f162e090410e8a70812702ac049888104822c640ee8099043a29ca055c09301560294440802d848609044b788a1126e085c016814f122102ae0558243048225bc0bf89368157203c441823f02fe2122049c53b03ba17cc2d98545088201040a3831b0126175c3a38db517e202945e3800d000502964b4824310f90076266801d030a040c85e80de808707dc0098a8303ee000c00985d3008602cc08d80ab1c5643ec51c876b0eda28fc342904108122c6c2b880c50b8602940df8235000a16e40af8f4f099103160b781811b3228da055c11d03ee000c00980c90086046c05980c51ff2022c120853b0b72174c82084091f0a00143f484c902be0754055411d83ee004c02180b3018a445c233857916562c6c052c5d303460f6c05240c58b721aec7f980c4823707dc05982410b72093c7568eab0af2031635f874b1b5207dc009846707b6145c2e99041034638bc50e8fdb199211d47378b0a8167004c4494043819207dc00980030b72175c1068ed10e8e1d4c2bc86a50cc6010c1278aa3037a09047c2888e8087224c1b2853b1ff2042c04585810c3e180405980c5008607ea064c11d03ee004c27580030b72174c820800508121fa444985d7041a3b44317814f0ae209043a787470afe28dc45c86251b6a1a940c0810b01922aac0fd85891d12046a08ec1f7002613ac2dc85d32082224c31585d6823707646b284f681570aa471280dd06ca16040858601015501560a780548233131478183b1179d044618e84e8821f06040ee8237019a2b52084c01b0175040e0f484c681f702b46c98ac081f3145c245851c80fb070c03e8dd481e33ba46ea40d78222000200ac14f01b90006000801481a7000436c40c9800242da062c0011d2102ce0008b748163000472a40ab8002193a050c5ef03b6051c09f84dd021902361cd84bd0291022678980c481030a140e8402f854600ba03cc661044901de0ea85af0b7e0de42378b5b07ba02340e44075865a0b6a017c613081600bc5d3406f8832184c11190f080bb2e7402e406b88da11d44e34017802e003202dc14514e5016685d8d9e80af053c10f802880ab086c014402d843a05fc014400f8b7e3c62005c23f01a500262b3895a800339f402b878300ae0154007876b0e921af40378001005a16e46d485d707b63d5c715857908ce002402c84a7168244ac3c08be9092213f402b878a8013003c3a480011b521a9c037853b0016002403b80750b021ccc744820502a61c9c0fd40598002003c3a48f6d0f19015e000802d001e1d243d8806f1de61fb426280550ed61af47ab8dd50af2228c3d140558f761ec402b8059005a00042d98a4d001e1d24353806f0a76002c03b8f4f16c204c45d0400f80b60774007867703e604d4016805500b202cc3d1400f80b62d8c037805b0ece0f9c02d800f0276077485d8001088219c473e806a80b7003c51f80010102110403c805b0f0a148c044813b0282367c09a8a3f00f21c6c0378001016202f477e81cf04f60a5c3f64089800207cc0ed80bc8103020451f80790cee00b402a805b0f2a39c43c24079805a015c02c8078810319dc016800100aa01642a2813500b61e54607878480b7) (ReplayFast.packedGroup 6 0x9e00185d3002e43bc0138618804b005c01d802501ee0742012c02501ee005a012c085001a174c8208ba10e9e1a3c299803b00a60b2c00b822101ce000c29d8019081207742c38ce303e604d486e816d004a1d9467f81bf024a05e45e78693049a18dc6169035188100967168025188100ee00180f3002d00c61c28006802f39f40298003006200ec14c8075002e148201dc0310882003401d897f0062003401d8a870032375435f874b00e500ee0188545026a000c25f85b300a60b2c00c851f1de61d3c3a3868f0c4a1a9401d8041029e05a40438697000e23ec51a847700fa11e402340418076006401884411232070c4d2403b803200c42a2813508822fbc48c80310a8a04d400c8bef1de61d4c3318dd5134900c60068085164e02144f3800d00320154021400d8106021473e800d0006174c89380310076044451387490dfe010450390b48083028c18f832f000e2f9c22a403b810639f40208085007501060018041225200c424340418b06000a01dc561001900c604180851cfa0034001856f0b9a0af42c18722802315bc033812d0061000e05d84b30022020c0014011812202340518041002200ec04588d7084628ec4bf403b802202440468003003211040208ba10e9e1d1c31286a5007626040258ac5123100ee020803b147a18bc4f7403b97421d3c31280a30ace00ec211404b9a7a242201dcd3d132500460018441007602440468003008200640e28ba10e92004438881c5008234140258093163d00460e280a30b5a157c00880938be6014c2a28065157e0a6400382570a16130a01dc091011a028c02080190b5a2b4c5d087490e9e189404581c500760bb47eb855f032e13d430e40919fe202ea045c441000500ce89380328007014c89380850116000c04a80910126014c548865c812b024402080951e4a022c042844f112502560428ad88127021444980a3010a0104792824312f502467da800380060214594400380060236029804117420dcc6a48a34800702340458e7d000602140208ba10e9228fc2d6889313ce113426a8a37047a0d047f4408d810a2c6a045ce7d01ee000a041cf4900a50206874800680df32040194065828e1512031c577069a05ec1a340618842001a016c463081a00b405c405f930e0e341278a5a805707dc0158b3080b70914788405987023ce4101876b019a1bfc30b83e280af15e408c40539cfa00ca022c1830089013e22b8006807726fc4108c59121d00ce019804f077e00ea027c0ed0a4e001201dc0330882042401d8545028e096c0f8403b97421d1c6da87490dde00cc2a2810903da006c076804f000e00ec52d83ed1df609ec01981090ada12fc2718545027e051c2f784410036174c29b808d134a299c23a8630807700ec002404f8a8a43845ac403b8066151408481ed17421d1c6da87490dfe151409f8147088203c448c89591c563d5c0918579000e2d0423a831f03ae258c3aa838f134100ce05e800c805b117c206910302ca025459a85a5067200ec19f80ff087a328c255818508650036016801b0ba6068c019804f177e000c0218829001a045c10689db0af23be463585a900b1013e019801b0ba6068c5d087530cc6013c48e805a809f00cc00d80030ba6068c016804f008620a4006811713b6103400e8bb0809f00b47518e1f015e02d45f38a388067006c2e981a3005a267c02180af1c3e29dc0198a62805b006c00185d301da068c016804f14b6267c46583ed0b722e843a386a500a615c40798b2b13fe15e40ea8ac503fa29fc0a584c521921d02029c7470d4a1d2451f83ed1196267c0018b2b0af2014c4ff891d044a2b140b78e5114fd014e0018ea316c6001c55f8a7708be15bc6578368809f006c07685d30346013c02b80530b72175c3a9866300b70b44127405780a6006c2e980ed0006068c016804f0b72175c3a38db5123a2d8c7ab90dd0af2407412680ee80a7006c2e980ed03462efc016404f805a000c4dd88af17420fb43a98663165637540278579122a08e44c4898e809f1ebc0738a39165609441278dd508ce042c2bc83650382022c48a80d318d611b40328006805b000c29d804310521ebc4cf89bb115e113c1208ba107da2d1c3a98663001a04540898a39165637541b284af0161003602185b31052020c4cf400996ca16aa003c007001229ca003c01b000e00340048403024e29ca006c007001a11cc0048415024e29bc3098e351192015c4cd400d8012001c240800d14be29ac237805d043e106c05f8a5a801b069c003400980122c2c003821f049639f4711824900be02040a1805b1a21002673e8009000e0034711898c801b39f4004802d001a16bc45589110ad22a544b986bd088619dc31c8e708013092c0fb800700120924016805b01c500b65df800c8013388c003cb190012001c05d4009801212fc0038b1914e60014029896d047e375435f874b005a2e8407685170915002673e853b000e2c640068a73000a2c2c4eb85230b72175c3a487470ea628fc6da86a50cc63d5c7158dd506ca25b40798a290c5e36640ba8f4e800f018400d8b19001a013c029800900c62e843a484bf0ada119403a8f49191228fc0068551042203fc06680071692275a003c23b12d2001c4884063894e0a6400d4009809e018458c804117421d24394805312da2c540b8801b0012))) (q (q (ReplayFast.packedGroup 6 0x159400c8563010a00740298bbf00ea001473e85390086003406680cf018a119c00080bb018a17bc22e807d093e018a006c5f9177a003c02b80b28017002c00180b9004a025c01580910b7a0de42b280190bde17dc2b185f9001a013c05d80150eae007402981d500421d0419380b302de01e42a3402183aa17d42b185791eae1dac73584b52215005605d804f0122017c03b8053217e16942428060801b17bc006805f00ee014c00e80590af2016a006c45d0eae00745df8053013a01d2005c0030172159400c85ef0ac617e473e8025012e010c005800d08ba1d5c1b983fd003a2efc029807513aa2cda006c003012e009405c8565003217bc2b1805f021e014c113807501ee216a005c04f00de02ec04081a9017e024c30c80cd02fa43cc19385a70af2011400780528007003401c800300160a1402580988017002c0298075019e0014042800b00a60a140088a950d7a28fc6c3802a801700740054003801a01d401c828500360a647a480030132014c0258b5109c21c3402f80a1044e010a006c563001a0a1404a803f016a0084155804b00be11b400d80370aa23d2410880b30086075400a403f80720a142b1800d016a00840088085012a1194002803f152a070c35f868300e6041419c82da80e712fc2f7870d09ce148428b813501421a740b38073008502562b1800d00a500e601c80190ace0a14008408782861d7c8438042807317dc012809106f2021c23a80950af23c543b586ff00710256048808708ea16f425f85f70ac60c8418f80e701f5021e2b180bb226d012e05d82da807310a418f82da804711d457c401d812a00742dd862d0165007606880e3177e0e9c04a81810ae203947418039003a06847e68023168a18b404d8087019a06fc193831f066e0cec19c81a91c2e18642b880270096030c2558467085a039e3268b7c80971b4402540e5812a06041a740d181c602540d880d081c71d9c04ace7d074e02545df8027017216bc0428075048215746da80190972010c71584670a2a017c86c80c1004a1584009c0b90346004c63e4003802e0394005839f000a010c10d8002814b02cc5fd80188017039405981dd004e17cc05780a903a202940028011010a002c05c84bf0ada172c0718da1191204cc08640e39d7600942d880850022074405480b30b0e010c0a7801f1b9615e467081b701c502960598019013202942c28bd317f103960ee85f301ce03947cc40e7804e3aec10580971fda02bc07340e5871e039403740e7800a00447ac808481cb077481c869a802f005c0064073829e02ca006cfed1cfa02ac0ee81f3027e3f8403985f310b6072c0068b2f1e06160c29b40738be62efc0e289eb010a01cc0738025088e02d407285b10ad6020c3318dd5000903962f98bbf038a27ac072808281cf02ac0ee8fe116d22c4c73e83ad052a04fc00d81ca81573fb44a280170be627ac04180ab01cb08fc04240ab817217cc4f5802d010a17cc4f58bbf015202e403980830ad216bc01284471b95005e3028bbf0ade005a041cbbf002101ce041807301fd01f603e80ab017d038e04b8f8d0131031602780bb0189038616c80ec81bf0b7407640dd85ca03b206dc2f101d9036629280ec81af0bbc07640d5855e03b2069c41f0905032620f80e0818f107c07240078876001a062c439000d02fe2138006817b0c1c00340bb865e001a055c331000d024e23e8006810f036c003408381b2001a03ec391000d01ce22c800680df0e2c003405584721c4a025c0f501d900f6225803c808300bc73e8e2b009500be0558171045100ae73e8042804f00bc0158e6f004d00be003844900e900ae012844f00e9009e03a844d00bd000600d80ed00020154043807d0482029c7c9400187d2009c000806f0482126408b8e3280030fa41ca80a30b7e38ac5d58bad0ed61dc4049802f020e03a437783df074600ac2c9837f06fa0a0406e8c07029a0002013c0270082020c71588c70ed601cc377802b050a09fc05c402b87d20e540518dff1df60e841d2858b0b262eb40748e8f180e009a001c003005502e60018b2c816f000c51940b58006031a024c003009102ce0018b308163000c15d40af8006094a04bc003012d02b600182d28157000c1d440a98006144a053c0031e41029600190f88133000c7e3409580061272049c0030f8d02460018afc811b000c4e7408b80062882043c00314f902160018a8c8107000c400407d8006223203ac003113501ce001881880df000c4d34067800625da032c0031281017e0018b2480ab000c4f1405380062902025c0031329011e001891a8087000c4f940418006214a01dc00312c900ce00188e6805f000c4674027800620ba012c00315c100660018b32802f000c0978fbd165900460018984801b117c06a8373203a004412681bf01dd000e0018bbf002d000e0018e7d010a279c001800d010a2c9c0138003004a005c00c80851de618bc3a986631baa03dc4ff4027800639f4012800d003202141cc8978800739f400b800d000612fc01382ab05b60c7c232803301f20a845d080070e921bfc07f80cd0eaa2c3c5694027800639f400b802700de009400682db063e12fc00c80f905422e8400387490ea61bfc331805f015a119c2b08052804f000c00b85d30201009600b8003004a151401382ab00ca04fc03a802f0395) (ReplayFast.packedGroup 5 0x388421585a703c20f4406381630011000e00880151c2e00340698d2b001e005c0648cb900063272008c00f0051000e000800d0016101c69484910005003e000800f00ba00346f28007000a07d41ba82491822349c06e80db01c2348c0088d2c8017002c0a78022802f000400b8e13001a034c00980191a55002635790e51a46304400482b904ed006600084071a52003465c849113c1005e00680d300d634ac00ac00f0027385c124400f80da0002006c0010ba200341ff841901fa171c0098007000a092400740138002184c02640118d8a3492007cc111a52037c13b8d25058a348a006cdb30001002e23a846d11c100160028292800f388c0004005843e0002001c07f110d000600083bf000200142308003000e39f4005801d04922f7c30c8dde800b001400585770002449c2308ebb001a081c03480c0800b001c005801d0009003600181a30a723532005c00111c6449c75d81a30582000c00380a90a7201c2002ce7d0491000e0068005015602e40038001001602b473e802d008e000475d800700ca000c0548eac801b001405580b9000e000475d800f01660034533808b053600ca007c001000a0624156800f0b3207cc86e80110a7236b2008c13501720624000802d0156118c0038ebb1eba362c0b28f0b11a209ec19c80ff0e2a033400c8b3b0e3236d475f8041005e02da007d12700010036000912701a9001601380b9000e0004893800b015e0044007801909720034002400f812e02e42d780011d7602442de8f6100623aca006c0d900f5002e0058001224e068a005c00b0002449c29c400b855a002c0598007003a00042308e7d04922fac6ef8dad1df21862005c007003a15dc00091271d7613ac06a8e7d009202241248a8f0119001e25980008007019c237803a8003000c10d8001000e01d411e8e1700a5001e000801700a608ec041400180023fb40014001801a017c05180250b62000c0008053001601d42b5855f0aba19843b586fd006a013c01e8091000e03345a4800e800f000c037800708ce38ac007cff10085002e00580f70005002e00080250b62003405182850aba1bf400680a3004a16c402f80010ae6000c00d8f490166002c2dd84bf0466012a006c5d10005002e0528010800700040018027004a021403a85b10482002c00e80531352023c35e876b014e16c42b586610aee021c007801907c20032007c0b90972003600983730962119c715802a801700040018027004a01d404282410b6200140588dca800739f4001801700a5000e0428043177e02a40028011003e01546298b610af202cc00c816f1ca10006005801b0006025c012800b0172)) (q (ReplayFast.packedGroup 2 0x32e420d8de51a52000c00580ca8007000c00684851a56124457783b9076e320c6928bc3013e40b405e400b8002014420d8d2900ba00340ac8de1061a1e1c6918ad3073a3172004c00d000a0dd460880d71a4d000e000800d01a6005c007801517ae34ac70b8011001617240ac8bfd080e181c694800303ea) (ReplayFast.packedGroup 1 0x1043e39f40008003000a069c00940058036001c124400380020034001800518220024694840706ea349c06e80e11a461d0c69240038002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26669 : (runProg 6 (evenMask 217) (s26669,get4 s26669 0) p26669).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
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
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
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
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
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
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h31 h56 h63 h64 h74 h76 h80 h84 h87 h90 h94 h102 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u12 := (R u76 Z546 76)
  have u23 := (R u87 Z1129 87)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s26669 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4919 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1365 u28 28),Z5517,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u76 Z2275 76),Z6664,(R u76 Z2275 76),(R u76 Z2275 76)⟩,(R u126 Z3197 126)⟩,⟨⟨(R u7 Z337 7),(R (R Z5033 u56 56) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1727,Z5639,Z1727,Z1727⟩,⟨(R (R Z2450 u79 79) u127 127),Z7247,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,Z3475⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R (R Z5184 u56 56) u84 84) u120 120),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1853,Z5819,Z1853,Z1853⟩,⟨Z2649,(R (R Z7643 u28 28) u31 31),Z2649,Z2649⟩,Z3737⟩,⟨⟨Z1058,(R (R Z5307 u56 56) u120 120),Z1058,Z1058⟩,⟨(R u57 Z2095 57),(R Z6260 u31 31),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z2848 u23 23) u56 56),Z7845,(R (R Z2848 u23 23) u56 56),(R (R Z2848 u23 23) u56 56)⟩,(R Z4123 u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4956,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1447,Z5557,Z1447,Z1447⟩,⟨Z2304,Z6856,Z2304,Z2304⟩,Z3321⟩,⟨⟨(R u65 Z430 65),(R Z5065 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1754,Z5678,Z1754,Z1754⟩,⟨Z2485,(R Z7368 u31 31),Z2485,Z2485⟩,Z3534⟩,⟨⟨(R u1 Z814 1),Z5225,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1885,(R (R Z5847 u56 56) u120 120),Z1885,Z1885⟩,⟨Z2680,Z7728,Z2680,Z2680⟩,Z3782⟩,⟨⟨Z1114,Z5438,Z1114,Z1114⟩,⟨Z2157,Z6408,Z2157,Z2157⟩,(R u121 Z2959 121),(R (R Z4241 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4976 u56 56) u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u62 Z1516 62),(R (R Z5584 u56 56) u120 120),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2347,Z6990,Z2347,Z2347⟩,Z3375⟩,⟨⟨(R u76 Z582 76),(R Z5111 u84 84),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R Z1813 u67 67) u103 103),(R (R Z5758 u56 56) u120 120),(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨(R u121 Z2541 121),(R (R Z7457 u31 31) u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3617⟩,⟨⟨(R u90 Z907 90),Z5245,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u102 Z1965 102),Z6004,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2723,(R Z7763 u28 28),Z2723,Z2723⟩,Z3837⟩,⟨⟨Z1182,(R (R Z5470 u56 56) u120 120),Z1182,Z1182⟩,⟨Z2212,Z6492,Z2212,Z2212⟩,(R u57 Z3032 57),Z4439⟩⟩,⟨⟨⟨(R Z269 u38 38),Z5000,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R (R Z1658 u80 80) u94 94),Z5618,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R u126 (R u102 Z2391 102) 126),(R (R Z7140 u31 31) u74 74),(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,Z3425⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R Z5158 u84 84),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1829,(R (R Z5786 u56 56) u120 120),Z1829,Z1829⟩,⟨Z2602,(R Z7579 u31 31),Z2602,Z2602⟩,Z3670⟩,⟨⟨Z980,Z5279,Z980,Z980⟩,⟨(R u7 Z1995 7),(R Z6156 u74 74),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2770,Z7798,Z2770,Z2770⟩,Z3877⟩,⟨⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5491 u56 56) u120 120),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2245,(R Z6577 u31 31),Z2245,Z2245⟩,Z3115,Z4641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4925,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1389,Z5525,Z1389,Z1389⟩,⟨Z2279,Z6708,Z2279,Z2279⟩,(R u126 Z3207 126)⟩,⟨⟨(R u7 Z341 7),Z5038,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1738 u38 38),(R (R Z5647 u56 56) u120 120),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2454,(R Z7259 u31 31),Z2454,Z2454⟩,Z3505⟩,⟨⟨(R u7 Z710 7),Z5208,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1858,Z5824,Z1858,Z1858⟩,⟨Z2659,Z7669,Z2659,Z2659⟩,Z3752⟩,⟨⟨Z1076,Z5419,Z1076,Z1076⟩,⟨(R u121 Z2119 121),Z6276,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2939 57),Z7850,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4151 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4960,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1471 u31 31) u61 61),(R (R Z5563 u56 56) u120 120),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R Z2316 u61 61),Z6864,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3328⟩,⟨⟨Z458,(R Z5092 u84 84),Z458,Z458⟩,⟨Z1758,Z5687,Z1758,Z1758⟩,⟨Z2497,(R Z7418 u80 80),Z2497,Z2497⟩,Z3575⟩,⟨⟨(R u65 Z840 65),Z5229,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1897,(R (R Z5857 u56 56) u120 120),Z1897,Z1897⟩,⟨Z2694,(R (R Z7737 u28 28) u31 31),Z2694,Z2694⟩,Z3803⟩,⟨⟨(R Z1127 u94 94),Z5444,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2183 u122 122),Z6424,(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u121 Z2963 121),Z4335⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4983,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R Z1602 u79 79) u127 127),Z5592,(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R u62 Z2358 62),(R Z7005 u31 31),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3384⟩,⟨⟨(R (R u76 (R Z595 u74 74) 76) u80 80),(R Z5119 u84 84),(R (R u76 (R Z595 u74 74) 76) u80 80),(R (R u76 (R Z595 u74 74) 76) u80 80)⟩,⟨(R (R Z1817 u67 67) u103 103),Z5764,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u121 Z2548 121),(R Z7469 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3633⟩,⟨⟨(R Z913 u84 84),(R (R Z5255 u56 56) u120 120),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u102 Z1972 102),(R Z6044 u80 80),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2735,(R Z7776 u31 31),Z2735,Z2735⟩,Z3859⟩,⟨⟨(R Z1203 u23 23),Z5475,(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨Z2224,Z6508,Z2224,Z2224⟩,(R u121 Z3047 121),(R (R Z4501 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u102 Z292 102),Z5015,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u1 Z1672 1),Z5623,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2402,(R Z7168 u74 74),Z2402,Z2402⟩,Z3443⟩,⟨⟨Z653,(R Z5165 u84 84),Z653,Z653⟩,⟨Z1833,Z5794,Z1833,Z1833⟩,⟨(R Z2612 u122 122),(R Z7590 u28 28),(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3692⟩,⟨⟨(R Z994 u28 28),Z5287,(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R (R Z2051 u38 38) u56 56),Z6184,(R (R Z2051 u38 38) u56 56),(R (R Z2051 u38 38) u56 56)⟩,⟨(R u62 Z2790 62),Z7810,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3881⟩,⟨⟨(R u121 Z1279 121),Z5497,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2253,(R Z6592 u31 31),Z2253,Z2253⟩,(R Z3120 u122 122),(R (R Z4681 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4930,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u90 Z1421 90),Z5543,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u76 Z2283 76),(R (R Z6839 u28 28) u31 31),(R u76 Z2283 76),(R u76 Z2283 76)⟩,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩,⟨⟨Z387,Z5043,Z387,Z387⟩,⟨(R u102 Z1743 102),Z5664,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2461,(R Z7264 u31 31),Z2461,Z2461⟩,Z3519⟩,⟨⟨(R u7 Z723 7),Z5214,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1863,(R (R Z5829 u56 56) u120 120),Z1863,Z1863⟩,⟨Z2663,(R (R Z7688 u28 28) u31 31),Z2663,Z2663⟩,Z3760⟩,⟨⟨Z1082,Z5427,Z1082,Z1082⟩,⟨(R u121 Z2126 121),(R Z6304 u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z2946 57),(R (R (R Z4179 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4966,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1495 u94 94),(R (R Z5569 u56 56) u120 120),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2321 u61 61),Z6876,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3341⟩,⟨⟨Z493,(R Z5098 u84 84),Z493,Z493⟩,⟨Z1787,(R (R Z5695 u56 56) u120 120),Z1787,Z1787⟩,⟨(R Z2505 u80 80),(R Z7437 u80 80),(R Z2505 u80 80),(R Z2505 u80 80)⟩,Z3593⟩,⟨⟨(R u65 Z853 65),Z5235,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1914,(R (R Z5866 u56 56) u120 120),Z1914,Z1914⟩,⟨(R Z2713 u120 120),(R Z7743 u28 28),(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3811⟩,⟨⟨(R u87 (R u71 Z1163 71) 87),(R (R Z5451 u56 56) u120 120),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨(R (R Z2188 u74 74) u122 122),Z6440,(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,(R u62 (R u57 Z2971 57) 62),(R (R Z4359 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z4988 u56 56) u120 120),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),Z5609,(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨(R Z2370 u38 38),Z7033,(R Z2370 u38 38),(R Z2370 u38 38)⟩,Z3390⟩,⟨⟨Z615,(R Z5130 u84 84),Z615,Z615⟩,⟨Z1821,Z5770,Z1821,Z1821⟩,⟨Z2566,(R Z7486 u80 80),Z2566,Z2566⟩,Z3644⟩,⟨⟨(R Z938 u23 23),Z5270,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u102 Z1976 102),Z6076,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R Z2744 u61 61),(R Z7783 u31 31),(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3863⟩,⟨⟨(R (R (R Z1234 u72 72) u84 84) u120 120),Z5481,(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨Z2236,Z6528,Z2236,Z2236⟩,(R u121 Z3060 121),Z4591⟩⟩,⟨⟨⟨(R u7 Z304 7),Z5019,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u65 Z1695 65),Z5628,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u63 Z2409 63),(R Z7217 u28 28),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3452⟩,⟨⟨Z657,(R (R (R Z5169 u56 56) u84 84) u120 120),Z657,Z657⟩,⟨Z1837,Z5800,Z1837,Z1837⟩,⟨Z2623,(R Z7594 u28 28),Z2623,Z2623⟩,Z3710⟩,⟨⟨Z1032,Z5292,Z1032,Z1032⟩,⟨(R Z2055 u56 56),Z6212,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 Z2807 126),Z7823,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3885⟩,⟨⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),Z5504,(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨(R Z2264 u12 12),Z6616,(R Z2264 u12 12),(R Z2264 u12 12)⟩,(R u126 (R u121 Z3156 121) 126),(R (R Z4711 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4935,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u76 Z1430 76),Z5551,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u76 Z2287 76),(R Z6846 u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R u1 Z405 1),(R (R Z5051 u56 56) u120 120),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u102 Z1750 102),Z5670,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R Z2477 u64 64),(R (R Z7298 u31 31) u80 80),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3525⟩,⟨⟨(R Z779 u12 12),(R (R Z5219 u56 56) u120 120),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1867,(R (R Z5835 u56 56) u120 120),Z1867,Z1867⟩,⟨Z2668,Z7714,Z2668,Z2668⟩,Z3775⟩,⟨⟨Z1100,Z5434,Z1100,Z1100⟩,⟨Z2145,(R Z6328 u80 80),Z2145,Z2145⟩,(R u121 Z2955 121),Z4215⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4971,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u62 Z1504 62),Z5577,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2342,(R Z6922 u28 28),Z2342,Z2342⟩,Z3357⟩,⟨⟨(R u76 Z529 76),(R Z5107 u84 84),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1793,(R (R Z5705 u56 56) u120 120),Z1793,Z1793⟩,⟨(R u57 Z2512 57),(R (R (R Z7444 u28 28) u31 31) u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3613⟩,⟨⟨Z877,Z5240,Z877,Z877⟩,⟨(R u102 Z1957 102),(R Z5972 u80 80),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7752 u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3825⟩,⟨⟨(R u87 (R u71 Z1171 71) 87),Z5466,(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨Z2196,Z6468,Z2196,Z2196⟩,(R u57 Z3022 57),(R (R Z4409 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4994,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1639,Z5613,Z1639,Z1639⟩,⟨(R u126 Z2384 126),(R (R (R Z7072 u28 28) u74 74) u80 80),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3417⟩,⟨⟨Z635,(R Z5149 u84 84),Z635,Z635⟩,⟨Z1825,(R (R Z5776 u56 56) u120 120),Z1825,Z1825⟩,⟨Z2585,(R (R Z7522 u28 28) u31 31),Z2585,Z2585⟩,Z3651⟩,⟨⟨Z971,(R (R Z5274 u56 56) u120 120),Z971,Z971⟩,⟨(R u7 Z1987 7),(R (R Z6112 u74 74) u80 80),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2764,(R Z7791 u31 31),Z2764,Z2764⟩,Z3873⟩,⟨⟨(R u57 Z1251 57),Z5486,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2240,(R Z6544 u28 28),Z2240,Z2240⟩,(R (R Z3094 u28 28) u64 64),Z4623⟩⟩,⟨⟨⟨(R u7 Z315 7),Z5029,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1706,Z5634,Z1706,Z1706⟩,⟨(R u63 Z2417 63),Z7240,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3469⟩,⟨⟨Z676,(R (R (R Z5175 u56 56) u84 84) u120 120),Z676,Z676⟩,⟨Z1847,(R (R Z5808 u56 56) u120 120),Z1847,Z1847⟩,⟨Z2643,Z7615,Z2643,Z2643⟩,Z3725⟩,⟨⟨(R Z1049 u23 23),Z5298,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u57 Z2086 57),Z6244,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2825,Z7830,Z2825,Z2825⟩,Z4071⟩,⟨⟨Z1355,Z5512,Z1355,Z1355⟩,⟨Z2271,Z6644,Z2271,Z2271⟩,(R u62 Z3192 62),(R Z4914 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4922,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1366 u28 28) u31 31),(R (R Z5518 u56 56) u120 120),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2276,Z6672,Z2276,Z2276⟩,(R u126 Z3198 126)⟩,⟨⟨(R u7 Z338 7),Z5034,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1728,(R (R Z5640 u56 56) u120 120),Z1728,Z1728⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R Z7248 u28 28) u31 31),(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,Z3498⟩,⟨⟨(R (R Z703 u74 74) u94 94),(R (R (R Z5187 u56 56) u84 84) u120 120),(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨Z1854,(R (R Z5820 u56 56) u120 120),Z1854,Z1854⟩,⟨Z2651,(R Z7655 u31 31),Z2651,Z2651⟩,Z3739⟩,⟨⟨(R u87 Z1064 87),Z5308,(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨(R u121 Z2112 121),Z6264,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u87 Z2864 87),Z7846,(R u87 Z2864 87),(R u87 Z2864 87)⟩,(R Z4131 u84 84)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4957,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1464,Z5559,Z1464,Z1464⟩,⟨Z2308,Z6858,Z2308,Z2308⟩,Z3322⟩,⟨⟨(R u65 Z431 65),(R Z5068 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u102 Z1755 102),Z5681,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2486,Z7379,Z2486,Z2486⟩,Z3545⟩,⟨⟨(R u1 Z817 1),Z5226,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1893 u38 38),Z5848,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2681,(R (R Z7733 u28 28) u31 31),Z2681,Z2681⟩,Z3783⟩,⟨⟨Z1121,Z5439,Z1121,Z1121⟩,⟨Z2159,(R Z6412 u28 28),Z2159,Z2159⟩,(R u121 Z2960 121),(R (R Z4243 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4979,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u62 Z1520 62),Z5588,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2348,(R (R Z6992 u28 28) u31 31),Z2348,Z2348⟩,Z3376⟩,⟨⟨(R u76 Z592 76),(R (R (R Z5112 u56 56) u84 84) u120 120),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R Z1814 u67 67) u103 103),Z5759,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u121 Z2542 121),(R (R Z7458 u31 31) u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3618⟩,⟨⟨(R u90 Z908 90),Z5249,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u102 Z1966 102),Z6008,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2726,(R Z7764 u28 28),Z2726,Z2726⟩,Z3841⟩,⟨⟨Z1193,Z5471,Z1193,Z1193⟩,⟨Z2213,(R Z6496 u28 28),Z2213,Z2213⟩,(R u57 Z3033 57),Z4443⟩⟩,⟨⟨⟨(R Z270 u38 38),Z5012,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1659,Z5619,Z1659,Z1659⟩,⟨(R u126 Z2393 126),(R (R Z7141 u31 31) u74 74),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3427⟩,⟨⟨(R Z650 u69 69),(R Z5161 u84 84),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1830,Z5790,Z1830,Z1830⟩,⟨(R Z2607 u122 122),Z7586,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3689⟩,⟨⟨Z982,(R (R Z5282 u56 56) u120 120),Z982,Z982⟩,⟨(R u7 Z1996 7),(R Z6160 u74 74),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2772,Z7799,Z2772,Z2772⟩,Z3878⟩,⟨⟨(R u121 Z1274 121),Z5492,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2247,(R Z6580 u31 31),Z2247,Z2247⟩,Z3116,Z4651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4927,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1390,(R (R Z5529 u56 56) u120 120),Z1390,Z1390⟩,⟨Z2280,(R Z6796 u28 28),Z2280,Z2280⟩,(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩,⟨⟨(R u7 Z342 7),(R (R Z5039 u56 56) u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u102 Z1739 102),Z5648,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2455,(R Z7260 u31 31),Z2455,Z2455⟩,Z3506⟩,⟨⟨(R u7 Z714 7),Z5209,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1859,(R (R Z5825 u56 56) u120 120),Z1859,Z1859⟩,⟨Z2660,Z7673,Z2660,Z2660⟩,Z3754⟩,⟨⟨Z1077,Z5421,Z1077,Z1077⟩,⟨(R u121 Z2121 121),Z6284,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2940 57),Z7852,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4163 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4961,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1472 u61 61),Z5564,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R Z2318 u61 61),Z6865,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3333⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z5094 u84 84),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1762,Z5689,Z1762,Z1762⟩,⟨(R Z2502 u80 80),(R Z7423 u80 80),(R Z2502 u80 80),(R Z2502 u80 80)⟩,Z3579⟩,⟨⟨(R u65 Z843 65),Z5231,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z1902 102),Z5858,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2695,(R (R Z7738 u28 28) u31 31),Z2695,Z2695⟩,Z3806⟩,⟨⟨(R Z1128 u94 94),Z5445,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R Z2185 u74 74) u122 122),Z6428,(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,(R (R u121 Z2964 121) u122 122),Z4339⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4984,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1606,(R (R Z5595 u56 56) u120 120),Z1606,Z1606⟩,⟨(R u62 Z2360 62),(R Z7006 u31 31),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3385⟩,⟨⟨(R (R u76 (R Z598 u74 74) 76) u80 80),(R Z5121 u84 84),(R (R u76 (R Z598 u74 74) 76) u80 80),(R (R u76 (R Z598 u74 74) 76) u80 80)⟩,⟨Z1818,(R (R Z5765 u56 56) u120 120),Z1818,Z1818⟩,⟨(R u121 Z2550 121),(R Z7479 u80 80),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3635⟩,⟨⟨Z917,Z5256,Z917,Z917⟩,⟨(R u102 Z1973 102),Z6056,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2738,(R Z7777 u31 31),Z2738,Z2738⟩,Z3860⟩,⟨⟨(R (R Z1205 u23 23) u56 56),Z5477,(R (R Z1205 u23 23) u56 56),(R (R Z1205 u23 23) u56 56)⟩,⟨Z2230,Z6512,Z2230,Z2230⟩,(R u121 Z3048 121),(R (R Z4503 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u102 Z293 102),Z5016,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u65 Z1689 65),Z5625,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2403,(R Z7179 u31 31),Z2403,Z2403⟩,Z3445⟩,⟨⟨Z654,(R Z5166 u84 84),Z654,Z654⟩,⟨Z1834,Z5796,Z1834,Z1834⟩,⟨Z2613,(R Z7591 u28 28),Z2613,Z2613⟩,Z3694⟩,⟨⟨(R Z995 u28 28),Z5288,(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R Z2052 u38 38),Z6188,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R (R Z2795 u38 38) u56 56),Z7813,(R (R Z2795 u38 38) u56 56),(R (R Z2795 u38 38) u56 56)⟩,Z3882⟩,⟨⟨(R u121 Z1280 121),Z5499,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2254,(R Z6596 u31 31),Z2254,Z2254⟩,(R Z3121 u122 122),(R (R Z4683 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4931,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5544,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R u76 Z2284 76),(R Z6840 u28 28),(R u76 Z2284 76),(R u76 Z2284 76)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u1 Z389 1),(R (R Z5044 u56 56) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u102 Z1744 102),Z5665,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2463,Z7287,Z2463,Z2463⟩,Z3521⟩,⟨⟨Z761,Z5215,Z761,Z761⟩,⟨Z1864,Z5830,Z1864,Z1864⟩,⟨Z2664,(R Z7695 u28 28),Z2664,Z2664⟩,Z3762⟩,⟨⟨Z1088,(R (R Z5428 u56 56) u120 120),Z1088,Z1088⟩,⟨(R u121 Z2128 121),(R Z6308 u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z2947 57),Z4195⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4967,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1496 u94 94),Z5570,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2334,Z6879,Z2334,Z2334⟩,Z3351⟩,⟨⟨(R Z514 u12 12),(R (R (R Z5099 u56 56) u84 84) u120 120),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1788,(R (R Z5699 u56 56) u120 120),Z1788,Z1788⟩,⟨(R Z2506 u80 80),(R Z7438 u80 80),(R Z2506 u80 80),(R Z2506 u80 80)⟩,Z3594⟩,⟨⟨Z859,Z5237,Z859,Z859⟩,⟨(R (R Z1923 u69 69) u103 103),(R (R Z5869 u56 56) u120 120),(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7744 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3821⟩,⟨⟨(R u87 (R u71 Z1165 71) 87),Z5452,(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨Z2189,Z6452,Z2189,Z2189⟩,(R u63 (R u57 Z3019 57) 63),Z4371⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),Z4989,(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨(R (R Z1630 u31 31) u64 64),Z5610,(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩,⟨(R u126 Z2377 126),(R Z7042 u74 74),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3412⟩,⟨⟨Z621,(R (R (R Z5135 u56 56) u84 84) u120 120),Z621,Z621⟩,⟨Z1822,(R (R Z5771 u56 56) u120 120),Z1822,Z1822⟩,⟨Z2581,(R Z7491 u28 28),Z2581,Z2581⟩,Z3645⟩,⟨⟨(R Z940 u23 23),Z5271,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u7 Z1981 7),Z6080,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2745 u61 61),(R Z7787 u31 31),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3864⟩,⟨⟨Z1235,Z5482,Z1235,Z1235⟩,⟨Z2237,Z6529,Z2237,Z2237⟩,Z3071,Z4595⟩⟩,⟨⟨⟨(R u7 Z306 7),Z5022,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u65 Z1698 65),(R (R Z5629 u56 56) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u63 Z2411 63),(R Z7229 u31 31),(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3455⟩,⟨⟨Z663,(R Z5170 u84 84),Z663,Z663⟩,⟨Z1838,Z5803,Z1838,Z1838⟩,⟨Z2632,(R Z7595 u28 28),Z2632,Z2632⟩,Z3713⟩,⟨⟨(R Z1044 u23 23),Z5294,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u102 Z2067 102),Z6216,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z7825,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,Z3886⟩,⟨⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R Z5506 u56 56) u120 120),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨(R Z2268 u12 12),Z6632,(R Z2268 u12 12),(R Z2268 u12 12)⟩,(R u126 (R u121 Z3157 121) 126),(R (R Z4723 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4952,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5553,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u76 Z2288 76),(R Z6848 u31 31),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3318⟩,⟨⟨(R u65 Z424 65),(R (R Z5054 u56 56) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u102 Z1751 102),Z5673,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R Z2478 u64 64),(R Z7322 u28 28),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3528⟩,⟨⟨(R Z780 u12 12),Z5220,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1869,(R (R Z5840 u56 56) u120 120),Z1869,Z1869⟩,⟨Z2670,Z7716,Z2670,Z2670⟩,Z3776⟩,⟨⟨Z1101,Z5435,Z1101,Z1101⟩,⟨Z2147,(R Z6340 u80 80),Z2147,Z2147⟩,(R u121 Z2956 121),Z4219⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4972,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u62 Z1509 62),(R (R Z5578 u56 56) u120 120),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2344,(R (R Z6936 u28 28) u80 80),Z2344,Z2344⟩,Z3359⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R Z5108 u84 84),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1794,Z5754,Z1794,Z1794⟩,⟨(R u57 Z2518 57),(R (R Z7454 u31 31) u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3614⟩,⟨⟨(R u90 Z895 90),Z5241,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u102 Z1959 102),Z5980,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2719,(R Z7753 u28 28),Z2719,Z2719⟩,Z3830⟩,⟨⟨(R u87 (R u71 Z1172 71) 87),Z5467,(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨Z2198,Z6472,Z2198,Z2198⟩,(R u63 (R u57 Z3029 57) 63),(R (R Z4411 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4996,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1653 u80 80) u94 94),(R (R Z5614 u56 56) u120 120),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u126 Z2386 126),(R (R Z7097 u28 28) u74 74),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3420⟩,⟨⟨Z644,(R Z5150 u84 84),Z644,Z644⟩,⟨Z1826,Z5777,Z1826,Z1826⟩,⟨Z2586,(R Z7568 u28 28),Z2586,Z2586⟩,Z3661⟩,⟨⟨Z973,Z5275,Z973,Z973⟩,⟨(R u7 Z1990 7),(R Z6120 u74 74),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2766,(R Z7792 u31 31),Z2766,Z2766⟩,Z3874⟩,⟨⟨(R u121 (R u90 Z1265 90) 121),Z5488,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2242,(R Z6568 u28 28),Z2242,Z2242⟩,(R (R Z3097 u28 28) u64 64),Z4627⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u23 23),Z5030,(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨Z1712,(R (R Z5635 u56 56) u120 120),Z1712,Z1712⟩,⟨Z2423,Z7241,Z2423,Z2423⟩,Z3470⟩,⟨⟨Z687,(R Z5176 u84 84),Z687,Z687⟩,⟨Z1848,Z5812,Z1848,Z1848⟩,⟨Z2645,Z7630,Z2645,Z2645⟩,Z3727⟩,⟨⟨(R u87 Z1051 87),(R (R Z5300 u56 56) u120 120),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨(R u57 Z2089 57),Z6248,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u63 Z2836 63),Z7831,(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z4091⟩,⟨⟨(R (R Z1362 u28 28) u31 31),Z5513,(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R u76 Z2272 76),Z6652,(R u76 Z2272 76),(R u76 Z2272 76)⟩,(R u62 Z3193 62),(R Z4915 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4923,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1373,Z5519,Z1373,Z1373⟩,⟨(R u76 Z2277 76),Z6680,(R u76 Z2277 76),(R u76 Z2277 76)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u7 Z339 7),Z5036,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1732,Z5641,Z1732,Z1732⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),(R Z7257 u31 31),(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,Z3501⟩,⟨⟨(R (R (R Z704 u74 74) u80 80) u94 94),(R Z5188 u84 84),(R (R (R Z704 u74 74) u80 80) u94 94),(R (R (R Z704 u74 74) u80 80) u94 94)⟩,⟨Z1855,Z5821,Z1855,Z1855⟩,⟨Z2655,(R Z7656 u31 31),Z2655,Z2655⟩,Z3741⟩,⟨⟨Z1067,(R (R Z5310 u56 56) u120 120),Z1067,Z1067⟩,⟨(R u121 Z2115 121),Z6268,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R Z2872 u103 103) u120 120) u127 127),Z7848,(R (R (R Z2872 u103 103) u120 120) u127 127),(R (R (R Z2872 u103 103) u120 120) u127 127)⟩,(R Z4135 u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4958,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1469 u31 31) u61 61),Z5560,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨Z2310,Z6859,Z2310,Z2310⟩,Z3323⟩,⟨⟨(R Z436 u74 74),(R (R (R Z5070 u56 56) u84 84) u120 120),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u102 Z1756 102),(R (R Z5684 u56 56) u120 120),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2488,Z7392,Z2488,Z2488⟩,Z3572⟩,⟨⟨(R u1 Z823 1),Z5227,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1894 u38 38),(R (R Z5850 u56 56) u120 120),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2682,(R (R Z7734 u28 28) u31 31),Z2682,Z2682⟩,Z3784⟩,⟨⟨(R Z1124 u94 94),(R (R Z5440 u56 56) u120 120),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2162,(R Z6416 u31 31),Z2162,Z2162⟩,(R u121 Z2961 121),Z4315⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4981,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u87 Z1581 87),Z5589,(R u87 Z1581 87),(R u87 Z1581 87)⟩,⟨(R u62 Z2351 62),(R Z7002 u31 31),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3380⟩,⟨⟨(R (R u76 (R Z593 u74 74) 76) u80 80),(R Z5117 u84 84),(R (R u76 (R Z593 u74 74) 76) u80 80),(R (R u76 (R Z593 u74 74) 76) u80 80)⟩,⟨(R Z1815 u67 67),Z5761,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u121 Z2544 121),(R (R Z7459 u31 31) u80 80),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3619⟩,⟨⟨Z909,Z5251,Z909,Z909⟩,⟨(R u102 Z1969 102),(R Z6032 u74 74),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2729,(R Z7769 u31 31),Z2729,Z2729⟩,Z3854⟩,⟨⟨Z1196,Z5473,Z1196,Z1196⟩,⟨Z2220,(R Z6500 u31 31),Z2220,Z2220⟩,(R u57 Z3034 57),(R (R Z4459 u56 56) u120 120)⟩⟩,⟨⟨⟨Z290,Z5013,Z290,Z290⟩,⟨(R u1 Z1663 1),Z5621,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 (R u102 Z2394 102) 126),(R (R Z7143 u31 31) u74 74),(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,Z3428⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R (R (R Z5162 u56 56) u84 84) u120 120),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1831,Z5792,Z1831,Z1831⟩,⟨(R Z2608 u122 122),(R (R Z7588 u28 28) u31 31),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3690⟩,⟨⟨Z989,Z5283,Z989,Z989⟩,⟨(R u7 Z1997 7),Z6172,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 Z2777 62),Z7801,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3879⟩,⟨⟨(R u121 Z1276 121),Z5495,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2248,(R Z6584 u31 31),Z2248,Z2248⟩,(R Z3118 u122 122),(R (R Z4663 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4928,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1391,Z5530,Z1391,Z1391⟩,⟨(R u76 Z2281 76),(R Z6808 u28 28),(R u76 Z2281 76),(R u76 Z2281 76)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z343 7),Z5040,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1740,(R (R Z5650 u56 56) u120 120),Z1740,Z1740⟩,⟨Z2458,(R Z7261 u31 31),Z2458,Z2458⟩,Z3510⟩,⟨⟨(R u7 Z716 7),Z5210,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1860,Z5826,Z1860,Z1860⟩,⟨Z2661,Z7674,Z2661,Z2661⟩,Z3756⟩,⟨⟨Z1079,Z5423,Z1079,Z1079⟩,⟨(R u121 Z2123 121),Z6292,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z2941 57),(R Z4167 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4963 u56 56) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1473 u31 31) u61 61),Z5566,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R Z2319 u61 61),Z6867,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3337⟩,⟨⟨(R Z462 u12 12),(R Z5095 u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1765,(R (R Z5690 u56 56) u120 120),Z1765,Z1765⟩,⟨(R Z2503 u80 80),(R Z7428 u80 80),(R Z2503 u80 80),(R Z2503 u80 80)⟩,Z3589⟩,⟨⟨(R u65 Z845 65),(R (R Z5232 u56 56) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u102 Z1903 102),(R (R Z5860 u56 56) u120 120),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2700,(R (R Z7739 u28 28) u31 31),Z2700,Z2700⟩,Z3808⟩,⟨⟨(R u87 (R u71 Z1158 71) 87),Z5446,(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨(R (R Z2186 u74 74) u122 122),Z6432,(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,(R u62 (R u57 Z2966 57) 62),Z4343⟩⟩,⟨⟨⟨Z164,Z4985,Z164,Z164⟩,⟨Z1620,Z5596,Z1620,Z1620⟩,⟨(R u62 Z2364 62),(R Z7007 u31 31),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3386⟩,⟨⟨Z599,(R (R (R Z5124 u56 56) u84 84) u120 120),Z599,Z599⟩,⟨Z1819,Z5766,Z1819,Z1819⟩,⟨(R u121 Z2551 121),(R Z7481 u80 80),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3641⟩,⟨⟨Z919,Z5268,Z919,Z919⟩,⟨(R u102 Z1974 102),Z6060,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R Z2740 u61 61),(R Z7780 u31 31),(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3861⟩,⟨⟨(R (R Z1207 u23 23) u56 56),(R (R Z5478 u56 56) u120 120),(R (R Z1207 u23 23) u56 56),(R (R Z1207 u23 23) u56 56)⟩,⟨Z2233,Z6516,Z2233,Z2233⟩,(R u121 Z3058 121),Z4575⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5017,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u65 Z1692 65),Z5626,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u63 Z2404 63),(R (R Z7193 u31 31) u80 80),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3446⟩,⟨⟨Z655,(R Z5167 u84 84),Z655,Z655⟩,⟨Z1835,Z5798,Z1835,Z1835⟩,⟨Z2619,(R Z7592 u28 28),Z2619,Z2619⟩,Z3696⟩,⟨⟨(R Z996 u28 28),(R (R Z5289 u56 56) u120 120),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R (R Z2053 u38 38) u56 56),Z6192,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u126 Z2803 126),Z7819,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3883⟩,⟨⟨(R u90 Z1316 90),(R (R Z5500 u56 56) u120 120),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2256,(R Z6600 u31 31),Z2256,Z2256⟩,(R Z3123 u122 122),(R (R Z4699 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4933,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u90 Z1424 90),Z5545,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2285,(R Z6841 u28 28),Z2285,Z2285⟩,(R u126 Z3303 126)⟩,⟨⟨(R u1 Z392 1),Z5047,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1746,Z5666,Z1746,Z1746⟩,⟨Z2472,Z7288,Z2472,Z2472⟩,Z3522⟩,⟨⟨Z772,Z5216,Z772,Z772⟩,⟨Z1865,(R (R Z5832 u56 56) u120 120),Z1865,Z1865⟩,⟨Z2665,(R Z7700 u31 31),Z2665,Z2665⟩,Z3763⟩,⟨⟨Z1097,Z5429,Z1097,Z1097⟩,⟨Z2136,(R (R Z6316 u31 31) u80 80),Z2136,Z2136⟩,(R (R u57 Z2948 57) u61 61),Z4199⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4969,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1497 u94 94),Z5573,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2336,(R (R Z6891 u28 28) u74 74),Z2336,Z2336⟩,Z3352⟩,⟨⟨(R Z515 u12 12),(R Z5100 u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1790,(R (R Z5702 u56 56) u120 120),Z1790,Z1790⟩,⟨Z2507,(R Z7439 u80 80),Z2507,Z2507⟩,Z3595⟩,⟨⟨Z864,Z5238,Z864,Z864⟩,⟨(R u102 Z1951 102),(R Z5918 u31 31),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7746 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3823⟩,⟨⟨(R u87 (R u71 Z1167 71) 87),Z5464,(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨Z2190,(R Z6460 u31 31),Z2190,Z2190⟩,(R u57 Z3020 57),Z4391⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4992,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5611,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u126 Z2380 126),(R (R Z7044 u31 31) u74 74),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3413⟩,⟨⟨Z631,(R Z5136 u84 84),Z631,Z631⟩,⟨Z1823,Z5772,Z1823,Z1823⟩,⟨Z2582,(R Z7512 u28 28),Z2582,Z2582⟩,Z3647⟩,⟨⟨(R Z942 u23 23),Z5272,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u7 Z1984 7),Z6092,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2755,(R Z7788 u31 31),Z2755,Z2755⟩,Z3866⟩,⟨⟨(R u57 Z1248 57),Z5484,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2238,Z6532,Z2238,Z2238⟩,(R Z3092 u64 64),Z4607⟩⟩,⟨⟨⟨(R u7 Z308 7),Z5023,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u65 Z1700 65),Z5630,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u63 Z2413 63),Z7232,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3456⟩,⟨⟨Z664,(R Z5172 u84 84),Z664,Z664⟩,⟨Z1845,(R (R Z5804 u56 56) u120 120),Z1845,Z1845⟩,⟨Z2635,(R Z7596 u28 28),Z2635,Z2635⟩,Z3716⟩,⟨⟨(R Z1046 u23 23),(R (R Z5295 u56 56) u120 120),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6232,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u126 Z2816 126),Z7828,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4063⟩,⟨⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),Z5509,(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨Z2269,Z6636,Z2269,Z2269⟩,(R u62 Z3188 62),(R Z4906 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4953,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u90 Z1433 90),Z5555,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2289,(R Z6849 u31 31),Z2289,Z2289⟩,Z3319⟩,⟨⟨(R u65 Z427 65),(R Z5063 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1752,Z5674,Z1752,Z1752⟩,⟨(R Z2480 u64 64),(R (R Z7353 u28 28) u31 31),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3531⟩,⟨⟨(R Z783 u12 12),Z5222,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1870,Z5841,Z1870,Z1870⟩,⟨Z2674,Z7725,Z2674,Z2674⟩,Z3778⟩,⟨⟨Z1102,Z5436,Z1102,Z1102⟩,⟨Z2151,(R Z6368 u31 31),Z2151,Z2151⟩,(R u121 Z2957 121),Z4223⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4973,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u62 Z1510 62),(R (R Z5581 u56 56) u120 120),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2345,(R Z6945 u80 80),Z2345,Z2345⟩,Z3372⟩,⟨⟨(R u76 Z580 76),(R Z5109 u84 84),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1799,Z5755,Z1799,Z1799⟩,⟨(R u121 Z2535 121),(R (R Z7455 u31 31) u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3615⟩,⟨⟨Z897,Z5243,Z897,Z897⟩,⟨(R u102 Z1960 102),Z5984,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2720,(R Z7761 u28 28),Z2720,Z2720⟩,Z3833⟩,⟨⟨(R u87 (R u71 Z1174 71) 87),Z5468,(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨Z2207,Z6476,Z2207,Z2207⟩,(R u63 (R u57 Z3030 57) 63),Z4431⟩⟩,⟨⟨⟨Z247,Z4998,Z247,Z247⟩,⟨(R (R Z1655 u80 80) u94 94),Z5615,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R u126 (R u102 Z2388 102) 126),(R (R (R Z7128 u28 28) u31 31) u74 74),(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,Z3422⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z5151 u84 84),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1827,(R (R Z5780 u56 56) u120 120),Z1827,Z1827⟩,⟨Z2590,Z7576,Z2590,Z2590⟩,Z3663⟩,⟨⟨Z976,Z5277,Z976,Z976⟩,⟨(R u7 Z1992 7),(R Z6124 u74 74),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2767,(R Z7793 u31 31),Z2767,Z2767⟩,Z3875⟩,⟨⟨(R u121 (R u90 Z1268 90) 121),Z5489,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2243,(R Z6572 u31 31),Z2243,Z2243⟩,Z3104,Z4635⟩⟩,⟨⟨⟨(R u7 Z335 7),Z5031,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1720,Z5636,Z1720,Z1720⟩,⟨Z2428,Z7244,Z2428,Z2428⟩,Z3471⟩,⟨⟨(R (R (R Z699 u74 74) u80 80) u94 94),(R (R (R Z5180 u56 56) u84 84) u120 120),(R (R (R Z699 u74 74) u80 80) u94 94),(R (R (R Z699 u74 74) u80 80) u94 94)⟩,⟨Z1849,(R (R Z5814 u56 56) u120 120),Z1849,Z1849⟩,⟨Z2646,Z7631,Z2646,Z2646⟩,Z3733⟩,⟨⟨(R u87 Z1053 87),Z5301,(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨(R u57 Z2091 57),Z6252,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u63 Z2839 63),Z7843,(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z4099⟩,⟨⟨(R (R Z1363 u28 28) u31 31),Z5514,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2273,Z6656,Z2273,Z2273⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z4917 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4924,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1379,Z5522,Z1379,Z1379⟩,⟨(R u76 Z2278 76),Z6688,(R u76 Z2278 76),(R u76 Z2278 76)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u7 Z340 7),Z5037,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1734 u38 38),(R (R Z5644 u56 56) u120 120),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R (R (R Z2453 u79 79) u103 103) u127 127),(R Z7258 u31 31),(R (R (R Z2453 u79 79) u103 103) u127 127),(R (R (R Z2453 u79 79) u103 103) u127 127)⟩,Z3503⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5190 u56 56) u84 84) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1857,Z5823,Z1857,Z1857⟩,⟨Z2656,Z7667,Z2656,Z2656⟩,Z3742⟩,⟨⟨(R Z1074 u69 69),Z5418,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u121 Z2117 121),Z6272,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2936 57),Z7849,(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R Z4137 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4959,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1470 u31 31) u61 61),Z5562,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨Z2313,Z6861,Z2313,Z2313⟩,Z3326⟩,⟨⟨Z447,(R Z5071 u84 84),Z447,Z447⟩,⟨(R u102 Z1757 102),Z5685,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2491,(R (R Z7413 u28 28) u80 80),Z2491,Z2491⟩,Z3574⟩,⟨⟨(R u1 Z825 1),Z5228,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1895 u38 38),(R (R Z5854 u56 56) u120 120),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2686,(R (R Z7736 u28 28) u31 31),Z2686,Z2686⟩,Z3789⟩,⟨⟨(R Z1126 u94 94),Z5441,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2164,Z6420,Z2164,Z2164⟩,(R u121 Z2962 121),Z4319⟩⟩,⟨⟨⟨Z141,Z4982,Z141,Z141⟩,⟨(R u87 Z1590 87),Z5591,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R u62 Z2354 62),(R Z7004 u31 31),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3382⟩,⟨⟨(R (R u76 (R Z594 u74 74) 76) u80 80),(R Z5118 u84 84),(R (R u76 (R Z594 u74 74) 76) u80 80),(R (R u76 (R Z594 u74 74) 76) u80 80)⟩,⟨(R (R Z1816 u67 67) u103 103),Z5762,(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨(R u121 Z2547 121),(R (R Z7460 u31 31) u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3620⟩,⟨⟨(R u90 Z910 90),Z5254,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u102 Z1971 102),Z6040,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨Z2731,(R Z7774 u31 31),Z2731,Z2731⟩,Z3858⟩,⟨⟨Z1199,Z5474,Z1199,Z1199⟩,⟨Z2222,Z6504,Z2222,Z2222⟩,(R u121 Z3046 121),Z4461⟩⟩,⟨⟨⟨(R u102 Z291 102),Z5014,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u1 Z1666 1),(R (R Z5622 u56 56) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2401,(R Z7165 u74 74),Z2401,Z2401⟩,Z3441⟩,⟨⟨Z652,(R Z5163 u84 84),Z652,Z652⟩,⟨Z1832,(R (R Z5793 u56 56) u120 120),Z1832,Z1832⟩,⟨(R Z2611 u122 122),(R Z7589 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3691⟩,⟨⟨(R Z992 u28 28),Z5286,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z2030,(R Z6176 u80 80),Z2030,Z2030⟩,⟨(R u62 Z2781 62),Z7808,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3880⟩,⟨⟨(R u121 Z1277 121),(R (R Z5496 u56 56) u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2250,(R Z6588 u31 31),Z2250,Z2250⟩,(R Z3119 u122 122),Z4667⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4929,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1393,Z5542,Z1393,Z1393⟩,⟨Z2282,(R Z6829 u28 28),Z2282,Z2282⟩,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z344 7),Z5042,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1741,Z5663,Z1741,Z1741⟩,⟨Z2459,(R Z7263 u31 31),Z2459,Z2459⟩,Z3512⟩,⟨⟨(R u7 Z720 7),Z5212,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1862,Z5828,Z1862,Z1862⟩,⟨Z2662,Z7680,Z2662,Z2662⟩,Z3759⟩,⟨⟨Z1080,Z5425,Z1080,Z1080⟩,⟨(R u121 Z2125 121),(R Z6300 u80 80),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z2945 57),(R (R (R Z4177 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4964,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1487,Z5568,Z1487,Z1487⟩,⟨(R Z2320 u61 61),Z6874,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3339⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R Z5096 u84 84),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨Z1773,Z5691,Z1773,Z1773⟩,⟨(R Z2504 u80 80),(R (R Z7435 u31 31) u80 80),(R Z2504 u80 80),(R Z2504 u80 80)⟩,Z3591⟩,⟨⟨(R u65 Z847 65),Z5233,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u102 Z1905 102),(R (R Z5863 u56 56) u120 120),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2706,(R Z7741 u28 28),Z2706,Z2706⟩,Z3809⟩,⟨⟨(R u87 (R u71 Z1161 71) 87),Z5447,(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨(R (R Z2187 u74 74) u122 122),Z6436,(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,(R u62 (R u57 Z2970 57) 62),Z4345⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4986,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),Z5608,(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨(R u62 Z2367 62),Z7030,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3388⟩,⟨⟨Z609,(R Z5125 u84 84),Z609,Z609⟩,⟨Z1820,Z5768,Z1820,Z1820⟩,⟨Z2560,(R Z7484 u80 80),Z2560,Z2560⟩,Z3642⟩,⟨⟨Z926,Z5269,Z926,Z926⟩,⟨(R u102 Z1975 102),(R Z6068 u31 31),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R Z2741 u61 61),(R Z7781 u31 31),(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3862⟩,⟨⟨(R u87 Z1210 87),Z5479,(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨Z2235,Z6524,Z2235,Z2235⟩,(R u121 Z3059 121),(R (R Z4579 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z302 7),(R (R Z5018 u56 56) u120 120),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u65 Z1694 65),Z5627,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u63 Z2407 63),(R Z7197 u80 80),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3451⟩,⟨⟨Z656,(R Z5168 u84 84),Z656,Z656⟩,⟨Z1836,(R (R Z5799 u56 56) u120 120),Z1836,Z1836⟩,⟨Z2620,(R Z7593 u28 28),Z2620,Z2620⟩,Z3708⟩,⟨⟨Z1023,Z5290,Z1023,Z1023⟩,⟨(R (R Z2054 u38 38) u56 56),(R Z6200 u31 31),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u126 (R u102 Z2806 102) 126),Z7822,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩,Z3884⟩,⟨⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z5503 u56 56) u120 120),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2259,Z6604,Z2259,Z2259⟩,(R u126 (R u121 Z3155 121) 126),(R (R Z4709 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4934 u56 56) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1427,(R (R Z5548 u56 56) u120 120),Z1427,Z1427⟩,⟨(R u76 Z2286 76),(R Z6843 u28 28),(R u76 Z2286 76),(R u76 Z2286 76)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u1 Z398 1),(R (R Z5048 u56 56) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u102 Z1749 102),(R (R Z5669 u56 56) u120 120),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R Z2475 u64 64),(R (R Z7297 u28 28) u80 80),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3524⟩,⟨⟨Z774,Z5218,Z774,Z774⟩,⟨Z1866,Z5833,Z1866,Z1866⟩,⟨Z2666,(R Z7701 u31 31),Z2666,Z2666⟩,Z3764⟩,⟨⟨Z1098,Z5433,Z1098,Z1098⟩,⟨Z2141,(R Z6324 u80 80),Z2141,Z2141⟩,(R u121 Z2954 121),Z4203⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4970,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1498 u94 94),(R (R Z5574 u56 56) u120 120),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2339,(R Z6908 u31 31),Z2339,Z2339⟩,Z3353⟩,⟨⟨(R u76 Z523 76),(R Z5105 u84 84),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1791,Z5703,Z1791,Z1791⟩,⟨(R u57 Z2509 57),(R Z7443 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3596⟩,⟨⟨Z868,Z5239,Z868,Z868⟩,⟨(R u102 Z1954 102),Z5968,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7749 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3824⟩,⟨⟨(R u87 (R u71 Z1169 71) 87),Z5465,(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨Z2194,Z6464,Z2194,Z2194⟩,(R u57 Z3021 57),Z4399⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4993,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1637,Z5612,Z1637,Z1637⟩,⟨(R u126 (R u102 Z2382 102) 126),(R (R Z7058 u28 28) u74 74),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,Z3415⟩,⟨⟨Z632,(R Z5148 u84 84),Z632,Z632⟩,⟨Z1824,Z5775,Z1824,Z1824⟩,⟨Z2584,(R Z7513 u31 31),Z2584,Z2584⟩,Z3649⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5273,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u7 Z1986 7),(R Z6108 u74 74),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2761,(R Z7790 u31 31),Z2761,Z2761⟩,Z3868⟩,⟨⟨(R u57 Z1250 57),(R (R Z5485 u56 56) u120 120),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2239,(R (R Z6536 u28 28) u31 31),Z2239,Z2239⟩,(R (R Z3093 u28 28) u64 64),(R (R Z4611 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z310 7),(R (R Z5026 u56 56) u120 120),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u65 Z1701 65),Z5632,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u63 Z2415 63),(R Z7239 u31 31),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3458⟩,⟨⟨Z665,(R Z5174 u84 84),Z665,Z665⟩,⟨Z1846,Z5805,Z1846,Z1846⟩,⟨Z2637,(R Z7603 u31 31),Z2637,Z2637⟩,Z3722⟩,⟨⟨(R Z1047 u23 23),Z5296,(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z2083,(R Z6236 u80 80),Z2083,Z2083⟩,⟨(R u126 (R u102 Z2818 102) 126),Z7829,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,Z4067⟩,⟨⟨Z1341,Z5511,Z1341,Z1341⟩,⟨Z2270,Z6640,Z2270,Z2270⟩,(R u62 Z3191 62),(R Z4911 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4954,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R (R Z5556 u56 56) u120 120),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2295,(R Z6854 u31 31),Z2295,Z2295⟩,Z3320⟩,⟨⟨(R u65 Z428 65),(R Z5064 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1753,(R (R Z5677 u56 56) u120 120),Z1753,Z1753⟩,⟨Z2482,(R Z7366 u31 31),Z2482,Z2482⟩,Z3533⟩,⟨⟨Z811,Z5223,Z811,Z811⟩,⟨Z1871,(R (R Z5844 u56 56) u120 120),Z1871,Z1871⟩,⟨Z2675,Z7727,Z2675,Z2675⟩,Z3780⟩,⟨⟨Z1108,Z5437,Z1108,Z1108⟩,⟨Z2154,Z6404,Z2154,Z2154⟩,(R u121 Z2958 121),Z4227⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4975,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u62 Z1515 62),Z5582,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2346,(R Z6961 u28 28),Z2346,Z2346⟩,Z3373⟩,⟨⟨(R u76 Z581 76),(R Z5110 u84 84),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1805,Z5756,Z1805,Z1805⟩,⟨(R u121 Z2538 121),(R (R Z7456 u31 31) u80 80),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3616⟩,⟨⟨(R u90 Z899 90),(R (R Z5244 u56 56) u120 120),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u102 Z1963 102),(R Z5996 u31 31),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2722,(R Z7762 u28 28),Z2722,Z2722⟩,Z3835⟩,⟨⟨(R u87 (R u71 Z1175 71) 87),Z5469,(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨Z2210,Z6484,Z2210,Z2210⟩,(R u63 (R u57 Z3031 57) 63),Z4435⟩⟩,⟨⟨⟨Z268,(R (R Z4999 u56 56) u120 120),Z268,Z268⟩,⟨(R (R Z1656 u80 80) u94 94),Z5617,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R u126 Z2390 126),(R (R Z7139 u31 31) u74 74),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3424⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R (R Z5154 u56 56) u84 84) u120 120),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1828,(R (R Z5783 u56 56) u120 120),Z1828,Z1828⟩,⟨Z2599,(R Z7578 u28 28),Z2599,Z2599⟩,Z3665⟩,⟨⟨Z977,Z5278,Z977,Z977⟩,⟨(R u7 Z1993 7),(R (R Z6136 u31 31) u74 74),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2769,(R Z7794 u31 31),Z2769,Z2769⟩,Z3876⟩,⟨⟨(R u121 (R u90 Z1270 90) 121),Z5490,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2244,(R Z6576 u31 31),Z2244,Z2244⟩,Z3114,(R (R Z4639 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z5032,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1726,Z5638,Z1726,Z1726⟩,⟨(R (R Z2449 u79 79) u103 103),Z7246,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,Z3472⟩,⟨⟨(R (R (R Z701 u74 74) u80 80) u94 94),(R Z5183 u84 84),(R (R (R Z701 u74 74) u80 80) u94 94),(R (R (R Z701 u74 74) u80 80) u94 94)⟩,⟨Z1851,Z5817,Z1851,Z1851⟩,⟨Z2648,Z7641,Z2648,Z2648⟩,Z3735⟩,⟨⟨Z1056,(R (R Z5304 u56 56) u120 120),Z1056,Z1056⟩,⟨(R u57 Z2093 57),(R Z6256 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u63 Z2842 63),Z7844,(R u63 Z2842 63),(R u63 Z2842 63)⟩,(R (R Z4111 u56 56) u120 120)⟩,⟨⟨(R (R Z1364 u28 28) u31 31),Z5515,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2274,Z6660,Z2274,Z2274⟩,(R u126 Z3195 126),(R (R (R Z4918 u56 56) u84 84) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26669 ok26669)
