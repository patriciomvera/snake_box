import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s20977 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1008922871206674476) (lf 155653) (lf 155653)) (node (lf 15235063971) (lf 792718200033984520) (lf 15235063971) (lf 15235063971)) (lf 1695823) (lf 3277079)) (node (node (lf 42334217805837) (lf 837769591349788726) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040468655) (lf 7969903243938975268876) (lf 16040468655) (lf 16040468655)) (lf 53332287348821) (lf 123154631229484)) (node (node (lf 46731190509587) (lf 1008908577824047162) (lf 46731190509587) (lf 46731190509587)) (node (lf 9076653868811560468630) (lf 972878684917268506) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15504007331) (lf 9328951372)) (node (node (lf 18143888187405) (lf 981901274516242516) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115288670369) (lf 8781559999676346351658) (lf 106115288670369) (lf 106115288670369)) (lf 64877763379250) (lf 6863008536317934354460))) (node (node (node (lf 1335435) (lf 126451354222636) (lf 1335435) (lf 1335435)) (node (lf 10847144907794593103878) (lf 909820588183601160) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 14966972619) (lf 3309863)) (node (node (lf 1433745) (lf 9150449851752004452406) (lf 1433745) (lf 1433745)) (node (lf 105564995960976) (lf 972878684514615316) (lf 105564995960976) (lf 105564995960976)) (lf 51683154083914) (lf 1008905279020367883)) (node (node (lf 14295670933) (lf 954868681635692608) (lf 14295670933) (lf 14295670933)) (node (lf 2039993) (lf 909828290536620064) (lf 2039993) (lf 2039993)) (lf 61029808136231) (lf 1117009265149542484)) (node (node (lf 6375612447) (lf 123152013983830) (lf 6375612447) (lf 6375612447)) (node (lf 13624729795) (lf 909831590682116158) (lf 13624729795) (lf 13624729795)) (lf 7986798647) (lf 9150449837458353291292))) (node (node (node (lf 10000375941) (lf 864790091213045812) (lf 10000375941) (lf 10000375941)) (node (lf 12349472932) (lf 999907975236206600) (lf 12349472932) (lf 12349472932)) (lf 6107603027) (lf 3260743)) (node (node (lf 2214731785) (lf 100063075024950) (lf 2214731785) (lf 2214731785)) (node (lf 1482805) (lf 8191102048734865047574) (lf 1482805) (lf 1482805)) (lf 6510338135) (lf 981884783653765174)) (node (node (lf 12416458903) (lf 105560633278528) (lf 12416458903) (lf 12416458903)) (node (lf 35738356244535) (lf 7453367401470543560740) (lf 35738356244535) (lf 35738356244535)) (lf 66528037642343) (lf 119856096477274)) (node (node (lf 14966841503) (lf 1117012562409193562) (lf 14966841503) (lf 14966841503)) (node (lf 56630687948871) (lf 118759604682840) (lf 56630687948871) (lf 56630687948871)) (lf 16711876792) (lf 8486511165991677591580))) (node (node (node (lf 145136138895364) (lf 98963563397172) (lf 145136138895364) (lf 145136138895364)) (node (lf 26391299309580) (lf 7453223273088327909388) (lf 26391299309580) (lf 26391299309580)) (lf 117112149942421) (lf 810733704162213916)) (node (node (lf 5570207763) (lf 864793388137316410) (lf 5570207763) (lf 5570207763)) (node (lf 65425170161687) (lf 8781559988681230073878) (lf 65425170161687) (lf 65425170161687)) (lf 53332690018337) (lf 1035930178205564986)) (node (node (lf 85232590831888008332066826) (lf 123152013983820) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015911309471) (lf 8191264187117543702566) (lf 105015911309471) (lf 105015911309471)) (lf 16040911023) (lf 136348502524004)) (node (node (lf 12953329821) (lf 909804095508938760) (lf 12953329821) (lf 12953329821)) (node (lf 1663051) (lf 8191291228506517274698) (lf 1663051) (lf 1663051)) (lf 3260681) (lf 954863182198259756)))) (node (node (node (node (lf 548883) (lf 6711590956) (lf 548883) (lf 548883)) (node (lf 1351717) (lf 909811792090447880) (lf 1351717) (lf 1351717)) (lf 5302214727) (lf 3244315)) (node (node (lf 79174300680324) (lf 8264979114614571089974) (lf 79174300680324) (lf 79174300680324)) (node (lf 12819226791) (lf 8191327223218675843084) (lf 12819226791) (lf 12819226791)) (lf 15101272277) (lf 7516553227)) (node (node (lf 10182836931262867980292) (lf 102262098395194) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12953526455) (lf 8191210137324945391642) (lf 12953526455) (lf 12953526455)) (lf 55531981545509) (lf 136348770959436)) (node (node (lf 17594132365324) (lf 1008922872280514644) (lf 17594132365324) (lf 17594132365324)) (node (lf 869299194036617376) (lf 7453340386469849055280) (lf 869299194036617376) (lf 869299194036617376)) (lf 1859795) (lf 8264961085922410414108))) (node (node (node (lf 1597603) (lf 8043600170231632674868) (lf 1597603) (lf 1597603)) (node (lf 15503515811) (lf 108863999754248) (lf 15503515811) (lf 15503515811)) (lf 16040845519) (lf 3260715)) (node (node (lf 1695883) (lf 100063074943030) (lf 1695883) (lf 1695883)) (node (lf 3557187619) (lf 8191264177221939052564) (lf 3557187619) (lf 3557187619)) (lf 423388398255423514) (lf 98963563118599)) (node (node (lf 7822230220957683957892) (lf 1035933474257289280) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 32439015923739) (lf 8191246169420499304480) (lf 32439015923739) (lf 32439015923739)) (lf 131407143526567) (lf 123154631229526)) (node (node (lf 4228112407) (lf 126450683117654) (lf 4228112407) (lf 4228112407)) (node (lf 8338874188302428700867) (lf 999906881764573252) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 16577781943) (lf 954848889621086236))) (node (node (node (lf 13221666949) (lf 98963563315252) (lf 13221666949) (lf 13221666949)) (node (lf 90067113590792198824411146) (lf 114356189265928) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 14698586323) (lf 3293515)) (node (node (lf 5436088337) (lf 8486484158687564480566) (lf 5436088337) (lf 5436088337)) (node (lf 29140413874196) (lf 891813891356016662) (lf 29140413874196) (lf 29140413874196)) (lf 6376087631) (lf 100064618643510)) (node (node (lf 14564139157) (lf 1116998268758130752) (lf 14564139157) (lf 14564139157)) (node (lf 4362592287) (lf 7453277330577507614758) (lf 4362592287) (lf 4362592287)) (lf 1859787) (lf 123152013983755)) (node (node (lf 53328528777233) (lf 1035951066443448416) (lf 53328528777233) (lf 53328528777233)) (node (lf 13893165251) (lf 7453367415764194721854) (lf 13893165251) (lf 13893165251)) (lf 7919616062) (lf 85769423978524))) (node (node (node (lf 221195) (lf 9150566944242804670516) (lf 221195) (lf 221195)) (node (lf 3288719399) (lf 7453277316283856453644) (lf 3288719399) (lf 3288719399)) (lf 117112082825364) (lf 85771235803164)) (node (node (lf 10134659219) (lf 864793389747929146) (lf 10134659219) (lf 10134659219)) (node (lf 531454995955236886) (lf 7453205266386399789082) (lf 531454995955236886) (lf 531454995955236886)) (lf 53332622901280) (lf 105562176667712)) (node (node (lf 102814874558611) (lf 7517012044) (lf 102814874558611) (lf 102814874558611)) (node (lf 864796144299262110) (lf 8191327237512327004198) (lf 864796144299262110) (lf 864796144299262110)) (lf 62129856716849) (lf 1117019160754192486)) (node (node (lf 12953329809) (lf 999880487445102600) (lf 12953329809) (lf 12953329809)) (node (lf 99739700883462732043010058) (lf 1071978764487688286) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3244301) (lf 100062269456428)))) (node (node (node (node (lf 1138821) (lf 119853479051308) (lf 1138821) (lf 1138821)) (node (lf 55528894275589) (lf 855774093314916360) (lf 55528894275589) (lf 55528894275589)) (lf 7449731143) (lf 3211553)) (node (node (lf 253969) (lf 9150422830154240180278) (lf 253969) (lf 253969)) (node (lf 35737416605713) (lf 7453178241490100633620) (lf 35737416605713) (lf 35737416605713)) (lf 16711885013) (lf 98961147199499)) (node (node (lf 14295408787) (lf 1116994970223247418) (lf 14295408787) (lf 14295408787)) (node (lf 16711622839) (lf 909811794104107034) (lf 16711622839) (lf 16711622839)) (lf 55531914428452) (lf 1008922873824018516)) (node (node (lf 87971467575444) (lf 1117009263874310228) (lf 87971467575444) (lf 87971467575444)) (node (lf 5033730115) (lf 8191264192615101841456) (lf 5033730115) (lf 5033730115)) (lf 2023543) (lf 7084387479601361141788))) (node (node (node (lf 1409359877) (lf 9150404814656219037748) (lf 1409359877) (lf 1409359877)) (node (lf 127005875298467) (lf 891817184522125320) (lf 127005875298467) (lf 127005875298467)) (lf 62127843434573) (lf 3244337)) (node (node (lf 1433759) (lf 8265096208204882935862) (lf 1433759) (lf 1433759)) (node (lf 12550840499) (lf 7010456384819777716246) (lf 12550840499) (lf 12550840499)) (lf 122060489179290) (lf 1116991672695062580)) (node (node (lf 10256777044239291965446) (lf 981890278594658368) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 105015911276699) (lf 7453232293481722200100) (lf 105015911276699) (lf 105015911276699)) (lf 135805189808295) (lf 126453166162006)) (node (node (lf 10805829783) (lf 1117019159478976598) (lf 10805829783) (lf 10805829783)) (node (lf 55531042086981) (lf 108864000032838) (lf 55531042086981) (lf 55531042086981)) (lf 66528373178456) (lf 1008892084881113116))) (node (node (node (lf 319495) (lf 954862083760619572) (lf 319495) (lf 319495)) (node (lf 12550791339) (lf 7453160222693544607756) (lf 12550791339) (lf 12550791339)) (lf 14698569875) (lf 3285391)) (node (node (lf 14026940557) (lf 1008906379606097974) (lf 14026940557) (lf 14026940557)) (node (lf 101167217918100) (lf 7453340372176197894166) (lf 101167217918100) (lf 101167217918100)) (lf 123710025195679) (lf 100064618741814)) (node (node (lf 118759605059732) (lf 116555749425228) (lf 118759605059732) (lf 118759605059732)) (node (lf 4228309023) (lf 101166210678822) (lf 4228309023) (lf 4228309023)) (lf 7584211047) (lf 123152819290123)) (node (node (lf 10625756950164884652048) (lf 1117015860944175200) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14027382981) (lf 7674755366246876266558) (lf 14027382981) (lf 14027382981)) (lf 3195139) (lf 1116978477548830748))) (node (node (node (lf 1269899) (lf 9150593965840568942644) (lf 1269899) (lf 1269899)) (node (lf 4228243499) (lf 972878683977744396) (lf 4228243499) (lf 4228243499)) (lf 52232775720983) (lf 1116978478823964700)) (node (node (lf 10403111059) (lf 8265096210403906191418) (lf 10403111059) (lf 10403111059)) (node (lf 105015642841239) (lf 7453232287984164061210) (lf 105015642841239) (lf 105015642841239)) (lf 123709958062240) (lf 105559827677195)) (node (node (lf 6862900449933387776138) (lf 136347495825484) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 35738356162593) (lf 101166479114282) (lf 35738356162593) (lf 35738356162593)) (lf 62129789599792) (lf 981870486713892892)) (node (node (lf 8265006124671624773776) (lf 855766396733407240) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 14698504387) (lf 3244303) (lf 102260353220652)))) (node (node (node (node (lf 1204359) (lf 1117015860944044076) (lf 1204359) (lf 1204359)) (node (lf 98967120789636) (lf 855775192826560520) (lf 98967120789636) (lf 98967120789636)) (lf 14027448519) (lf 3162407)) (node (node (lf 81605370723245044590002182) (lf 8265006136212335362102) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11216124826914795126800) (lf 8191102047635353419796) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 2040025) (lf 98961818288139)) (node (node (lf 12147990677) (lf 8043735284817523802176) (lf 12147990677) (lf 12147990677)) (node (lf 1515701) (lf 7453232291282698944544) (lf 1515701) (lf 1515701)) (lf 57731273482279) (lf 116557293158484)) (node (node (lf 1302559) (lf 119853479051350) (lf 1302559) (lf 1302559)) (node (lf 13356277955) (lf 8191327243009885143088) (lf 13356277955) (lf 13356277955)) (lf 8121147447) (lf 9150422815860589019164))) (node (node (node (lf 2483134469) (lf 9150422829054728552500) (lf 2483134469) (lf 2483134469)) (node (lf 12416589989) (lf 1071961172301299720) (lf 12416589989) (lf 12416589989)) (lf 15101206673) (lf 3350935)) (node (node (lf 1187857) (lf 981884780365398070) (lf 1187857) (lf 1187857)) (node (lf 12282388643) (lf 7453205264187376533526) (lf 12282388643) (lf 12282388643)) (lf 53332690034775) (lf 954863185889493046)) (node (node (lf 819742003734659206) (lf 1008911876358930496) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 104466155389082) (lf 999900283352629284) (lf 104466155389082) (lf 104466155389082)) (lf 1108012517094375590) (lf 136348770959446)) (node (node (lf 12819095707) (lf 1008926170815397978) (lf 12819095707) (lf 12819095707)) (node (lf 1630279) (lf 999910180299456586) (lf 1630279) (lf 1630279)) (lf 16712122584) (lf 8265123215508996046876))) (node (node (node (lf 1630343) (lf 981883680853770292) (lf 1630343) (lf 1630343)) (node (lf 26941055131661) (lf 7453178237092054122508) (lf 26941055131661) (lf 26941055131661)) (lf 48384216547396) (lf 3219847)) (node (node (lf 936845490254913676) (lf 1116992771199893558) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 34638307680279) (lf 7453376400973216923670) (lf 34638307680279) (lf 34638307680279)) (lf 1008928926708908190) (lf 954865384644313146)) (node (node (lf 50031738724379) (lf 7516897356) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691405471) (lf 8191210143922015158310) (lf 106115691405471) (lf 106115691405471)) (lf 7449927759) (lf 126453166162020)) (node (node (lf 123705863954589) (lf 1117019159479058534) (lf 123705863954589) (lf 123705863954589)) (node (lf 13960265924) (lf 8191264204709729747014) (lf 13960265924) (lf 13960265924)) (lf 3318163) (lf 98962757812268))) (node (node (node (lf 24740957921293) (lf 1035926877858742324) (lf 24740957921293) (lf 24740957921293)) (node (lf 7449600047) (lf 7453340366678639755276) (lf 7449600047) (lf 7449600047)) (lf 4353854988144777773126) (lf 116553870049291)) (node (node (lf 14161240211) (lf 1116994970223034426) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925158) (lf 7010555466210603302938) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6913040483) (lf 1116998269764829248)) (node (node (lf 1286173) (lf 116555749441620) (lf 1286173) (lf 1286173)) (node (lf 4362469408) (lf 7674755355251759988778) (lf 4362469408) (lf 4362469408)) (lf 974899) (lf 8043591149838238384156)) (node (node (lf 6644129827) (lf 936831191234035720) (lf 6644129827) (lf 6644129827)) (lf 43985633099844) (lf 3195157) (lf 981890277923356716))))) (node (node (node (node (node (lf 286725) (lf 116554944118828) (lf 286725) (lf 286725)) (node (lf 11476983971) (lf 101165404733448) (lf 11476983971) (lf 11476983971)) (lf 5436465223) (lf 3293463)) (node (node (lf 80999653353768227677749252) (lf 7822257256844736544822) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11745452199) (lf 909804097522712588) (lf 11745452199) (lf 11745452199)) (lf 66526426882133) (lf 6711246859)) (node (node (lf 46732801122323) (lf 1008908578629353530) (lf 46732801122323) (lf 46732801122323)) (node (lf 106115288719541) (lf 999900282681540634) (lf 106115288719541) (lf 106115288719541)) (lf 1859779) (lf 126453166161996)) (node (node (lf 17594132414484) (lf 9150566961834990714964) (lf 17594132414484) (lf 17594132414484)) (node (lf 106115624272048) (lf 909828291610361904) (lf 106115624272048) (lf 106115624272048)) (lf 2023651) (lf 7084369465202851627036))) (node (node (node (lf 1597579) (lf 1117019159478976556) (lf 1597579) (lf 1597579)) (node (lf 88859811120685952352403462) (lf 999892582073188360) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 16040714443) (lf 3162411)) (node (node (lf 1695889) (lf 981884780365316150) (lf 1695889) (lf 1695889)) (node (lf 1466419) (lf 7453340371076686266388) (lf 1466419) (lf 1466419)) (lf 51683154083866) (lf 98965107015732)) (node (node (lf 99516339626117) (lf 9150539929242110165056) (lf 99516339626117) (lf 99516339626117)) (node (lf 1531963) (lf 7453340377673756033056) (lf 1531963) (lf 1531963)) (lf 4353927054535982596166) (lf 119855827861590)) (node (node (lf 2080595991) (lf 1035951066443415638) (lf 2080595991) (lf 2080595991)) (node (lf 14161600707) (lf 999903583229689918) (lf 14161600707) (lf 14161600707)) (lf 7986667575) (lf 85768618475548))) (node (node (node (lf 11074117765) (lf 864790092018352180) (lf 11074117765) (lf 11074117765)) (node (lf 1400875) (lf 936859778536783880) (lf 1400875) (lf 1400875)) (lf 6107619411) (lf 3293511)) (node (node (lf 3288473609) (lf 1116992771199778870) (lf 3288473609) (lf 3288473609)) (node (lf 29140480991253) (lf 7453250300183650320406) (lf 29140480991253) (lf 29140480991253)) (lf 6510338127) (lf 1008906381149601846)) (node (node (lf 14563942551) (lf 1116998268758032448) (lf 14563942551) (lf 14563942551)) (node (lf 4362592315) (lf 7453376408669798318116) (lf 4362592315) (lf 4362592315)) (lf 66528037642341) (lf 1117012562409111559)) (node (node (lf 1318945) (lf 1035947768579670106) (lf 1318945) (lf 1318945)) (node (lf 12027736546106338197510) (lf 122058139566174) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 7449862207) (lf 1008892085954936860))) (node (node (node (lf 145136608681990) (lf 1116991671688151092) (lf 145136608681990) (lf 145136608681990)) (node (lf 24741830492172) (lf 7453232280287582666764) (lf 24741830492172) (lf 24741830492172)) (lf 118761551708356) (lf 819740903416971292)) (node (node (lf 1812127763) (lf 7822284280641524072506) (lf 1812127763) (lf 1812127763)) (node (lf 65424633159703) (lf 936831192845123606) (lf 65424633159703) (lf 65424633159703)) (lf 53332689952801) (lf 102263910432826)) (node (node (lf 85232590957989897477251082) (lf 123152819290188) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 7084410014100092207262) (lf 909818391173873702) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 131407076245678) (lf 136348770959460)) (node (node (lf 15100813469) (lf 999876089398525960) (lf 15100813469) (lf 15100813469)) (node (lf 43435877294147) (lf 936859780147445834) (lf 43435877294147) (lf 43435877294147)) (lf 3293449) (lf 100061329932332)))) (node (node (node (node (lf 548899) (lf 7516897324) (lf 548899) (lf 548899)) (node (lf 55528894275619) (lf 999883785980035080) (lf 55528894275619) (lf 55528894275619)) (lf 6375989323) (lf 3277083)) (node (node (lf 85771571798154) (lf 837769592960401462) (lf 85771571798154) (lf 85771571798154)) (node (lf 16040452263) (lf 7453160227091591118868) (lf 16040452263) (lf 16040452263)) (lf 15101272277) (lf 9329049644)) (node (node (lf 10182981046450943836164) (lf 1116994970223149114) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12953526455) (lf 7674737332057157451802) (lf 12953526455) (lf 12953526455)) (lf 57731139018789) (lf 116557292945492)) (node (node (lf 88521223397525) (lf 9150593983432754987092) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115221553312) (lf 7453367408067613327408) (lf 106115221553312) (lf 106115221553312)) (lf 1859763) (lf 819740900799725596))) (node (node (node (lf 7158066364012550996100) (lf 8264961099116549947444) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12282355879) (lf 111063023042568) (lf 12282355879) (lf 12282355879)) (lf 8781650092566125297862) (lf 3309867)) (node (node (lf 1302663) (lf 1116992771199696950) (lf 1302663) (lf 1302663)) (node (lf 3557187603) (lf 909808495569223700) (lf 3557187603) (lf 3557187603)) (lf 122610245066907) (lf 98965107114036)) (node (node (lf 1237015) (lf 105560633163840) (lf 1237015) (lf 1237015)) (node (lf 34088820293674) (lf 8191264183819008819232) (lf 34088820293674) (lf 34088820293674)) (lf 135805726941383) (lf 9060515926)) (node (node (lf 6375596055) (lf 7517012054) (lf 6375596055) (lf 6375596055)) (node (lf 1613893) (lf 1071964475802632260) (lf 1613893) (lf 1613893)) (lf 136356019617974) (lf 954848890426392604))) (node (node (node (lf 13221798021) (lf 1116991671688069172) (lf 13221798021) (lf 13221798021)) (node (lf 10994466657705893576714) (lf 999917870841004040) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 14295916739) (lf 3342667)) (node (node (lf 5436219409) (lf 981884781841825846) (lf 5436219409) (lf 5436219409)) (node (lf 3557064724) (lf 909828289865531414) (lf 3557064724) (lf 3557064724)) (lf 6376054863) (lf 100062269456395)) (node (node (lf 14564139169) (lf 116554004594764) (lf 14564139169) (lf 14564139169)) (node (lf 34638576148511) (lf 891813892429758502) (lf 34638576148511) (lf 34638576148511)) (lf 1663147) (lf 123154631262304)) (node (node (lf 53330676293661) (lf 123152819322976) (lf 53330676293661) (lf 53330676293661)) (node (lf 15503777987) (lf 7453376422963449479230) (lf 15503777987) (lf 15503777987)) (lf 7382745150) (lf 1116978477548732444))) (node (node (node (lf 352267) (lf 1008905279289163828) (lf 352267) (lf 352267)) (node (lf 4228259887) (lf 855785093665898508) (lf 4228259887) (lf 4228259887)) (lf 118761551593620) (lf 85771235917852)) (node (node (lf 10403094675) (lf 8486367067296275890234) (lf 10403094675) (lf 10403094675)) (node (lf 105015777091751) (lf 828752501724708890) (lf 105015777091751) (lf 105015777091751)) (lf 53332622835744) (lf 981890277923356679)) (node (node (lf 120407060603027) (lf 136347495727180) (lf 120407060603027) (lf 120407060603027)) (node (lf 864796144030826654) (lf 7010555475006696325162) (lf 864796144030826654) (lf 864796144030826654)) (lf 62129454063665) (lf 136347495825415)) (node (node (lf 15100813457) (lf 693636807732150280) (lf 15100813457) (lf 15100813457)) (lf 12175256455500754599946) (lf 3293453) (lf 100063074762796)))) (node (node (node (node (lf 1204357) (lf 1035947767908483116) (lf 1204357) (lf 1204357)) (node (lf 10773348923200854310916) (lf 909817289648668680) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 7449862223) (lf 3244321)) (node (node (lf 385041) (lf 864791189114060854) (lf 385041) (lf 385041)) (node (lf 62126769446957) (lf 7453205263087864905748) (lf 62126769446957) (lf 62126769446957)) (lf 16711950553) (lf 954862086109429812)) (node (node (lf 99516339626131) (lf 105559827775552) (lf 99516339626131) (lf 99516339626131)) (node (lf 16711622839) (lf 8191291202118238208026) (lf 16711622839) (lf 16711622839)) (lf 57181383196708) (lf 1008922874092453972)) (node (node (lf 87971467575436) (lf 1035944470044786772) (lf 87971467575436) (lf 87971467575436)) (node (lf 5033746499) (lf 909823888732012592) (lf 5033746499) (lf 5033746499)) (lf 991351) (lf 8043618171436002656284))) (node (node (node (lf 2483101701) (lf 7084387492795500675124) (lf 2483101701) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 909831583300042760) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 62128917192783) (lf 3309873)) (node (node (lf 1695903) (lf 954863183272247350) (lf 1695903) (lf 1695903)) (node (lf 12148170915) (lf 7453178242589612261398) (lf 12148170915) (lf 12148170915)) (lf 120410617757850) (lf 1116991672963498036)) (node (node (lf 84023517546408279781031942) (lf 8486484164185122619456) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015911211163) (lf 828755800930730020) (lf 105015911211163) (lf 105015911211163)) (lf 1108016365720846534) (lf 9060614230)) (node (node (lf 12819112095) (lf 136347495825494) (lf 12819112095) (lf 12819112095)) (node (lf 14295802051) (lf 1071965575314260038) (lf 14295802051) (lf 14295802051)) (lf 8121139304) (lf 85768618557468))) (node (node (node (lf 581639) (lf 8486457135990288580660) (lf 581639) (lf 581639)) (node (lf 12550758563) (lf 7674521151578461880332) (lf 12550758563) (lf 12550758563)) (lf 981901281160872082) (lf 3309935)) (node (node (lf 11879587985) (lf 9150593966940080570422) (lf 11879587985) (lf 11879587985)) (node (lf 828761849185206420) (lf 7969849206241004863510) (lf 828761849185206420) (lf 828761849185206420)) (lf 123160269373646) (lf 100064887177270)) (node (node (lf 118759605141654) (lf 1117009263874179148) (lf 118759605141654) (lf 118759605141654)) (node (lf 96111964126363120197550110) (lf 1071957877524906022) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 62129856897103) (lf 123154631360608)) (node (node (lf 87046201075363972919820304) (lf 126451354222692) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14564335813) (lf 8191327250706466537534) (lf 14564335813) (lf 14564335813)) (lf 3227907) (lf 954862082686615596))) (node (node (node (lf 1400971) (lf 1035926877187637300) (lf 1400971) (lf 1400971)) (node (lf 7449468971) (lf 999900281742016524) (lf 7449468971) (lf 7449468971)) (lf 48934106488855) (lf 100064886702124)) (node (node (lf 12013723795) (lf 954865382295502906) (lf 12013723795) (lf 12013723795)) (node (lf 105015642742935) (lf 828755800259641370) (lf 105015642742935) (lf 105015642742935)) (lf 123709957996704) (lf 105562445217856)) (node (node (lf 8043492070650799079562) (lf 981901273039814740) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4362584112) (lf 7453340383171314171946) (lf 4362584112) (lf 4362584112)) (lf 62129386946608) (lf 85768618213404)) (node (node (lf 2617548835) (lf 882787994900283400) (lf 2617548835) (lf 2617548835)) (lf 981897982089117834) (lf 3260687) (lf 1008908577555300396)))) (node (node (node (node (lf 1335431) (lf 126450683117612) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 909818389160312840) (lf 1368103) (lf 1368103)) (lf 14966989007) (lf 3211559)) (node (node (lf 1187979) (lf 864791190724673590) (lf 1187979) (lf 1187979)) (node (lf 11216124835161333678096) (lf 7453250299084138692628) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 1794139) (lf 981883680853491723)) (node (node (lf 14295474325) (lf 8265096213702441074752) (lf 14295474325) (lf 14295474325)) (node (lf 16711622837) (lf 8191102054232423186464) (lf 16711622837) (lf 16711622837)) (lf 61029942616135) (lf 116555749425163)) (node (node (lf 2214846491) (lf 1035947767908483158) (lf 2214846491) (lf 2214846491)) (node (lf 13624713411) (lf 999895881279586352) (lf 13624713411) (lf 13624713411)) (lf 974951) (lf 8043645193033766928412))) (node (node (node (lf 4630618117) (lf 864790090273521716) (lf 4630618117) (lf 4630618117)) (node (lf 11812520100) (lf 909834881834975240) (lf 11812520100) (lf 11812520100)) (lf 123159329751184) (lf 3162439)) (node (node (lf 1140957193) (lf 1008906378532274230) (lf 1140957193) (lf 1140957193)) (node (lf 12282388627) (lf 8191075027137100775446) (lf 12282388627) (lf 12282388627)) (lf 53332690034767) (lf 100064618528822)) (node (node (lf 10805764245) (lf 1008911877164236864) (lf 10805764245) (lf 10805764245)) (node (lf 102816283967642) (lf 101166076461092) (lf 102816283967642) (lf 102816283967642)) (lf 1108016365720617126) (lf 1008926172627337306)) (node (node (lf 14966579355) (lf 9150593986731289870426) (lf 14966579355) (lf 14966579355)) (node (lf 47834057990211) (lf 111063023288394) (lf 47834057990211) (lf 47834057990211)) (lf 16712122552) (lf 981870488190664732))) (node (node (node (lf 1188959098322862084) (lf 1008905279020646452) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 24741897609229) (lf 828750301761896460) (lf 24741897609229) (lf 24741897609229)) (lf 48384216547348) (lf 100064886702087)) (node (node (lf 1204243) (lf 1035927977370370102) (lf 1204243) (lf 1204243)) (node (lf 30239992635415) (lf 7674737329858134196246) (lf 30239992635415) (lf 30239992635415)) (lf 123160269275294) (lf 102263641784378)) (node (node (lf 50031738740763) (lf 136347495612492) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691372719) (lf 7453376409769309945894) (lf 106115691372719) (lf 106115691372719)) (lf 7449927727) (lf 7517011979)) (node (node (lf 12953329823) (lf 675616911396012040) (lf 12953329823) (lf 12953329823)) (node (lf 14497136836) (lf 936857581124190278) (lf 14497136836) (lf 14497136836)) (lf 3178761) (lf 1116991671687872556))) (node (node (node (lf 42334217707533) (lf 9150620987438333214772) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879702699) (lf 7969849200743446724620) (lf 11879702699) (lf 11879702699)) (lf 4353854988144777773078) (lf 9328836652)) (node (node (lf 7748434236364146507923) (lf 981886980059775034) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 7453277323980437848090) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 6913024067) (lf 1116998270033264704)) (node (node (lf 18143888236565) (lf 1117009263874195540) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691389105) (lf 7969903260431649685546) (lf 106115691389105) (lf 106115691389105)) (lf 811091) (lf 810733701544968220)) (node (node (lf 11208532131) (lf 999881586956746760) (lf 11208532131) (lf 11208532131)) (lf 43985633099788) (lf 3227925) (lf 1008911876090232876))))) (node (node (node (node (node (lf 548869) (lf 116555749425196) (lf 548869) (lf 548869)) (node (lf 12013854883) (lf 855768595756695560) (lf 12013854883) (lf 12013854883)) (lf 6376005711) (lf 3162395)) (node (node (lf 81000833945388945089052676) (lf 837769592020877366) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819226795) (lf 8191291194421656813580) (lf 12819226795) (lf 12819226795)) (lf 66526963769431) (lf 9328951340)) (node (node (lf 46731190509573) (lf 9150593969139103825978) (lf 46731190509573) (lf 46731190509573)) (node (lf 12416639157) (lf 7453340374375221149722) (lf 12416639157) (lf 12416639157)) (lf 1859747) (lf 136348502523980)) (node (node (lf 17594132414476) (lf 1008922871475208276) (lf 17594132414476) (lf 17594132414476)) (node (lf 106115624272032) (lf 999900284157935664) (lf 106115624272032) (lf 106115624272032)) (lf 2023635) (lf 7822239228152575868956))) (node (node (node (lf 1335443) (lf 136347495825452) (lf 1335443) (lf 1335443)) (node (lf 11745419427) (lf 909823886718533640) (lf 11745419427) (lf 11745419427)) (lf 14966972615) (lf 3195179)) (node (node (lf 1302667) (lf 100062269636662) (lf 1302667) (lf 1302667)) (node (lf 3691421747) (lf 8191210134026410508308) (lf 3691421747) (lf 3691421747)) (lf 51683154018330) (lf 98962757812235)) (node (node (lf 117108525670533) (lf 981890277923536960) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638576115739) (lf 8191210140623480274976) (lf 34638576115739) (lf 34638576115739)) (lf 4353927054535982596134) (lf 119856096297046)) (node (node (lf 4228112411) (lf 123152819290198) (lf 4228112411) (lf 4228112411)) (node (lf 15235342531) (lf 104465953521726) (lf 15235342531) (lf 15235342531)) (lf 16712130791) (lf 85769423781916))) (node (node (node (lf 13221601413) (lf 9150449850652492824628) (lf 13221601413) (lf 13221601413)) (node (lf 32438747504683) (lf 999910174259494920) (lf 32438747504683) (lf 32438747504683)) (lf 5839151171) (lf 3244363)) (node (node (lf 5435957257) (lf 8265123229802647207990) (lf 5435957257) (lf 5435957257)) (node (lf 3557179428) (lf 7010555464011580047382) (lf 3557179428) (lf 3557179428)) (lf 52232909938767) (lf 1008906381418037302)) (node (node (lf 12416458901) (lf 1035933474928508992) (lf 12416458901) (lf 12416458901)) (node (lf 4362592311) (lf 8191264186018032074788) (lf 4362592311) (lf 4362592311)) (lf 1958091) (lf 1117012563684425818)) (node (node (lf 35736342749213) (lf 9150621008329054142554) (lf 35736342749213) (lf 35736342749213)) (node (lf 12027736550504854511622) (lf 1071978769453793374) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 7919747166) (lf 9150593952646429409308))) (node (node (node (lf 1138699) (lf 981883681524891700) (lf 1138699) (lf 1138699)) (node (lf 26391299260428) (lf 7453250294686092181516) (lf 26391299260428) (lf 26391299260428)) (lf 118761551708308) (lf 954848892238331932)) (node (node (lf 3422740499) (lf 8043645209526441345082) (lf 3422740499) (lf 3422740499)) (node (lf 531458844581576742) (lf 8191327228716233981974) (lf 531458844581576742) (lf 531458844581576742)) (lf 53332287299617) (lf 1116994971498381370)) (node (node (lf 85232590957989897410068490) (lf 1117015860944044108) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 864796144299327662) (lf 8781559997477323096102) (lf 864796144299327662) (lf 864796144299327662)) (lf 62129856913489) (lf 126453166243942)) (node (node (lf 123705863938193) (lf 747678904554258440) (lf 123705863938193) (lf 123705863938193)) (node (lf 50033081294923) (lf 972888577166475338) (lf 50033081294923) (lf 50033081294923)) (lf 3178765) (lf 981884780365135916)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136347495612460) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 29140078338053) (lf 909815090625380360) (lf 29140078338053) (lf 29140078338053)) (lf 7449731147) (lf 3293467)) (node (node (lf 85771370446980) (lf 8486340043499488362550) (lf 85771370446980) (lf 85771370446980)) (node (lf 16040583343) (lf 7674521155976508391444) (lf 16040583343) (lf 16040583343)) (lf 16711885013) (lf 136347495268359)) (node (node (lf 10537312403) (lf 1035930176393625658) (lf 10537312403) (lf 10537312403)) (node (lf 136902151184567) (lf 7674755346455666966554) (lf 136902151184567) (lf 136902151184567)) (lf 57181383442500) (lf 116557561380948)) (node (node (lf 88521223348365) (lf 1035944469373681748) (lf 88521223348365) (lf 88521223348365)) (node (lf 1597507) (lf 7453376415266868084784) (lf 1597507) (lf 1597507)) (lf 1728691) (lf 819740901605031964))) (node (node (node (lf 1089541) (lf 819754094939258932) (lf 1089541) (lf 1089541)) (node (lf 15503581351) (lf 122058139484168) (lf 15503581351) (lf 15503581351)) (lf 1712209) (lf 3178801)) (node (node (lf 1433735) (lf 954863182332723254) (lf 1433735) (lf 1433735)) (node (lf 3959873587) (lf 8781559987581718446100) (lf 3959873587) (lf 3959873587)) (lf 122060489244874) (lf 98963563118603)) (node (node (lf 10256632915856606773254) (lf 1116998268757917760) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34088820293658) (lf 8781559994178788212768) (lf 34088820293658) (lf 34088820293658)) (lf 135805726941351) (lf 9328951382)) (node (node (lf 6375858207) (lf 136347495727190) (lf 6375858207) (lf 6375858207)) (node (lf 46734412128323) (lf 972886383511928902) (lf 46734412128323) (lf 46734412128323)) (lf 2039929) (lf 9150539909450900865052))) (node (node (node (lf 73735) (lf 954862082821095476) (lf 73735) (lf 73735)) (node (lf 10994520702001000833034) (lf 7453151215494289850380) (lf 10994520702001000833034) (lf 10994520702001000833034)) (lf 14295916691) (lf 3318163)) (node (node (lf 10805715085) (lf 9150566945342316298294) (lf 10805715085) (lf 10805715085)) (node (lf 99517816152213) (lf 972878684648833046) (lf 99517816152213) (lf 99517816152213)) (lf 6376054815) (lf 100064887078966)) (node (node (lf 101165808402580) (lf 1008922871206674508) (lf 101165808402580) (lf 101165808402580)) (node (lf 4228341815) (lf 909828290939273254) (lf 4228341815) (lf 4228341815)) (lf 130857051963562) (lf 1035951068658057312)) (node (node (lf 53330676293649) (lf 1117015860944076896) (lf 53330676293649) (lf 53330676293649)) (node (lf 15503843527) (lf 7969885257028256448574) (lf 15503843527) (lf 15503843527)) (lf 3162371) (lf 1035913683719208988))) (node (node (node (lf 614411) (lf 8486511179185817124916) (lf 614411) (lf 614411)) (node (lf 7449485359) (lf 882806691430170636) (lf 7449485359) (lf 7449485359)) (lf 48934106587159) (lf 85771236016156)) (node (node (lf 12013707411) (lf 9150449853951027707962) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091735) (lf 7453223280784909303834) (lf 105015777091735) (lf 105015777091735)) (lf 123710025113761) (lf 1008911878707740736)) (node (node (lf 120409073885339) (lf 126451354222668) (lf 120409073885339) (lf 120409073885339)) (node (lf 860289795624386718) (lf 7453277332776530870314) (lf 860289795624386718) (lf 860289795624386718)) (lf 62129789796432) (lf 136348502524016)) (node (node (lf 15101075617) (lf 747680004065902600) (lf 15101075617) (lf 15101075617)) (lf 13893198019) (lf 3162383) (lf 1116992771199516716)))) (node (node (node (node (lf 1597573) (lf 1117012562409111596) (lf 1597573) (lf 1597573)) (node (lf 12148056227) (lf 999889283538255880) (lf 12148056227) (lf 12148056227)) (lf 4058707078566841499718) (lf 3277089)) (node (node (lf 385055) (lf 7822284278442500816950) (lf 385055) (lf 385055)) (node (lf 62126769446929) (lf 7453223277486374420500) (lf 62126769446929) (lf 62126769446929)) (lf 1843417) (lf 954862082686615563)) (node (node (lf 117108525670547) (lf 1116998268757835840) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953526453) (lf 828752502127362080) (lf 12953526453) (lf 12953526453)) (lf 1892455) (lf 116557293060180)) (node (node (lf 86321998758028) (lf 9150621005030519259220) (lf 86321998758028) (lf 86321998758028)) (node (lf 6644359235) (lf 8781560002974881234992) (lf 6644359235) (lf 6644359235)) (lf 8121147495) (lf 8264979100320919928860))) (node (node (node (lf 4630585349) (lf 8043618184630142189620) (lf 4630585349) (lf 4630585349)) (node (lf 11879637157) (lf 972881979022753800) (lf 11879637157) (lf 11879637157)) (lf 62128917192781) (lf 3162431)) (node (node (lf 1695919) (lf 954863184077553718) (lf 1695919) (lf 1695919)) (node (lf 12148170899) (lf 7674539171474529533974) (lf 12148170899) (lf 12148170899)) (lf 999919527894007962) (lf 837769595577647158)) (node (node (lf 12282159251) (lf 981890279399964736) (lf 12282159251) (lf 12282159251)) (node (lf 104466155454634) (lf 7453250307880231714852) (lf 104466155454634) (lf 104466155454634)) (lf 1108016365720846502) (lf 9329049686)) (node (node (lf 14966595743) (lf 1008926170010091610) (lf 14966595743) (lf 14966595743)) (node (lf 14295801989) (lf 936859785516154954) (lf 14295801989) (lf 14295801989)) (lf 8121139288) (lf 85769423863836))) (node (node (node (lf 1237127) (lf 954862084565925940) (lf 1237127) (lf 1237127)) (node (lf 837765199679471754) (lf 6272586616372495335436) (lf 837765199679471754) (lf 837765199679471754)) (lf 48933972369477) (lf 3252619)) (node (node (lf 14027071633) (lf 1035927976699265078) (lf 14027071633) (lf 14027071633)) (node (lf 101167217803412) (lf 8191210135125922136086) (lf 101167217803412) (lf 101167217803412)) (lf 1008928926708908190) (lf 1116992772206690358)) (node (node (lf 118759605141652) (lf 123151745466444) (lf 118759605141652) (lf 118759605141652)) (node (lf 106115691405495) (lf 7453340380972290916390) (lf 106115691405495) (lf 106115691405495)) (lf 7584211023) (lf 1117015861950873696)) (node (node (lf 10625756967207516225552) (lf 1117019159478976612) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 118761216065732) (lf 972881980096708670) (lf 118761216065732) (lf 118761216065732)) (lf 3260675) (lf 981883680853491756))) (node (node (node (lf 1663115) (lf 98963563511860) (lf 1663115) (lf 1663115)) (node (lf 4228243495) (lf 101164465848332) (lf 4228243495) (lf 4228243495)) (lf 52232641470487) (lf 105557411594251)) (node (node (lf 14161207443) (lf 9150539925943575281722) (lf 14161207443) (lf 14161207443)) (node (lf 135802505322647) (lf 7453250302382673575962) (lf 135802505322647) (lf 135802505322647)) (lf 1013431976446263456) (lf 105562176880704)) (node (node (lf 8043618171440365453450) (lf 1008922871206690900) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4362584096) (lf 7453367404769078444074) (lf 4362584096) (lf 4362584096)) (lf 974947) (lf 85769423519772)) (node (node (lf 2885984291) (lf 891795194289242120) (lf 2885984291) (lf 2885984291)) (lf 44535388921869) (lf 3293455) (lf 1116994970222805036)))) (node (node (node (node (lf 1597575) (lf 7517012012) (lf 1597575) (lf 1597575)) (node (lf 56628540203047) (lf 1071947978161569800) (lf 56628540203047) (lf 56628540203047)) (lf 16040730831) (lf 3227943)) (node (node (lf 1187975) (lf 8486367065097252634678) (lf 1187975) (lf 1187975)) (node (lf 12953460911) (lf 7453277320681902964756) (lf 12953460911) (lf 12953460911)) (lf 52232909905947) (lf 1008905279020367879)) (node (node (lf 12147925125) (lf 954868680830386240) (lf 12147925125) (lf 12147925125)) (node (lf 1581241) (lf 7453250305681208459296) (lf 1581241) (lf 1581241)) (lf 61029942616103) (lf 116557561593940)) (node (node (lf 2214846487) (lf 119854284357718) (lf 2214846487) (lf 2214846487)) (node (lf 14161584323) (lf 882809992917844030) (lf 14161584323) (lf 14161584323)) (lf 974935) (lf 8265006121918684200988))) (node (node (node (lf 2483200005) (lf 8043645206227906461748) (lf 2483200005) (lf 2483200005)) (node (lf 12349391012) (lf 909835981346619400) (lf 12349391012) (lf 12349391012)) (lf 1728595) (lf 3211591)) (node (node (lf 2214731789) (lf 100062269718582) (lf 2214731789) (lf 2214731789)) (node (lf 12550824099) (lf 7453223278585886048278) (lf 12550824099) (lf 12550824099)) (lf 6510338139) (lf 100064886964278)) (node (node (lf 12416376981) (lf 9150593972437638709312) (lf 12416376981) (lf 12416376981)) (node (lf 855786745484361882) (lf 7453340379872779288612) (lf 855786745484361882) (lf 855786745484361882)) (lf 62129454243941) (lf 119856096378970)) (node (node (lf 12819095703) (lf 1035947767908565082) (lf 12819095703) (lf 12819095703)) (node (lf 56630151012419) (lf 999913478834339920) (lf 56630151012419) (lf 56630151012419)) (lf 136905708208312) (lf 9150566931048665137180))) (node (node (node (lf 1188959098322862084) (lf 98962758090804) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 26941055082509) (lf 7453205258689818394636) (lf 26941055082509) (lf 26941055082509)) (lf 46734747664404) (lf 136348770959367)) (node (node (lf 1543675923) (lf 9150620988537844842550) (lf 1543675923) (lf 1543675923)) (node (lf 34638307581975) (lf 7674755344256643710998) (lf 34638307581975) (lf 34638307581975)) (lf 122610177917086) (lf 1008908580172857402)) (node (node (lf 50031738707987) (lf 119853479051340) (lf 50031738707987) (lf 50031738707987)) (node (lf 106115691372703) (lf 7674755353052736733222) (lf 106115691372703) (lf 106115691372703)) (lf 13503521126143398363182) (lf 9329049700)) (node (node (lf 15100813471) (lf 693631310173929480) (lf 15100813471) (lf 15100813471)) (node (lf 14497218758) (lf 8191327255104513048646) (lf 14497218758) (lf 14497218758)) (lf 3211529) (lf 837769590141796396))) (node (node (node (lf 42333143932933) (lf 1116991671688364084) (lf 42333143932933) (lf 42333143932933)) (node (lf 11879702695) (lf 8191210129628363997196) (lf 11879702695) (lf 11879702695)) (lf 4353854987594686316566) (lf 119852807585803)) (node (node (lf 1220629) (lf 981886980865081402) (lf 1220629) (lf 1220629)) (node (lf 9076626847213796245654) (lf 855785094605422618) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1892579) (lf 123154631229516)) (node (node (lf 18143888236557) (lf 8265123246295321624660) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691389089) (lf 8191264189316566958122) (lf 106115691389089) (lf 106115691389089)) (lf 811059) (lf 810733702350274588)) (node (node (lf 11476967587) (lf 747682203089190920) (lf 11476967587) (lf 11476967587)) (lf 42336164282380) (lf 3162391) (lf 1116998268757737516))))) (node (node (node (node (node (lf 286739) (lf 1117009263874179116) (lf 286739) (lf 286739)) (node (lf 8338730055520019054755) (lf 891797393312530440) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 7449747535) (lf 3195163)) (node (node (lf 702640716170477700) (lf 8043618185729653817398) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16040452267) (lf 936825695286984716) (lf 16040452267) (lf 16040452267)) (lf 66526963769429) (lf 126453166161964)) (node (node (lf 46732801187861) (lf 1035930175722520634) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416639157) (lf 7969849208440028119066) (lf 12416639157) (lf 12416639157)) (lf 57731139264549) (lf 136347495530507)) (node (node (lf 15944663597068) (lf 8486511196778003169364) (lf 15944663597068) (lf 15944663597068)) (node (lf 106115624206496) (lf 7305766433879904206896) (lf 106115624206496) (lf 106115624206496)) (lf 2023603) (lf 8043600157037493141532))) (node (node (node (lf 1597587) (lf 7084369478396991160372) (lf 1597587) (lf 1597587)) (node (lf 12282290339) (lf 104465953177608) (lf 12282290339) (lf 12282290339)) (lf 16040714439) (lf 3244331)) (node (node (lf 1433739) (lf 1035927976699068470) (lf 1433739) (lf 1433739)) (node (lf 3959857203) (lf 7674755343157132083220) (lf 3959857203) (lf 3959857203)) (lf 50033282596890) (lf 98965375451188)) (node (node (lf 117110136348821) (lf 105559827857472) (lf 117110136348821) (lf 117110136348821)) (node (lf 34638576050203) (lf 7453376406470775062560) (lf 34638576050203) (lf 34638576050203)) (lf 131407143526599) (lf 123154362794070)) (node (node (lf 6375596059) (lf 1117015860944044118) (lf 6375596059) (lf 6375596059)) (node (lf 14161633475) (lf 936856486981271620) (lf 14161633475) (lf 14161633475)) (lf 16712130743) (lf 1116978477548535836))) (node (node (node (lf 11074183301) (lf 98962758008884) (lf 11074183301) (lf 11074183301)) (node (lf 32438613270563) (lf 1071967769371164680) (lf 32438613270563) (lf 32438613270563)) (lf 6107586627) (lf 3260747)) (node (node (lf 3288604689) (lf 981884781036519478) (lf 3288604689) (lf 3288604689)) (node (lf 3557179412) (lf 7453277321781414592534) (lf 3557179412) (lf 3557179412)) (lf 6376087639) (lf 100062269456391)) (node (node (lf 14563942549) (lf 9150620994035402981440) (lf 14563942549) (lf 14563942549)) (node (lf 4362592303) (lf 7453250308979743342630) (lf 4362592303) (lf 4362592303)) (lf 1958059) (lf 123154362826848)) (node (node (lf 35736342732817) (lf 1117012562409291866) (lf 35736342732817) (lf 35736342732817)) (node (lf 98531217821735768159698950) (lf 130854232637544) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 7919747134) (lf 1035913683048103964))) (node (node (node (lf 106507) (lf 981883682330198068) (lf 106507) (lf 106507)) (node (lf 3288719403) (lf 7010555458514021908492) (lf 3288719403) (lf 3288719403)) (lf 972894631594852500) (lf 85770967367708)) (node (node (lf 5570256915) (lf 8265006138411358617658) (lf 5570256915) (lf 5570256915)) (node (lf 531458844581576726) (lf 828750302701420570) (lf 531458844581576726) (lf 531458844581576726)) (lf 53332622901328) (lf 105558888153095)) (node (node (lf 102815008792731) (lf 126450683117644) (lf 102815008792731) (lf 102815008792731)) (node (lf 864796144299327646) (lf 936839988938145830) (lf 864796144299327646) (lf 864796144299327646)) (lf 62129856913457) (lf 1117019160485757030)) (node (node (lf 123708011454621) (lf 909808493555515400) (lf 123708011454621) (lf 123708011454621)) (node (lf 50032947060803) (lf 999913473465630800) (lf 50032947060803) (lf 50032947060803)) (lf 3195149) (lf 1008906378532012076)))) (node (node (node (node (lf 1106053) (lf 1008926169741606956) (lf 1106053) (lf 1106053)) (node (lf 55528894341157) (lf 999887084514967560) (lf 55528894341157) (lf 55528894341157)) (lf 6375989319) (lf 3178785)) (node (node (lf 139275) (lf 837769593765707830) (lf 139275) (lf 139275)) (node (lf 1450033) (lf 828747003763834900) (lf 1450033) (lf 1450033)) (lf 1777877) (lf 136348770959404)) (node (node (lf 12147925139) (lf 9150620990736868098106) (lf 12147925139) (lf 12147925139)) (node (lf 1515703) (lf 7969903251635556663322) (lf 1515703) (lf 1515703)) (lf 57181383442468) (lf 981901273039798279)) (node (node (lf 720662262378037388) (lf 116555749556308) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4765294659) (lf 7674755358550294872112) (lf 4765294659) (lf 4765294659)) (lf 135255098540210) (lf 9150404801462079504412))) (node (node (node (lf 872488965) (lf 819754095744565300) (lf 872488965) (lf 872488965)) (node (lf 15503646887) (lf 12348882952) (lf 15503646887) (lf 15503646887)) (lf 53331750412365) (lf 3211569)) (node (node (lf 1695879) (lf 8043735279319965663286) (lf 1695879) (lf 1695879)) (node (lf 12282405043) (lf 828747003898052630) (lf 12282405043) (lf 12282405043)) (lf 122060489244826) (lf 98965375549492)) (node (node (lf 10256777031044682629126) (lf 8265123235300205346880) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 32438948806682) (lf 8191327234213792120864) (lf 32438948806682) (lf 32438948806682)) (lf 131407143297191) (lf 126452897726550)) (node (node (lf 10805829787) (lf 126451354222678) (lf 10805829787) (lf 10805829787)) (node (lf 55531042021443) (lf 999907981276201030) (lf 55531042021443) (lf 55531042021443)) (lf 66528440295513) (lf 981870486714236956))) (node (node (node (lf 188423) (lf 8265096207105371308084) (lf 188423) (lf 188423)) (node (lf 10994520702000933650442) (lf 5682272791614206427148) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 14698569923) (lf 3162479)) (node (node (lf 11879456909) (lf 1008906378800791606) (lf 11879456909) (lf 11879456909)) (node (lf 101167217918116) (lf 999900282413105174) (lf 101167217918116) (lf 101167217918116)) (lf 123710025195727) (lf 1035927979182309430)) (node (node (lf 118757994446996) (lf 116554944118860) (lf 118757994446996) (lf 118757994446996)) (node (lf 4228341791) (lf 999900283486847014) (lf 4228341791) (lf 4228341791)) (lf 1957999) (lf 123152819290119)) (node (node (lf 10625612834976808796176) (lf 1035951067114553440) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1035941177349128326) (lf 8191246185913173721150) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 3187075) (lf 9150620974244193681436))) (node (node (node (lf 1155211) (lf 1008905280094470196) (lf 1155211) (lf 1155211)) (node (lf 3154468903) (lf 909828289194442764) (lf 3154468903) (lf 3154468903)) (lf 52232775721031) (lf 1116978478555529244)) (node (node (lf 14161191059) (lf 1116994970222952506) (lf 14161191059) (lf 14161191059)) (node (lf 105015642841255) (lf 828753601236353050) (lf 105015642841255) (lf 105015642841255)) (lf 123709958062288) (lf 105562176782400)) (node (node (lf 120409073901723) (lf 1117019159478976588) (lf 120409073901723) (lf 120409073901723)) (node (lf 1581121) (lf 909828291207708714) (lf 1581121) (lf 1581121)) (lf 62129789796400) (lf 136348770959472)) (node (node (lf 123708011454609) (lf 765694402843820040) (lf 123708011454609) (lf 123708011454609)) (lf 14698537163) (lf 3211535) (lf 864793387331960876)))) (node (node (node (node (lf 1138823) (lf 123152013983788) (lf 1138823) (lf 1138823)) (node (lf 12148056197) (lf 765703198936973320) (lf 12148056197) (lf 12148056197)) (lf 14027448523) (lf 3227941)) (node (node (lf 647199) (lf 8043645207327418089526) (lf 647199) (lf 647199)) (node (lf 11215908654132681342992) (lf 7453232284685629177876) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 16711950553) (lf 98965106901044)) (node (node (lf 10537312389) (lf 954868679890862144) (lf 10537312389) (lf 10537312389)) (node (lf 12953526453) (lf 7453223284083444187168) (lf 12953526453) (lf 12953526453)) (lf 61029942616163) (lf 116557561495636)) (node (node (lf 87971467526284) (lf 1117009263874408532) (lf 87971467526284) (lf 87971467526284)) (node (lf 3615931174303144902723) (lf 8191291214212866113584) (lf 3615931174303144902723) (lf 3615931174303144902723)) (lf 8121147479) (lf 837755299309240348))) (node (node (node (lf 1409392645) (lf 8264979113515059462196) (lf 1409392645) (lf 1409392645)) (node (lf 12416589991) (lf 999903577189629960) (lf 12416589991) (lf 12416589991)) (lf 15101206735) (lf 3244351)) (node (node (lf 7600842271574581133446) (lf 9150539923744552026166) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12550856883) (lf 8191048005539336503318) (lf 12550856883) (lf 12550856883)) (lf 1826911) (lf 100064886882358)) (node (node (lf 12282224791) (lf 9150566950839874437184) (lf 12282224791) (lf 12282224791)) (node (lf 104466155454618) (lf 909828290805055524) (lf 104466155454618) (lf 104466155454618)) (lf 1071983720075411622) (lf 136348502523990)) (node (node (lf 10671579287) (lf 8486511200076538052698) (lf 10671579287) (lf 10671579287)) (node (lf 116561454579844) (lf 972888582535184458) (lf 116561454579844) (lf 116561454579844)) (lf 8121024600) (lf 1116978477548617756))) (node (node (node (lf 1368199) (lf 9150539922645040398388) (lf 1368199) (lf 1368199)) (node (lf 26941055131685) (lf 828747003226963980) (lf 26941055131685) (lf 26941055131685)) (lf 48933972369429) (lf 3187075)) (node (node (lf 14027202705) (lf 100063075139638) (lf 14027202705) (lf 14027202705)) (node (lf 1499191) (lf 7453367393773962166294) (lf 1499191) (lf 1499191)) (lf 123160269373598) (lf 1116992772475125814)) (node (node (lf 1269787) (lf 6711590988) (lf 1269787) (lf 1269787)) (node (lf 106115691405487) (lf 7969849215037097885734) (lf 106115691405487) (lf 106115691405487)) (lf 7584210991) (lf 1117015862219309152)) (node (node (lf 10805829789) (lf 136347495825508) (lf 10805829789) (lf 10805829789)) (node (lf 118761216065732) (lf 7674755370644922777670) (lf 118761216065732) (lf 118761216065732)) (lf 3293443) (lf 1008905279020367916))) (node (node (node (lf 1155085) (lf 1116991671688265780) (lf 1155085) (lf 1155085)) (node (lf 7449468967) (lf 7231979437793722482700) (lf 7449468967) (lf 7449468967)) (lf 52232641372183) (lf 5100634123)) (node (node (lf 12013756563) (lf 102261292974138) (lf 12013756563) (lf 12013756563)) (node (lf 7010591510958326464662) (lf 828759098794573850) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 123709555343520) (lf 105562445316160)) (node (node (lf 8043618172539877081226) (lf 116554944135252) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738289045536) (lf 7453376411968333201450) (lf 35738289045536) (lf 35738289045536)) (lf 974931) (lf 1116978477548273692)) (node (node (lf 2886000675) (lf 909809593067159560) (lf 2886000675) (lf 2886000675)) (lf 42336231399437) (lf 3326223) (lf 105558888153132)))) (node (node (node (node (lf 1204363) (lf 136347495727148) (lf 1204363) (lf 1204363)) (node (lf 10846928735012479320070) (lf 891806189405683720) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 13893198023) (lf 3260711)) (node (node (lf 1302673) (lf 864791191529979958) (lf 1302673) (lf 1302673)) (node (lf 12953460881) (lf 909828289731313684) (lf 12953460881) (lf 12953460881)) (lf 52232909840411) (lf 1008905281637974068)) (node (node (lf 14295408773) (lf 8486457142587358347328) (lf 14295408773) (lf 14295408773)) (node (lf 16711688377) (lf 7453277327278972731424) (lf 16711688377) (lf 16711688377)) (lf 57731273252903) (lf 1117009264881107028)) (node (node (lf 4228128799) (lf 1117012562409111638) (lf 4228128799) (lf 4228128799)) (node (lf 15235326147) (lf 891817192172601406) (lf 15235326147) (lf 15235326147)) (lf 974903) (lf 864776897073512476))) (node (node (node (lf 4630683653) (lf 8265006135112823734324) (lf 4630683653) (lf 4630683653)) (node (lf 12349472934) (lf 936857579513495560) (lf 12349472934) (lf 12349472934)) (lf 5839167571) (lf 3227975)) (node (node (lf 3288473613) (lf 1035927976699150390) (lf 3288473613) (lf 3288473613)) (node (lf 12550824083) (lf 7453232285785140805654) (lf 12550824083) (lf 12550824083)) (lf 53332690001999) (lf 981884780365135879)) (node (node (lf 14563860629) (lf 1035933474257403968) (lf 14563860629) (lf 14563860629)) (node (lf 1564735) (lf 7969849213937586257956) (lf 1564735) (lf 1564735)) (lf 66527500755045) (lf 1035947770391609434)) (node (node (lf 14966579351) (lf 119854284439642) (lf 14966579351) (lf 14966579351)) (node (lf 56630687883331) (lf 999917876880851032) (lf 56630687883331) (lf 56630687883331)) (lf 136905708208312) (lf 1008892085149630492))) (node (node (node (lf 1188959098322862084) (lf 1035926877187522612) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 26391299309604) (lf 828752500785184780) (lf 26391299309604) (lf 26391299309604)) (lf 48384216432660) (lf 136348502523915)) (node (node (lf 1812111379) (lf 1116992771199991862) (lf 1812111379) (lf 1812111379)) (node (lf 65425170161703) (lf 8191264178321450680342) (lf 65425170161703) (lf 65425170161703)) (lf 1843297) (lf 102263910334522)) (node (node (lf 85231410240267290920763402) (lf 1117012562409111628) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911309487) (lf 7969903258232626429990) (lf 105015911309487) (lf 105015911309487)) (lf 16040911055) (lf 136347495727111)) (node (node (lf 10805813393) (lf 747674506507681800) (lf 10805813393) (lf 10805813393)) (node (lf 14497218756) (lf 7969930299621600002122) (lf 14497218756) (lf 14497218756)) (lf 3227913) (lf 864791188308672556))) (node (node (node (lf 42334217674757) (lf 7084387493895012302902) (lf 42334217674757) (lf 42334217674757)) (node (lf 12819243183) (lf 7453376395475658784780) (lf 12819243183) (lf 12819243183)) (lf 1777753) (lf 123151745122315)) (node (node (lf 29139004465171) (lf 9150566947541339553850) (lf 29139004465171) (lf 29139004465171)) (node (lf 9076653869361651826838) (lf 909828290133966874) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15504007363) (lf 6711509003)) (node (node (lf 15944730714125) (lf 981901273710936148) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691323553) (lf 909820590197129258) (lf 106115691323553) (lf 106115691323553)) (lf 679987) (lf 9150395794262824747036)) (node (node (lf 12013838499) (lf 765696601867108360) (lf 12013838499) (lf 12013838499)) (lf 43985633050636) (lf 3227927) (lf 136347495530540))))))
set_option maxRecDepth 524288 in
private def p20977 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b5c5f6812e95af030c026826b0c15187e035806f049e07d46398b308c17189c31286550cb217fc2f78d01025d074e061804d064e01ac13586090c16195432885df0c52074a30dc1a501860134193826b197217f432b85db009a01ac633864d0c56074e66f824e80bf088c037805104ea186c32582dd15662b1c4fb8ac300d20694061832703ee093c31386250c56195432c864d0bbe18742f786110c5e183411080990a2a100430f849b00be2b7c56b8ab906e2331414b855504ae2b8455e856300860284058808709b205e40e94ad78186051463e8a8a80bf030c04c8cf1081e2b7456c83d100be2b5a30fc0c300d2187c0b2461b84ea186c5048afb1566030c0d486208c3709d402880691a0a069413a8cd116d9088e64e82230c96186c5a48b4714362bc4531826b00d60c9c061802f04b20934315864d0bd6020c0be817f1632333e0a28a968c370b746678ab28447327430d8c9d00d206941118b49168e286c55f8a6304d60c9c0268259049a189c32a85ff1971088e0d2806900a209d46818a2516da2b1c534832703ee038c05d802f049e189c31286550cb2174c30e85ef001a088c04c8d0b871a0ef428a84011a132e34683c059079d340e13a805100d2340c682c32703ee093c31386550c3a30fa681c275034a33466688ac29a03131404c4c9d96aa2e245828b73146629e4028826900d207dc061802f04b23274125461b95e22bec52c8af500a209d403382590c3533fe658824e99a333445104cb19962182a667c06900a209d416e8ac713ee2b0c52880c3064e07dc017824f193b3274313463784ea01440d28ccf187e187432a86368c972d3416e8aca8c7318e43254cfd8cae181267dc6550cb2185c30e862f0426088429e829899f303740964cf7836202da644cc89049d33d62ce85c6853702642b4829a99e701441104cf18196101404c45f38be60262660c051198133be24a84f699db035c20c80b68f23035c20d80b68f031e041a2879099d70a7405b4ce98c76176a673cc510c793396026805a99c7176c6664ce184de30fa631c09918c604ba640c0631902075266fc00300b5337620d84dc99b70b743104cd9849e001c0af45a38b46160266bcc7f0c4d17de2fb809899ab01340974cd38682073a316c5ed01310a6e316829a988331041104c4985ba3122668c0c30c4133260268cc8999f0c9c1a94ccd809a018a665c4df09a53326019805a998f03041348620998b0dc414d4c4984ea18860268c670c9a188410f800700063122633c04d0bc6180c6334cc382f20742660c0e3034601ac19382dd02be32e4626cc650c1117460068099189a174265fc64d0c5532f62f78098989f0c9c04c8c4f02bd32ee64081ce80bb013405d808300ba31fc2f44cb981c604b2124c327049132de22184b9094532d6035824899670d0c1b94cb18ca218a2657c083195b18ac32685ea995701bc0678c72995307b427b4ca786f60d92652cc650c4d17d62fa809899470a9c1634c0f8c46303c14b461b83ee186c61f4ca1861e0be264fc34506e5327632a85df00b5326e2ce8c998982172202fc03500bd325e29f85b2992b0ab41a6832c98bf033462f4c93854e0cb2648c36d03660e2a647c41d016d30e604f80a51871323615382c49917092c644c099189a1892643c6570c4532161b7829a9907195430e4c818c2631fe32a85de98fb014463c41d389be074a63dc0b306d931e6018805a8bcf19642f34c778bda188c04c815b049d31d60688c738086021a321c06b00a207dc636861b8496186c2ecc6590c49173e0288c6c800b186431085cf0bb2176c32180048be317c404c4005800a017a638c099078617c431fc6550c7d31be30c8c6d83ee0882635c39308ee0f1a634c0e318c1319e02d800102593186630809898cb19542ff4c638bfe19542f84c618be6302c09646338bb218ca002c0050785317e037818d1871317632b85fc98b7016c61dc0991876176a62cc6510c15315e16b8364988b311430c4c55834604b2629c6570c31314632c86068c77195c31d4c4f8c0e313632c85ee8c1f183c0e84c4b86da09fc1c5461f8002016a300c6010ca2187a624c12d00b6311e2fe8c458cae176a2fcc6590bf1310e2ec86209883188404c85d90be930fe0fb821e987b0a5c04c862d8c5a30ee32b85ec987301040434c37813e02841b64c358b36171a0bbc07102ed30ce2c985b286cf164c2e3436586ce02c41b24c318b261722617c28f06e530b624285b4985710fc22d4c29855e0b42613c5a7061a16f2612c3130b7d308e0ff802a9843110c2514c1f8256053a60ec1cb06e9306e2cf85c898330ac409082d0982f03541c54c1583ce13da609c28504a930462cf834505c925b621f845892d30c54167496792ce25a429e854312dd25a64b8853f12d9259e4b589690a82259a607c6570c59303621281bf09a918d632b8634981719443004c0985620b3a0ffc1ff0402163a603c429016d06d60da84d4980b16942df4c03813a02ac0f84c0181a60a8226bc2810ac5134e26b80b309a513260da84ed08361362254c20304a9103626484a9081a17125ffc437087202da5fec0f902e52fee5fd8989090626925fdc485090e25e25fcc5990b692fde225844d00552fd62da857905892fce156834106552fc6101828304652fbe25c8bed888612825f5c29304bd) (ReplayFast.packedGroup 6 0x3401d8a3a879f27842f683cf13cd109e1468427016d0f3e01b80828427084c506403d83ee099c12b860d007a092a109c5e900be28ac066821304ae0a6632b8a1284270df40d981f700a2099c035860d0496189c2ec8cbf190618bc10f829905ae05044fb81a30bea154c3288a46807b07dc13386270c1617ec65f805100d600f41e78212875f17bc30084c2842700f40068213021613ec1d7850c8bd3193c58c80c714362b84531825902fa00bc04186310bd12b865708b4c97e331fc6664bef833605ec018805a95c3031c5708a97008204f455f8ccd05b205e40464bed81a2022216cc0e30336176c67e82d902c12d8e0fa80330c6d2b8602680c70336099c035817b01be00c467285db0bba178467e86090bf2175c0b0810b03a2110456fc4bb09412b6601c81f50cb3020c656824a8c9f193c32c4ad785ae0bb42618abe8cb3298c05f82590c3a2a5c0bf8037010617a463f8ce5143509361ba824c873f0e7c1ce858e8caf010c0444655834e1822329cce5188e130a327c64f16991946146836a8c9f286c0618643199e2cc402180cd02822afc311803101be068c67285db0bba31742fc812d0212193615282c48c87030c133803304ae07d431bc24b0c4e18c663f8ce48c5b05fc17f462b987617f2312c1451535188e0bc808685ff037c17042f785ee161c17f461d828a2d3224ec04d09390936133824c8c370144620400580a60012170c27105c1092603582488c33102c635405d80ce017230bc19d19f1185602c8cec8c27067466a4611833a331a306c26f0c850186026806082bf01a40af421f80a2087a125c06b04950586034816082cb01a40b243c380a60f0a041c06701050f1e02983c6878b014c1e2416380d2058a099c04f026504be027812e8263013c098412d809e04b21f4c06d07d102160338084849f01ac12743eb80da0faa2e9c6550ba5182e32a86168bf719542fd46098cae18b22e6c6570b99181e32b864e8c0b193432945d78ca21852006c5d7001917562ea800c8ba7174c00645cd8b9a003202dc0c1009a016a1a9c327034a09c41a945ff809a066c061803102f6016a2f7c05119c1130e071804f18a910ce0cd8432895301cc60943f380ea0fca046c06f0119022603780888467015c119425580e6095214bc073095104e602a8138810f01bc043408b80de022a135c07117f905ce038817282e301c40b8417580e205d20fcc05717e102661468c8e80bf017c04c8b55171207e45918b0516e628cc0ea8aa3027a2e82126cc0f04950756063819b03ee01a4134805101be05ec0188c7d0bb6195c2e686050c3200340ea843283f305045d041d582c231b461f84fb088e0ca42d085808133017c0ea84c304d6093404c8af114b22bd4574806704b207dc14b4099834a07e402880991442299458e80c3005e0dc40be805b9976016a0fcc06904d62d1c50d8b1914c60c9c061817d005e09640fc424d85be04ec135806b049a2a445788a0914b207dc12c824b0bbf189c32a85df0bf90936035813b04d60694193824d03ee093c3138655028217fa2f6c9e702fe2782126c06b14c62a5c12c80df02fe0934658815e83ab017c0ea84c395f62d245b68069034a0c9c13a81f7049e18ac326860d1706050458f8433027a2a72219c06901be05ec0af41d580be075457a8b471442069416f8b1d06e210cc54d813d16dd12762728c808867030c0bd8cbb18f90b7e0a08b6e83ab017c24e85ed013228245748433152204f457f409983ee0144035826b034a0c9c304824f0c4e189432a86590c3a17bc308862f098604fc09e8bb7164228ac060837103aa331431b8c6d0132138416f85530b89130e0d2805100d609ac4f38a9301860dc40ea8cc5013218dc63682df0aa6130c2e245ed84d6286c5788b190186069419383710c0e2a5c09e8b4c88670dc40cf80c303ee0144035826b00de31f42ed85df0cae19542f686230c2618c404c824b03aa073c6628257086605e45768c7516191826135806b03ee0c9c12786270caa177c02880df05c205ec50680c318f1181e0bd8221039d1276035826b00be12740fb8141027617fc32a8627049e0c9c57f45ff8bbe28ac54f85fd818631f224ec05f02822d321e7c0510c4e33ec31242978496189432c862f04d6031c1b8829685c301ac0d2832719fe057a111c4e316c1088603586150c22194432c86290c0e33620fcccaf0499074e034832704ea07dc12786270caa17fc031c1a500a20b7465c405f8446017c5aa8b89160a2dcc5198ad103f2030c0fb806904d201440e982211546030c0288179031a2c8c03182d981c6068c06185db0bbe195c32a85fd0c2633545f781d08443038c06181f700d209a4028803118fa176c32b85cd0c3231dc006822108020e341de8bcb00b20b620fcc0c303ee01a4134805103f205e40e9c2e10496074c31342e180de095c59e804301190b660288063079e176c28a865718dd07e607181a300d201440b0860903a719542ef806280bf088c02f8b49168e286c5788abf04d601ac193804d01860694071861b05c20b640e9816502be126c0bc8ad716320dc40fc8b61093a189432c86111996075224ec0c3009a01ac135824f0c3e000c0688b5d00b62d8c2ef856b0caa18c466241f981c601ac24e860b049e07e42c04ad782f20134035826b019a187c31386550bfe)) (q (ReplayFast.packedGroup 6 0x278424ec0c702fa096432c424d818609a401e824d15ea29640fb8259017e0df6125862718fe28240178ce4849b030c01e805f001a299458e8a21017e09a41268141158509360178ce50bba17e42ed8c5d06fa06cc03480510346038c329812f0c120b5c16d824d16f212740f9862502fe0b14084424d880e19445c040c395e217a45a3403d80be00f45a48afb16da28941268b1f01862e3c060819b04de07dc19f851919ca176c6298c870bde173c12782ad0b420b9c034826781c6099a28cc0d1005a0222133c26f03ee014467285db18a618242e68d0b0b9d030e060819b00de099c56381bd027a2a7401880c1033601a41378bef19ca0dbc2ed80c30142182a133c0e300d2099c01a8b8b19c609bc0288c530c12173c20084030a2a00ec5c6426784de07dc0288ce50bb6314c30485cd0b9e1004201838d04cd09365b68145153a00c4126442798161752126c37d049a2e4a133c5151a11093606681b304de01bc03085db18a6182c2e780ad084d030e062826f00a233942ed860b0c1202b45a0403d80be00f45a38a2100a209a40618267153604f45618145163a184416b824d0a322de224ec40118a60144679851507822ddc68383d1071a2dd401a85cc849b04f45618af5034601a403785fd049a028404f836b06de12740a48b7a8bfb1824671426795ea0cfc06f803104ce2c740bd85fd0bb6177467e85f90aa710cc08484c9854e0caa133c26716f203440188af501be030c034826900a206cc1be81411586068c32985fd05ae176c67e86090ca22e042098b7d09da13242a981f084cf030c57a806904d201440378267163a066c2ff85fd06de176c67e86090866093419185fb8142027c1b4426781862bd4034826900a201bc066824d02822b0c0d1862a849b28ec201805916ed00f613380d11686017c19f803d14122e443198a90807b099c06885fb168600f4126851980822fb216cc041010e05e416c424d849a010c5f64267954e2d0c02f826714122c342628b1084cf2a9c0668b0f01722d0c133805f007a066c321813d0292146426280b9013e02845f88be48a33099c56e8bdf01c6184417182db17c611b666685db18ba314c30985cf08da14642c046439556190a5f8c49d06de2e56666860b0bb52aae55584c58172027c05082670ad633342ed84c50bc52c3e0068ae8954f2d0c02f833f0bf6031c5538a09161a2e445488041027a05245598b0f033a139466685e1010e175c6614aa78bf62d0c01e80890082010c12642d9818e0b62321c1d5154d17ee5a181f704ce00345048ae90c8605140a08aed15222acc02180310bfa03742fd4b9183ee099c2fe85db18a6321c10f824f16c70ab4196424d8c8609340bd8a9485b30b646664aab83aa2aaa5a1c5e915e12d062028b4103822e425a0c401080e02dc1468b94884f147428f8b95084e2e32307c6090c1d28ee2028a3b03822df251dc401080e02dc1468b80807b17a402f803d0142027c2ef831d06d500f602f85e9001a00f4319c04101110a661468562807b066c0fb8267007a279c0bd80df147618ca01ec0c713ce05ec06f803d05312b86327832306c912fe25f84bb025e31340b04aad833618a42ec8c590bae32f40b081d10802126c25d84df148a070426a43998732073a319c09f01420db42efc2d705da0ebc4fb44c58c663214305439986de0d9201dc3991a0d00362f481f700d6017c19f800d018613142ef803a94ff0514537463799ca00bc537460b83ee314c643821f049e0b5c19183628bbf131400680c30bd207dc13385df028a29bc12c802f0c6d177e262800d0bd2182c06181f700a2099c03581410296177c12c8a4d14a22a0406f80310bfa068c2ed860918ba314c2e68401025e173c1c684730c5f14546838a7e8bbf07dc133824b0c4e31fc2ef460b83ee099c5378a9f04b217f466b824a8aa7126c0bc8160898b154c00685e900be18bc5908643162e010c06181f700a2099c035813d15720ebc16b8089013e131466685db190e182c1274aa9964e145468344c581c6068c66685db18ba33f4304812f02c21004262849b09ba2caa51dc3230c9f057c658824e8c630c8c0af462f8aa600343218b17008617a40fb826700be2a4c06f85fd0062176c2ee8c53190e17e410f824f05ae0f3c305c32302f230dc0434553801a17a42a9805e83ff07fc10c455398be154a2f5cbf10c4d154e2f585530086190c06681f704ce2a7c06f85fd006217ee2ed85dd190e17e4127808702f20f3a2f5c5530086030c1be8145028217ac62185e3199917ae32180cd0366030c0fb805104ce01ac10f82d70bbe176c2ee8c870bf2093c191808706c605e414685eb01be00c41e745eb99fa2a2c55681a301c618240b084070826126c55384c91551177e0618ccc8aa7190c59b8643019a030c0fb805104ce01ac0a28141049a2a5455e817901be17f401881a3010e176c2e68609002a011462984011682173c1c785151a0e2d0a126c1f704ce093412b8a9501be17f401885db0bba321c2fc824f079f3234084424d818607dc1338b630496177c54a400d801a02fc4f0800d0172195c11d42138832341a006c5e903ee01ac02f833f0426003401dca5d04b20932006c1f700a2099c03589e104b2183412585150c4e32fc63285eb079e04ec4fb81a301c604bc2fa83c1080228f4683838d0732) (q (ReplayFast.packedGroup 6 0x29ba139ca510c5a2a2a042ccfd0109042e0068083000209cc0858ba1021604ac1c0826f03ee33242ed8c53190e17bc2e7824f0b420ca4173437d84de07dc035805101be00c40bd8ce50bb6178467e85cd0bae05840e884470bf9042e13781f7064e17ac127408581be05fc2e68161010a042c27d83bd088e0eb41cb42ed8c5a2a7a139c26f03ee09cc56883270bd2093c0bc862718fe33246728abd005e0bb2139c26f04e6188416e8ba101c60df41c0c23916790df6137862105ba07dc0358051006633242ed8c5d18a618242e6812f0b9e10041c683bb0a2a341c5e542ed99562942000c083001a0004504826f03ee0bb404f80cf01a62784506817d03360df44fb8a2b027a08844f3832301be193a1bec19b04fe09bc0fb80e30c9e0c8c1b4837b14550d4e09e822113ce0c8c127862918b210cc0a08a0c85db0b845154095812a05142f642e186f6088e13f82a0844306f413f837b05da0d8a0dac19b03462ae204ac1b306fe09fc13781f70346038c327832306c60b5c1d74001810609bc0fb806b00a2003404a80cf01a6035c5048a33141a27840da8a43064e05f4110864f049e12740e880010bb2179465e842f0109025604a8a0881cf014430b8603188617ba04ac08304de07dc0358051012a088c0da83531466283419382e10442093c07381d10c52176462c8cbd15be058a1a9c17d1419088e0fb8353146618b4660822286a701dc13781f7146617b4193824f0c4e3194031813b13ed0256041826f03ee01ac028800d012a0d4c0da8a3313c228341938cc100de088412789f703a218a42ec805509be316465e81630802126c25d8a45037e303405b8a3d050210445234353812a020c0fb8a3305c2330406f822393ee04ec4f34095810609bc0fb8223012a020c13781f700d6014451989e1064e0694037824f0c4e17646328cbd00c610044fb82e380aa33da139c1a503462b4204ac179010609bc0fb8095044728cc506832702f6093c4f3862718ca018c4fb813d145506d60d2819b164502660bc8087141a01040bd89e6812b003414080b104de07dc0358051013207c404a84ed1466291c5228327034a104c6444095801a0a040358a43146602545234099870228aa04ac327034a101c6444083801a2bc45a38a1b0132298c01780bb036a09fc11180831632066c04a82730542035c5ae8ce500ba176c2f0824519fa175c0af816303a2039c27184a0812b0dec5a64083801a2bc45a38a1b0132298c11180bb005e0b8c139809519ca176c2ee8cfd0bce020c122815f01c604ec55f4273801a2d1c04c827314c50b8e5788a1b044602ec0178a9701be09cc04a82e319c909ce578827314350b8e2ed85dd19fa179c0af8245010509ce11180bb06fa2cc411c8b4c844705f40bf8b190c3a2a5a0daca1b0132298c05d8b4715e22d542f48af1168e286c04c8a63017600bc0068ce502fa2c64069817f152e2d540d2832704e202ec02680690bb633f464386350c12093c0038165093606d4150836f07020d4c09d864a836b10041408b65080e104c5ae8b6109da06d204cc00d019e01bc50d8af1168e0b8c58c80c10bc617a45aa827f013200cc32b8b30813303040cd804d00d2016c672836f0bb6178463f8c5d19fa175c0e88099157e038c30984c302be058425c82d706462d840e08362813301540de80b7080217c41398b650132017c1118b5c8bfb013456f86088bd312742ed8ce50002000c170449d864e09c467e8c87093a001c12745e3819e05e40bd8a97098b010404342e385c62d32236c1b306fe09fc16c42e388da286c00682e3031a2a5c01884c50aa7176c03044c595e2037c1c08b4718ba33f424e8b5504fe06cc0a08ad7157e0d8c0d18630893b0c9c0d2815e88db05e45a682e3801a2bc45a382e316aa0dfc0d9827f143632ac598803300de05040a58abf16be068c071846d018a2d7430a806116b6176c2398c5d025d11b632983cf85ae0daa171ca1b19562cc401980cf04e20c9c30f82db8c4e31fc03042d986d20dac15b833a85330d6405b403784fe07043c8400d806e00345c1426781d204e204cc1bd00aa0262016c26f0b9e310c04385e3005a0182006c037001a2dba126c02f02fa016a0eac4290531030e2128d0680bf0a34603403d89fa14e2006c03715fe030c0fb8269007a096401b800d02fa0b6c515403d806e2bfc01b8a6f001a030c01b805f1456066c01e81d5018e09a456581bd0c6602840688bb517e204fc5db41d583aa03445da84c51775075616c803d83aa2a7a01bc03d006e2d2457d8b6d14d201a41718b1f033602f4512802f049a2a7409e8267158d073e05e85e10bae0dcc0e7437d84b62b62171cb6d15f629a4512824d028a2a7216dc02f01761962126c17f01be00bc05d81f704de33942ed85dd190e17e4125824f04b60f3a01bc03d00be030c134824d018e00dc57a8a5903ee09641be4037806e0b6c532802f02fa066c063833f00b633942ed85dd19fa17e41718a9b027a2b0c071861117e6057a171c0df0aa50b6e13481f705b600bc24e42db83aa293409e8149150209a40638a5101c6184416d82e308da2a0a28cc1f700a233942ed8c5d18a618242e686130b9e10041c683c10c5d00de51085e90a3227844fb8037027a279a2f4c1f704d201440718069018e278412c817d155a092a28cc1f704d2) (ReplayFast.packedGroup 6 0xcea17fc44908d10bb6033806b02c10b8624385b48333164c0cc42df854a0d1417342db8a8616ca161c48308b509ce0f3838484d705b425742218b2616d210fc45b0aee16d20fbc5750a19079622484ac83a70c741c441d189062fe20e7c5970b6906d60f281d9016d066623f85b4831b046c2324161852609820a0c4830b6904f6036806701cd042e18a82d4821316442da40e7886a0fea062c1c30709026622084a6812f02640d180968133026455881ab161102660d481a5035a2ada04bc1a7034a2b5204ac39301270f0c6748ce4812306dc0788170811f12ac1354085892a13d2041c30f0271018e01e856280b7126c26a405180a210142078bd680a32f842018bd88063149c295858e805b0e941d1858e801b01ac1388c4e800300340418001012600b451080c1018a02ec58e8b7914ca317c57a8031166a08e45b74031953600c403781f300a209fc0d9861516ee2dfc28f8061188a33ca028c1f316e6014416f8ac280a30b740318601043d00b600080910126020c006805b018202ec0168ae914b2014462f8a9080a300c4028827f06fe06cc0424051960a0144559814115fd014616e80dd0bde1804096402d8002016c05d80c10126020c006802d14ba29fc526805114f206cc1bf827f01290216305855280a307dc193824f0c4e3194031827302820bb2016c00100b603040478091012602e4041800d00a2021462f8b2103ee0dec09e823915722c5c07183af00660b5c016817915c10216028800100b6030404181f70126317c5918327049e189c6328063157204f4590405f8c962e82028c00100b6020c006805f0182023c0488093017202145498b210062037c13f81f706f600b40bc864f0646088455c83af05ae0d8c059855303ee014462e8c530b9a04bc2e7838d077e2aa2016c27f06f6018401685db157206f4305402d83ee0144030802d0bb6145462e85cd0c1604bc1c680b3077e341c59340858126021454f827f0366024c1bf80958c16176c04a408586fe09fc0d9860b0bb608e4042809580620182042ca950066018202fc00100b6030404181f70126017c5918a93064e00c404a405f8002016c049808300be2a7c01880971741017e0a08093018a017c04280df0062025c0fb808f0126014404c8015008a2f2403085db18a617342e7838f0a2a084c5e540998172022204bc1f7064e025616d824e810b2a8c0e98a8a80bf07dc5e88327049e189c632806315ba05045da405b94120004041800d00b6017c04289e1017a2834515813d012a27da042c05f145604f44fb814501c60dec0fb8091012602e42ef809915c1017e4f3846d00be28ac049809108da283406f81f70c9e0c8c1bd835313ee315c073405b80b6020c0008093145604f4042405b810607dc02d8a3305fe279a042c1f7146627dc1938063194a093a02dca2b00b6017e4f3817b1419016e0a08a3303a627da000c00d0002017c02d8b6f06f609fc19f8af5051e021454d813d1586068c071809714ca00bc67286530bb60b5c67e810902be0c8c0e7836303662c72084c17d028a2c7204bca9b027a2b0c07181a306f609fc067823900822cd40198cc90ca6176c2f082d718ba33f42eb812f0c46057c0b0832306c607040d98b7d163a12e40e84085806233942ee85f90bb633f457a80df04722cd404281090586025c561814104422c741918432812f00c467285db19fa037c19f81a30656057a042c03106f609fc085817b15862c7432981b3079d016e0008b6f0002020c02f800d15ea2dcc02d8a65005e33942ee85f90bce0694028806904ea176c3048c5319b62b0c11c8b3503e633cc042809680b72dcc02d8af48217050458e817b012f04f454d405b819e01bc13a81a519b62b0c02a806900a208e459a8b7f03e600cc66485db18a6182467984010a3a2e0414080b703622c74150836f00b62fbc0bc8c391535021e15782ce80bf2884000c083001a0004085805f0696017c57f80cf05c1017e043819b033209fc13781f700be025c52e802f19ca176c6298c870bde093c16b832306d9025e02f818d010e066413f826f06fe0ca202fc08708da033c03781a70336025c0cc827f04de06d45958055075a017c2128b2d164e148400285ce831b021c0cc827f04de0dec5ca4087810e0df40c6833f051e29bc590837304990df6043818d04fe09bc1bf81b30653182c2ed8636831b07dc13785eb049e0c8c13f837b0442063411c81f704de17ac125839700d601441be85db0bc2182430585d703822c5c1948abd07022d121cbc26f00d600cc12d8a5114ba038c28c437d999233940178a60831b08841bd827f04de06cc30583630472176c16b8cc9075e2af2043c18d04de33342ed81f7190e093c19185e10bae314c2f782d7072e2c84043837d153d021e0678041010e05e41cc43ad80aa06f405b4397999a176c62985ef05ae09bc0fb8c87049e0c8c653438183a2038c25f418d84fe09bc1bf81b31729042e000810b001a020c0c6834b94b209bc0fb85eb0496096c576823915fd06365828381033e2ba41a585db19923394576803119560634548434b84de07dc6298c870bde0d2c1274381960a0e045748aff04de07dc1cb83ad0bb617846298c870bae17bc669824e875b332411c8aec872f033c0bc808a87032bfc582826f19b60504559432994c205f458b42ed85da)))) (q (q (ReplayFast.packedGroup 6 0x1a403684a708861a62537c489075d16f62d285bc94db16a417e8a698b1614e2532c58d05f9298e158833681a3099c0aa400581a2022a001c003000929860238128920f150c2a0890694bf033c15044ab932a0ec44b7405d805e017207cc0f90955297622484ae94b314040154a55890e16c2528c33b06d9293e0fd8232949b01a407181a30ba1291e2ca85b28e23291c38884850e15291e24384830e4d290e15285808aef0674063857694770c3c36a4a2b868a1aea506c3210e6d1cee0d58477025d1c9614983788a47154429146fd8aa20d1461a45cf841e0b2a137c26f0b9d1b160b68669856e0cda2bcc579058d14ee33781cb0df114de29d85830a6d09a62c985c483e707cc1344093841e144a005c3110cd1000e005800301251b0619f8c9a861b169c18685ba8d7b10b402c83dc8d73016402a8a4b13f611cc520467b864219ea35bc34516b119ee24c86730cf51ad62cd85510b8919ee02a805900ae2efc5d78acf169e11cc2df85a50e5e147c5e14673815e02ac26d466b80b22eba334c5a70b75186e1a28c1a84d309a430d4005800a33ca331c4fd0a9919762af84fd0a65196e13680bf0be112ae25581768cb3127c0b241338346038c099465781ea04e2302c6050ab9194612183e10a9918de0ac84a284270f6c10983de8c6b0c1c61446338a1e15d42d945cd8366173230bc5930b6118460c986330321182e27c850c8bfb0c640a843e5868a0dd212cc48b06950936022808c82bb0e0c147856e82b703f4164412780de01c40f0818e820b15042d9407f80fe041437286b50dc616642d985430dbd041618e8099820a16ea03fc31d00fe026408081058152029c03a80730b061694327409980fe18940828099063a1a3c338806f00e21c2404081270bfa1d12093c7630e12029c052806f0046004430f8721076e0db41d8834d14ed01fe04c824d063a0964384861f0e8a1a3c32e807500de01940088073004201c43b1860b0ce2065409386b30432083c5758a5f166e2ccc0ad815d00fe01ec122824707c9182e384806f00e202042fec15914ad097e107825e84b3096426ac0a9084f026c21d4259863a026412687570ede1c243908023002210d43b183b707622e9a126c60b0c2219a41268611063a109c05480a500e21c9426a85fc849b0c7412c86110e4a12f4394419b83360932305c31d014e02941b6860a8c23041418e80a9014e029421384d506da18441a68ba28c23131c260873a8bfb056458145bd863a16ea213c31d04b309642dd43e7886a139a12cc0a9014a01d4038858509b612d2082c31d00ea01c408286c504b21b0430f86b90d7a0f9c25b84b087cf01bc0388481087e13a40e1845b01fa063c331817b0c21096603780710cf6056432b86c4820b026436b831d020a189433181590bfa19ca082c31d00ea01c436084b30b0a040624b85bc81330c742ff807500e218d432c82590cc618dc35c80990d8212c425986bd096e10f42c285890b2e120c23c85c50b620ee428d854f0a661b3a04cc6b90cb601bc032807300e2056404c86b701020f9c52a8a4f030e061412381050202109c30b46378c3e1b040ac85fd80de01c452b80810d6d096631a85ff063a196431b82ad00de01c42fe8159065e295c557825904b60cb457b8aeb05ba08d457745fd8bfa194430f873b03da0c742ff848b02a518de2cc85b30cd616642a1853f0c6d19960f6838a8ca318d42fe831d0cb2199450686fd0e261d2c0378023002202043284a0d863a029c052836d13cf07b41c246658cca16640a086688cc30ec42864651876e0ec45364643876211622fec06f00e2194431a86430bfe0c744f385fd0cd618ac330812117f211fc0a845fd8cb2279c2fe866493cf01bc038867b8ca2198a32cc06f00e219460f081928c87190c32886b90c3e1b040ac8657996e1af2328c6430ca22fe4242870c8ca30ab430f834d065a05645fc84850e49193e2b1854c8c87121c5fc86428c97153c2e34643890e16d42cb86bc8c6f01d4039876509fa15342a7834d0b8d18d6339831d0bfe16642da847f0c6a1a040f681528c6b121433d46318912118a317c5990b6518b615282c68c4b01bc03886248c0b18142fa462b841e32321f2c3e507ce1742314c25b04ae299a312c1e70325188e243821e8c3f01d4038861e8c4303f4163461f889212ca30ec42d07b9025620480948c271664173461180de01c45738a5703022a3a305c1e107091826037807103c6064a301c343186118061a083748bff007c05281388bfb121c5fc45f98882116a2f7caa1160205fc53845ed808a02222f5c4db013e10ea2f4c0d70875179e08e82d48bcb010406780888bc706cc05b45e184f607f412a45df8a86144a2eec29306e50fce1f9854c8baf14bc119415f8346038c0af45cd80e60a1405b4577809e318a2a9c04b005514ae0fa825b1969149e27f85a90b1d14660db80f1027113ee04083fe89db0d54271c2b7066900de01b838a885310a426b44c3892e1702062c33f01890e5e0f68396806f00dc27b44bf87e212d225dc43f0902116a24ec4f90b0111b627c850e888f125c2784433863e1702217c11905a1100e090831705a10f3e0758170877b0a141b543af8892118a1ccc0d108750e5e27b84f1071600dc1c2438180ce01ac1bec20f04c50d4e2be85108697112423243298562) (ReplayFast.packedGroup 6 0xabc293425b967629d412d8b709753046c12c4b9d80e201cc19d4aa9955209522e1cb9d1752170c5d5440b80ea102a653c1c1066d1f761a283430fb90cb61a1832c994b136c2584c6584f609525e9c2b105a1102e1cd802a80a3102c028499f968e267c26089ba92fb172460d897c973316242594371813e319216fc59f05bd04565978bd306e22e6207dcc87022a05a407d8143032125ce2d489750b1d03be0778972993b248c1a188f481eb0bf407a858e8227044c0154c9985660ad40154975857225d2022c04517d932260df815292eb0aec015497391da0d3445046dd92e625d236cc6d90dba120436d4c8797ee00ac08a846483af065c0ca81d702ed32162c682f89907121c441497d8b3623724bac975098e25f2633c5ab0b1d238e471834d112903be1a28343112103b607680ef0b1d2a562c98c6683bf077c54a4c818dba130436d4c7d86861a9214cc35705310076007801d00b20edc1ed4c798a32064243cc53f0a8621e263bc16d096531d6050809f06d531ce411820f10f52a462208a9098df31141674c6d818233925ebc44117ad31ae2da85b70b2e16642a188c098d32094107887c98cf16742cf88c28927169424985b898cb028c26e4c63868a177259bc441166d315e310846494b313fc52c4c55841e143a5dac5011769313e187823c989b083c623c2cb058a03f42be8be508d1311610a82170055310e2d4822f09fe0f2c29c4c4186d630fe14682890a6d2f2e1588bca9873261461bc749134130962cb85991179304e5fc81cf11792f865f089ac981f0cfc55e45a3854a168a606c20f0949301e0ab819097fb12045614bf1863616fa5f7c3210b7d2f961d5851097c712f4260899c955f046c5574be182ae32da5efc02d1a0d2f665c584b297af10fc4924bd1816610ea5e5c317085d2f2602281948a2f145c5214bbb866e0ef404f81b30c210ef619d83bd066d2ede149856e976b08a429c4ba7854a0b9a4aac48312a92e5625b826897270c740aa494b890a252a5c8c191032a03340444b8f854a1664172401780e2005c5c14b8d96fe0cd25c5c42109b52e0e19b833900e62dfa5c0c07100e60ce25bfc2bd057e00aa5bec07100de06525bdc5970b3222ea5bcc04f18d11a66260869896ef13041344b758236123c2354b7397722ea41fb8a72960316a45804b0f86aa2c3a5b7c4c70d312cc659882c483030a4c0c04b6d8932301258fc293163d2d9626084e696c30a4c2b84b5f8756024a12ec25d05952c9e2cd8551164d2d762cb85b296b7062c0b94b59897a17225aac491086513960c184e507f12ac625e8ab0969b2bd440a4b498b5214042c74b47898e12f44d3457981fa15e42da4b45861e2baa5a1c48f08c92d063168bf901fa11fc2324b3d8892012c0238468966f110c4bd4b358c3622da1a9c35305892cce26389a095d708bc5754b3185460cd2596c5870b1614ca595c49908652c9e26085c49647121c436418186f206041324b21867e30ba0c0c18105952a7654e8984909b12144264b1f83960de258ec59f068a326258cc5a905f905062c9814110b92c5e10786829623055c19f833c961f0c2c3484b058906216a580c22f19412bfe10782c495f7168464b4af78086023257ac20f0c9915fe61982cb058e142c2bf4af18a9e14ca576c2b706aa0cda575c5a90d212ba6040826295cf0a945684ae183960f9256fc1070c3115fe2bf845c95b313046184ad788fe18d2568c2090589186630c845c959710fc22e4ac78762117a54dca9b13992b0e21f8642957f110421f8998957b167426385c89573169c6124ab781660daa559c4c704d12ac62608998955f12442324aad850a06e41b44aab81fa328a170c59305c10cae1a1832a955300940bb4aa78906121c4d04aa3854a0b22550c28f06f12a7e2c985b5153b12144bb4a9b890226b254bc59f068a171a54ac1d7016d2a4e1178536952310fc4ce41b78a8230ca078c1b701e205ca547c5430add2a2e19f85c6950713e45214a81820e072c0c4450d89f214f42864a7f86c20bea4b9c4bd098225ca4d1c4c7134529e625e861a8dff10fc37f42c3887e0b0a068c0d102a529de2cb8c2c94e313042744a6f8686242a523c34319351d6e08386228e93120c0e746ff820e0b0a378c1070c591a962a88c348d3718b4361469584120b2a344c107058d1a0e08382ca8cfb0c2c17b4679839619de1a183748ceb121c24087368cb7072c0c146598396252231ac45b0c3315fc16341a5890e1204431400d834a00322f5c53f148d148e2cd85228baf019c32d44ef883617aa0d3c1a70cb1111e0f18446849309c412444a780a61862252c53d08d90ff614585d687030ac419a40f9837603e214bc1190c69023e0dd808e85070a0c14b406d80da1d6c2538689041e0e021fdc04304310e06033806b04c61a22001c52100050bb60b684af0b1a0cea036c4a7070213bc176806700da04f433b83fb085a0df60f68cee85db0df425b838100d201b403382ed0d0604f41fe84a50cee0eac1d8867d14de19e2277c4a7070201b4033813d07f619dc216849509dd0df6033806b0cea0df4378467f83da13c233bc06700d619fc1be874889e7079c27943818dfe0e0433b4691856e0be2253c69100da019c1fd86a5094e1ab403680670d2210d435083fd07560ec453786948d3316742e244a78d36)) (q (ReplayFast.packedGroup 6 0x127c51e4623872610241e1429b84da0a6a30ecb4b05ba2e7a20fc41f0742341a29dc30905f20bf411f835b053e0eb2025c04b0431148664c802b021e0b420aec33f02b91396480834d119d10163ce840509ca14843e287c30f82154418f830d0b761e242c38c35067e0d343ca833503f208f2290c4e50f8206dc3e144e58f3a1f0c2de87bf0f8a150c61987c4880b1e7410487bf080a1f042de87c50b260b6c3e14405894a1f0a1c4c22f0b5213f429a430397ee118a180c1db06ba0e22172c3f10959087e1818c28839b0c0c043419d8196101461e410989ce15942e241038a4214745d840af835e05c204ac0bb012902ae104823c803300640cc80ab02061cda055c019015e02ac26d82e500ae01540ce8149043e19ec08486d50d820bda084c14908fe042464d81cd05ba2b2210fc01905ca126434d419d80320b940ce84990d360c7437c861b1475073621f859d08f5067600c847f05ca01540a681c302061a6c2744109891e1c7a081c4990033015400c815102060424110414b8c82302c097410982060b9400c805900aa1c441a586c3029e070c30e84ea82070b9400c8055141a13040a781c30d7a13aa00cc0af0156136c172805700aa006408184c10d7219ec6638b6915ca2efc0a28b2f018206746248c9a8207006417280fd02061c2c084862317de1a6a084c2e50cf619d410f8736803302bc05584db0206015c00c86c30cf6042439b814b0d7630c40e68723169d07360a5831d0d3d052e02b8055029630c419f8301056e1b6c1a1830b0dd1052e02c8057175e2d3c5368c330a72147c397410980321b0c084814b015e02ac26d84e50cf603f408d81cd0cbd139602c805509ca2b3a0e6c67b015e02ac26d82e5028a0c2c29d81cd165d13965df8473175d052e53b82e4821319ec27282e480330b9405780ab09b6042433d814b0032139653b86b0803319ec22484ad07c212bc1d782e514ee2d5433d815707560b9407e81790032139438240198cf60b9407e8bbf028a2cbc29d82c700320a9436a414b8cf6112417280fd0d2e1cdc0a584490d2e12bc0ab80fd0eaa196c3744109889202bc05584db095e055c17280fd0206130434b866b0cb61ba408482c68cd71124260814b994628aa084c2e50982015c15282a70d762c3c64041038b0a04240a58aaf021219ec36185850ce6052c257815704d60b942d3866b0206325436c414b8cfa300c084810308fe01541908152821319f40a58c0305ca040c084848508fe015434b814f0e5603f4316872f0b521aea0a5c1030212161423f818d0e210426081867d0b0a0b940a581090a75052e33e81030296300c0e6465f8c5a1b520e6c73705ca02bc055805900aa1a6c26d8abb08e62ca20a5c1030b0a042639b847f031a331a081cb4302122b4c33d859102062d5c3a3871e8207042456986ed091e2d0c569867b021219f456680af0156136c5d686b70b521d9c1e082d700ae015456086ed0d62197c172871f19360cfc1a3834905ee052c0a48b1b153207340818c608d6f02b405580570daa0dac35b4bad95a619ec084867d159a2eb430d86d4975b16442d487670a4217125abc10915a6123c376c0af0156136c33d86ec96ab06343374b4382122b4c33d873695a719f40848acd05ca02b4055805900ae2b4c39b85a70b4a0dac335872f068a12645e68b570a3e2f52569c4c105c92b3617286f90cf613043744a2b8cce09ac36d4727841208ea34fca2b0dd119f633e87270d3e0b94242847f0e561cbc2d486bb054a188402a831d02a11d5600c8b410d7519f6110869e803302ac02a8019061619f41aa817103c2046c0a6467d80ae015433e474d82362d0a395c5eb0e551d1e21f84788e4f164434f82e5185a1a5a391c05505ba2b3a34fc2e50d3e1ac434b84c10cf51a7e34f8b2b0e6e1c7c172831d0976015407e8107029a078433746ed80b2015c02a8b6915ca2f742c885c90b8a0b7429086d50b521d9a361c2e5098212f4391469f96aa0c7439b82e5015e02ac02c805509b61a6c5d78acf08e6123c5df469b89821cda335c4c10d750b9639387470e9a0b9434f86c285cb1d1c3a6869b015e02ac02c80570a6e153c26d82e505ba1bb2172c7470e9a016416b869b05ca1d5405780ab09b6088423884730cd62f3c18e8c408ddb1a6c564831d152e1bb2564c05900ae2d2c23b8b4e8e8f0b943aa85970b660b943aa853f0e8d29b602b80550b16160c17e469b8d3611fc564469f80b2015c02a830f14d91a6e17287550b2e1a6c18783190d861a7c1528ac90e221884172875500b2015c23285850b121d1c64b85390e992b2617281cf0ea91a6e172875500aa1a6c3888acc8d3701540a880fd02a6048408d869f18061a6c02b805505ee0dfc11f42e585ca19ec02c872708ee11c4190849917590b9633d80ad0156015400586c305ca126459587270dda0dac237834515a50b96190805900aa2b22156c2ad06820b92663c7110e3e12043aa4051896e0142080c5a706260402630c04f18c1097612e8378998b04e415a82d0998703546474cc18916119233fc48b0cfd32ee0388075096532e609a82fc802f01c403980a5014e0b6400b4cb58bfe054a658c18f0a320532657c0a509b532b6296858e9957052411f4bab8b5214e207dcb7f01f52e0e08d8b7c81f72fdc07d802a96e300ac0b48b829677) (q (ReplayFast.packedGroup 6 0x1740004163843e01fa0afc0010e82150c39e414580021bcc2a186f680cb000436f85430dc5017629f85430ec90036000868b0a861a12000c00100ba003430f87450eae019402e800d0002135438487570c3e02a4052806f00e213643b78435150a2c4c27581c302fa19c408d818e80cb12e439c400d80ba00043ab872b00ba0034000872100ca10fc39c40e38152029403a8071194901963ab872107721ce4240859d08f1017600680a900461d546834001801a02a401180010926341a000c05d0002019419f80998612279a032c099007a153c67a87388003017404c800d0df61dbc05380a5013601d4037807300e200f42a7852f00f61a3c150870900020da437282930686299c1fa8b6080bb026436b803d0a9e017436b859f15161f0202eca970df5003602e800b001a051202ec05d00fe003403280e30df501fe194807e80cb003402e836f02be038c18c86d7014e029402e832906de0d8c0068021046617fc03a823d047e017c104828f0ec61a3c27c826500ca1442071c0a7004208cc04d80e282bf029c02e836f001a0084119809b0ed2038e18d8063854208fa006c05d001a0c6c5b6403d80ea01cc331400d801a017401e83290bfe1b5c372804d014e026c03a806f00e601c403f868f01c61bec1a0876f05420a4c57c8b6b170e299c5c48ac5048e09142048393017600bc526405d8152029c02e80990b5208bc0314099813205163a3876880bb057c04c81450df61dbc36b80a7014a1b941b1834100ba30bc1a08071034e058c57c405d801a02640a286fb0dae1b941a080a7014a0d8c3b786b302ca01740d3c2930d1d0176037807316d61934533862900b9059637d8341185d058e35981590e8a187c378872082bf01cc0a280a7014a01c41b58338828b02640a2414b8042004410c41458ede1f0419f86d7014e0294039807114a2167c2c3858b0d4a171c5788768826731640b240e3814e029403f8362817f161c534403d8b5208bc01e406587ee1c22006c00d00ca02fc0058768817f02fc00680650556146c071853d0ede0c3405380a506d202a42b186f70dc60d0c51c40e38152029c05287630dbe0c341b486f30686158c51c40bf801a01ee15b8b9c801b01941558097001a01ec28f86cf0b3e01d403980710a9a16242c58cbb0676038c39f86e1098e0d342e4407b814e02a42b1400d814e02a42b180a7004208cc03a8a1b081201bc4ef807113fa01cc50b8053014a287428d87690a9a162c2dc86870e06294405f808100f6003450c40e38a3e1cc205fc07113fa037c07189e5027e27b204bc58300f302a4053807500e6193a032c0a7014a01cc038806500f2161c2d48a5080f300f405f879500f2019415580a7014a0044010809705de3104099836c812f029c0528073012d04ce19485bd0cd6086439c84771429025e0388096817f019405380a500ea01cc03884b30b0a16242c68539012f08bc52840798a2a0aac03a806f0046004403c80bf13b627dc3ca849b0c3e025c1db89f2812f0e4c20483f7012d02fe03280a9014a01d400f8071027213741798b99175501e603c8065014a007c09c80a9014e16a4179806280f31454155807500e227ac4fd89f7093e103c1c98079012f0fa4322863f078501e64fd807513ee01c44f5849f00de276c1fa89f900f2197c3a240798152026c249843a80cb0aac029807500de01940398071113a1e742ff89f111d6025c05f89eb13b627bc4fd89f7093e103c1c983eb04e2127c19386490c8e18e465f8c590bee069c0b18079000e092205fc79d16da17fc4f881a90a2a014c03a806f00ca01cc03880bf148a278c5058a2308120c9c13881330c7a18fc62885f102be02f40bf8a0f028a27a2099c0750c46291205fc1a90b4a145403a807300e2103c23b8133141228841938271078a01d40398a2100de2784207805300ca18f431f85d90be214ac05f8a1304722892099c51500de01c4253863d18a204cc0a589dd064e038c0d34133894e1904605847700e601c44ff80e302660d343c4414b8a2a129c31f840f0352014c05480a700ca01c4138814b0be202fc500823700c7018c29b49f18a2a01d40388a33140a23ac4f8814b146d23ae24980a9195d052e0d180e308ee052c253479d8b4a0c443ce489d913a0c3c44e86d7063a1bec1a283190d660a9456883190cd6284244ec89d0b521e7244ec6d7113a1f0437d489d868a289a3e0cb8100fd1e7611785390b160be2194c07300e20ca23c4c07300e227fc4f78a23094e339c0d3465f80ea01c425842ab85561d54514865f0f1232ec3cac0a9014a13723c4c0a7014a01cc03885850b12163429c879500e2281c0398a1f14620cf43c4479585d6294232fc071140e01d432f4789864e1b923aac5a5064216ea155c2ab0e8e026619080988e8f1d8c29e876e8e57130439c465f8962197c3a242ab8ed20c8451440ff855603fc16347118e22215a391c87910e6150443a47118762212a385c57d05891c160f384f08ddb041c42546db8f8a041c4c546d983c22e4a095c12b02a11b0e4c7853f13250a6e065829a8d83083c31946bd8376329a35cc04d009e014c4fa46b78a861f1a34fc4bd04d11a6e245846a8cfb01242314087860a021a33dc585190919d6475834d1139000e20880028ce702ec672466b8ec61a3c10786b2825f038c097465f9482) (ReplayFast.packedGroup 6 0x15c11e820900b2003c00d87610432007423f86e90c961c7c21f845b01fa129416880bf0ecd00760078019063a015c11e801b003a0862031c0190332018c00ec4030039018e00c8057001e006c18e827080ab0c5c4f3401980c60c3c02a820900321aec0318319013a1aec02a806306420c641048059091e0f6c1d581050c9a1ac2082c64d0d56177c351409d8c9a1a4a02ac09d00321aec031832100aa1c6438a871f0a86041202ac06306320c8402a848f029e03f40e8862f0ccd074607e805907b611840e886ab16821db20e8c62d0d62150c351409d8386027402b8aa104750416317871e8033018c18c81050d76074400c80630642015424a81e3029e03f43a486678c5a1ac2082c105141a018a325c4990e6d041635d8599013a1ccc082872f068a016402b864b0a6d041635d85990209074635d81d10cce018c18c86f10d2d074633781d10d7519be35d86ef0cde018c18c86f10d611aee35d86ef0daa1b445ae85430d911bbe19080628dd3123c09086f68b8304645e940ad8932170204ec6e900c702b404e805700c51ba637483210df11ba637a86e90a861bba374cb5d0dd11c2e2c686cf0e13094c19d470380922f2237dc48f080517fe18e85fe8def01540a844038242100c371c58d08c91b8605a836c8dbf1ee426387b08537101c14d406980d22de2052c0a506520da21c7c38f0823014c2088c70874f110c48c430780ea0e9c18346d38b1e1b3e228844f00550e9e1d38b3a8d67034c1bf82a08d5f2fec4e889b30902265a32ac0a3013e136a198c0690ca9007e0dc8331003d000e05d800282072f1c0818b508d4f209435288228d0f140c1f8854c87df0fbc34345498b121524259468b8a8610d440b4687899e12c20d8c1b1027119d6224848b15561192339c227047919c62cd8b588cdb056464a46638ace0dca094c027002a04a2330c78106860d343c1465993a219643e8465f82f619da32bc343192503ce079831a832b065425940f781ee05d2327c34d193519261a68c1a8ad32664463834d15b1047e088811f0055105e21c8568878b035c1e242018402012a1ccc02f0ce50c0620b8398835f0c2c18040178046005a0c5c18b035d17d6618897c81eb0aec07a439789160e5a00bc011002d0ae615c8b4885070a0c11f416382c608fa023c047184504be0d1812e8353013c0d485f48c8f16145324641890625b2035c06b065d18f61ef803b07b90c4e1898aea8c7711243a642678cae099c2324037806e09ca231c3b308c51836245818c881f03f460343c786862af21bbc5510ad90ab624b828b8642170210ec2ad0c1a2fca0fcc28b047d06ae1a1837682630a240fc833480cf041c0c14009817600bc67285db18ba18ec033804d0356103c39d847718b60024098821d078d0c1e1838521023a30a2314c08104c913562a884d480d701ac645420784a6081a144c2890465188e27c86608c0310d42b945ff83d216e22fec34d0fe917c627083748bdf1c2c28745e387ee14d22dcc29f071506560b88175037612b2066c0cd011501060c980410321010e02380430329113604d80a503e1003618c812108ca1634225844d001916960758172835f03ac0d7817284f702d4140827b07e5167e09b82b714fd0b4e1578307023a0b4a1d6c5fb075915a60f580848aa7209440c84350ffd14be2b28569173514ae4cd84c1136d14a65f189b889b315445b744d58a7a15b2173c2e708e2306a253cc790299124e1358c770d7a2e2a23cc1c109b510260d78aa917a603ac5ad43f78b16160c17c43e9851a178a1e2c28105410c9e06b832686c7126c26e433d8a5232b2193c281191d0c6e0de813885df0e7c2a942e394de250a137c26f11360d34474426f868a0d0c44542378cea0d141a1888c834f1f743ef834d0fdd058e527824080bb058c1a1805d068a320a0b1c8e3090e22641a688e6828b12ac4ea40dd81ba3182093c40105c50196024812880bb0d0c1a28888803f03dc0b8400d988a0b4a000c00100ba007c2a1800d06520c640328127028a057c10d822f0d9a1664156415f814e026c0314127801a000400f854302c604840d387490e590036000801f0a860174353800d028a0c74093821b045e1b343e0833f171d049e008802104e10036000801f0a861a9c02e80a701360044010836f001a086415082930476086c11786cd054a16645fc8379058e11fc0e180fd183e0ba200fc01f0d5e0ca4371806f00e2057c3368119052e049c0c786d30dee070c300415f803e1abc19486e30632000402e851502be01bc039807102b2295c5798a03005e01842ed8c5304de1cd45778749039e08bc38e847f0bfe04842fe401f8eba017411b866d05de1c7400f80fd0c5a1b4c187822f05e71a5411e42ef8002041c2bf401f891e08dc336800100de01c400f8145063a17bc0aa81ed0ea6121439a401f891e00043ae80a5003e01cc0388465087a163439a85970106070c1ba833f067a1b8c1538c8d0557141c2c0408382aa020c0a742378eba000403780710556063c0f182368557000407e811b0afe069a138c21904790926117823e848f04645be4245861e08e6117823c846f1d4c53b873482cb059424184870e51059638684850e25057e0b2815e834f000438e85430e2d059602e800100ea01c401e854f172a12c202ec00100ba1d742a0875880bb))))) (q (q (q (ReplayFast.packedGroup 6 0x21e4088890d056e073c4e184c708862af4251833f02ae0cda0e7c30f092a000412c8449075e0ecc08f8227047a082462341118a7e150c4d786750222270a09ac0850a7e150c07a89af087e120c2d6864312cd03ae07581748223131c30140f581ea0e5c02340f5808e04d40888047810a14fc2a18047135e29dc4e7404783a616a4000822f18860c3c15d8249047a09fc17280f518020a8404f80d7039e123c04183df08c2011a0e7c0850a86073c4d2886f0dfe262207acc43000216a4187822f057608f4172824901ea162c1fb82010a760d741e68a93064e0f620e7c0850a86073c4bc875b10c1073e04285430b5a1abc0e741ff90de29dc43041d3845e02142a1830f03a61f0c16987b483a708bc187824904fe07fc52f8c0103a6046c0cb41d3818602120d5c93b14ee24aa061c5ad0a861abc11040ab805a0f6a042c085015626ac00080c310ea00340d540c381560a0406182d9010a088c3e4803b128226fc4d584c70c06242418780010dfe263c11585850b06330431883b3023e089c11f827b0541030e04289ab018606ae3a4898e8187021405582810b5a0c3c24a82230f92000412c83af12ce0ecc08f8227047e08f414782090c522072042c541050226a411187c7015606ac01dc309000207b424a8153026e074c0c783df07ba021406183c90075074e1ad829d03a506ae2a0893f0156000424a830f035626f42638603120e116c43986ff131a08ac2c2846505e618c2115c30f092a00042cf85790456089c0c783df076a0ecc089811f08c915e611f8b210d21116e0068749131906ae18780ab092a150400081ab090626340068259075e21cc179c0fd0766047c11382f283570c3c05584950a8200042bc8873001a206c4c68293087e116c07e8bd302aa241c0e181aa8af3150437f898d0af209622cac3550709134627b84f109a2063a140c281072e02aa20bc443098e18da1cbc5a9045e0c2415d81ed0002310c07a84950b1208f40238154822304441cb43fb8766047a140c0ab05020e5e117830f049209fc15082d986e2105a13fc5a904fd0a0611180ab0223310c11785a900020c3c24a8249047a044415d82e514c20554600827f84fe0a042f142bb857632e2088c44904b204440234223844602ac16c89ab0156078c187849502aa03f408d82c3131d0b662a089a90a820b621c9c39308210b660f1830f092a055407e811b05862632111c22303ff0a5c0ff4223815604d618781e3045e16a40008c43092a05540a98249047a045c0868137072e1a5c0158ca1175614d40fe828d04460f3430a82d9016e13d40b68370815704d44d080ab13960fec4c28541139208bc187863b0e9a26d4607867a87f704d461b423184622eaa17cc11b091e1b6209ac5b901560a5c09a42d38b522b645bb854f067e178a09ac1350a8202ac1108485135207fe11785a903c20c2c11e80f50b1214040ff83fb022e065a07ac30b01e904d62a081350da1063653b885c826b0c3c11781350156088c33d822108fe121c242818d12ed088e12485fb044504d6055813506aa150417082d2826b0c3c05581350a820b4c19f8ad913510b4e15b86c5066e26f40ab8cb7135104d6575833f026a2b642ee8808826b2b6449340ab815604d44e5854113920b4c170c35506122baa169c54113920c3c49c8aeb067e177440b4135815604d416989d30b2a16d424289aa85a70c3c575833f0dd104d62a086d1061e02ac575836106be16a415b822f05fa000409a824909fa2eac17086b30c2a2a7c247858f010611841ef40f5800216a411782490a6a0a7414f855f01ea0d7405b40f5800208fc17b829f026e02da076c21705a502ae07a86ef0da60be42d484fd01da08bc18485350a9e2ddc47b80ab10b903b600080ec8ddf16e407a42f985f21bbc3cb879f0daa1dca17cc909128219e43e440f58002272c4808541139208bc62185a909fa14d42af856105f20c2407a83ad10d602ae0558c8c875b0b940e642f99202000417c83ac8deb2aac1a546ef8dde29dc47b46ef94ee19e449346e995b226aa1d6c86b191a0824627421f98720b8454f40ed839a087c2d484fd188603b417242f9855e0c1417e83ad05f11b561498cb28da71504368ca77135116e653b89aa83df07bc2dc46cf875610d427d46c9863a00da0fbc31d03ed074e0f681d28d770d3460d84b716c6055c52e46b183c6064201bc1e70c4a00dc382460d8abe158405b400d891600320fcc28103f103e6306811b0916078c27880f9032119be14f866e819f033c045400f801e1c2a355c00f0da51a8e00786ce860f003c1834047801e011a08fc00f023d00de0078036801b003c0064697801e2962177c00f05dd0c9e007832687d3003c1f44693801e25ca337c00f19d50c0e00783028ccf003c5c6464b801e330a290c00f0a41177e0078b7083bf003c0ef40fb801e03ea205c00f08150a6600782988b9b003c6434403801e32621cbc00f12e90b960078c4484ef003c5bf4271801e17320fbc00f072d06d600781b483a3003c3c840b7801e02da0c7c00f17fd00ae007802a8227003c5fb4105876207dc52a409d841e17ba031c0fd038601dc0c74059801e1b3c172802a80af043c00ec00f18dd006e0078215188a140c3694019801e048c089400f8032003c18f80ad001d000e13b8002801f018c00c876d063a) (ReplayFast.packedGroup 6 0xf2435c854701e6267c5448a4b062e0e62079c593067e03ca07ac2b1066a0cdc12885190812054a057c31500fe2f4c0a380af071503ce2d880970b9102be24c807f062a2f4c23f8c0904120ca402b8503004e00a45e582b102160a7c11a8149067e0d6414c83c9015e16ac30e81730676090c07986a70bae19c2079c6170bea04d429440af8c1a14da04bc5290a86173203fc31500fe30a40878087042a0c3437d810b012e02bc01580010d560594390875709021ce2057c09700fe021c18a80f3050601fc043809701e606bc0118315070617fc1ad80b707920fb4057873281e7310c011829d053e08d42f0824d083e02dc39983c9015f10741ee4097862a01fc614810f010e0854157810b028e04fc057802b012e08d41c5409785fa2c6404b40af862a01fc61481470716140c03f8023062a30a409f847f061a1bec07e8087055e0a5c14e829f046a0bdc17e824d0c8e007c2c884af016e0f241f683a90756158400685b080ff1c6418a80f5027203d403f831505a20b540858025005202bc1d68288815f11fc07a86fb00fe0c5416885870b76163416a8209021600942818027051e0a7414f82350bc203cc0e181db028602bc1bf84af016e134c1e483ed0cba1ccc1d4854f075607044cf82dd09d2234a0e0c5930b621adc4b3862903821a2c2b841c18cfa201207ac10b00fe009428180290df60c5411982cd0bfe03d41c1838b08f2051c14083e907420e6c1eb40f58bfe0a7411a85e101ea1b840ed80b707920fb41ee864b0e6503d659580fd004e00a423f8149038211e402c828101ea16ac2bc40f58a060f2c29b851f0a9e0eac2b0845f01e908ce085807f004a00a418a85ff09520a7463284bf0dc2076c05b810b00fe009418a83ed0e66157c11944bf862a042c03f802512d2140c2c680fd08fe052419f81c1003e11e414084bf062a25a42c385bb0e761cf64cf87348e771bec03f84a9053a0c544b48587021600942c9873b04660f2c29983d90a9e0eac2d8854308be261434c89768e7714a46184737870608d417b4735952a17221e6c0b7031e0f341ee456188be25ec3d68983082e23d2254c31504810eb61e58b2d017e158411a84a883ab1a1c0ea8058815708541d682ef01551cce281854c895f2f64257473187960e7c1ed4531847e14c41ed472f931e17e44df467193b2271c33889d08baf1a944b78ae90f9d15161d8899687e70f3427e83f28a5714f42a187cf11ba2714336890e826b04d4295853d156104d6295853d02690e961e583a518cd107e20f839b07da10ec1ea436d8f962704485866d11b108ce167823d056608ca004cb6714922a1c5718bdb00122f9a0bbc177032507360e68c0906d9147e29c85450a6d12a6648838287d30a64254854d07d20e2a28ec5d70a3a147c5d945d79696146c5a9431798fe2c0c5398acf178a2e140d185d681e70c5c07983848e5730a439542dd97462b3c16e8b4e8e5b0dfc374472b998a0542370c6e907091aae18a8bc08c3b0ca415886aa856b16a4650413985a205540a882b503b604e2079c2d101e60532144c23f05120e0a278c61d13e9106e20d84f08bdb26b426389c08a532f8c4d284c70a5111e605a8c7a83830704370847889eb035421d43718bda2fb41b884f48cbf247424189268a4f149c34b8692865b195c32f8ca282b322543c28883115e05641964729841218ca38fcb7b0b651c761d583fe8b6f16e42db461f929625321d3cbd7074d0bc613e823280af0ac402b41d38c3e074a079c2f101e50b9e2ce82e68ccf2e04333471982320bca29cc3a90b0a14e2201c1b50321029e1a28ba4814b029c05243a7874e245a012c3190806009238bc5b904410bce18e82f288c3077c230471586320552012c521004a0072389c1ed00aa0c5c374435f86be234237cc9410a7e2512374c1530cf60c6a02bc31900ae2f4a085c217023a042a35bc6f90a821ada2dcc6e90b7222c2374c4870dd11c36468848711691c2e4e5853f139d1be63e6853f0f9106360c6886a8def0a4c31446ef892a0552369c6ef0da6213a377c48710991ba624288ac8dbb003446b853f11b51b4e2438b048da307b45c946b391a21214460467d9522116204ac00d0c2a121c46840338066146c04a467b82aa03a40a94675800216145da81128c830a9444746378452178a30ac00d116a150c45945fb97f6150c29d45f1891e0f7a2f1c11308c7123c232848f08c6047a2e6cab1026916e624188ba8b3f0f741ef83cb076d160e36e85c882df05bc259457985de2f7c1ec453b954e2a72295c52b097a268a230c319023232c21e7c53f046d048e5918852803f007c0dc83cf05a100660918217042a0062091c2cf05aa048c20140198032100c168445b919e29dc45e4223863a0902002c00504450fee18e832687ef186c1a285f0872f0c74068435f94ee2302193c11b05e707842534149828e05241c242eb81460a8211dc24105d608ea172c64110c109fe089827e85a7028405a843a850317a460b843a84ff047c660427b890e2552134c837068620fa126c30b06ba04dc17b422b814602cc0f84223849a0f7a100c39f005a0f620e9c48f06960fec1d741cf8766173209acb33136904462458ca881eb1b74134408586be0d8405b40478cfa1192006c04701ea00ec042854301ea14fc4a289af008e000409a8993001a)) (q (ReplayFast.packedGroup 6 0x62022c025029a02fc116855f03bd00de27f85388063007c00483db07ba0094022841d078a10ec02e8241013603542968019073e0b340cb402583f2158c175816280370024217807500320e6c00a842300360e6c211856305a60f6200dc0bf07b208b45f68460801300941948057056200242618051012a009460480090986017c2d584950652015c01382b1003e006c018803680bf009400484950652015c158801f0e620f6c1ee839b087210dc02e822d0a5a0f3419480390061017629b8055878a08fa028c3a30749002605680250652015c01482b1001204c400f805105a608fc06b82a080a300941948057056200242d58200801302b4012832900ae009c014809500ba04d4012832900ae00a404a84ff00ba18742c8849b0796306400f808d17a603f4604838d0562167c1ec847f028e04fc1d5839b0012017c0288cab01b214b401c842b096e117c2e483451236042449040518a2a015411a8c410a6e0cd414382a101721954028405f88be185445b405185ba017c02883eb0c8a18fc63f83c3199a13c2004c0250652015c1e583d907360eac5e980951832167c0a3847f005213fc02e861d0b22007c04680fd0b62002465580d90a5a00e421584b708be2cd44914009804a306400f8bd301fa0ca402b83cb07b20eac6048029012a13fc02e861d0b22167c23f85b1027e02341588055046a310429b8335050e0a8432a800908be262c4cb843512a50176012832900ae0f2c00f8c1917a603f401382b1006e027c0598055006210ec655847f07b20eac1ce839f067a164402e806108be160a030cbd301fa117c2698071012e1854030807f0ace15945cb407f9302262453c892080e3248c1a288b680c3134c04b8bc480bb134c2d8899f17d22f9c29780ae8073113c343825102de02da018c0f503661ba2017c49917e1009601784c30062007c04a803904de01c403c805d00020094014806080f3242c4eb894318fa2752038c01f06ca0254046803904de00c41b6805d12ce1adc5358081103a1a9440d405d8c5e235435288d6806300bc03f801f06ca025401c84950b3e10e4055821502160b4407e810f0062018400086cd014e1bca018c4fd00ba047401883ab157e117202ec8f30f5225fc33688b28073017404a802f00fe007c261803904120854075806100e2152403c406180c20092075c0eb0a56259c07783b10a2213e43e6890d138619b446d40ef8d86265a075c5130a1e11b42ba857d095616c407580f68073017401c82ce81d711541d880eb093a12ac31788a681d7164c25585a1115501fe245807e80bb00bc077807f012a007c2cf843901560854075805d076e00941ed803d07fa057a075c02f01de025403f859f003e10e4055810b05a2043c07e82150412301427e80eb023a00c41d5840b0a2614442bd857d08ba0d9409781590272260c47a866d0f5904e62a18ba115fa30c424f89808063161460283db0a620e940188c6507e504be4718343068a220a08ec58f0e62114a085c2cd0e2a077439540ab848202ac11e40f78c5e056203fc12100fd03be24a802e812b085c2f3403985660904178823c805f02b401c8af70276085c10a8209003e0d9404a80ef005e042c077805d06da03dc1e583db075614442ba814881ef0db4338852b0a261294255402f805e148436b87570dca193c39c402f804e01740ba899f09a6050c5848a3714fa051c09f80bb005e2c9456a819b0c36194a04ac039042e085400f8139021604ec01c8215042e03dc02e80950a7604ba04ac13b0072085410b8139003e03dc104812f012a0f2c1ed83ab023a144a04acc330a86025437c83f70e1504e601c80f7042e085423f8593025e148400085b0825f164c2d8805d023b025c39a405d804e008c02e40f7827600e410b82150412007c330819901ee042e290844d196903de0d3826f01ee08dc085846c81ef0f2c2cf83db085a0eac27d85130a22150c2bd813908b22542030c02700bb0fc43518194807300e400f80ef059e163416a811d021e059201cc13b003e05cc16782a30b1a0b5408e810f01fa054c04680f700ba00e42dc85fb0c5d00e61b28b3f160e29ec51a8039009a018405d85db18ba04bc39785931862171c2098557066104be0bf82c308be17e409783b10c26228a0bfcbf902b1017600f805d044105ce16782d5023a043c23f858d0442007c07781658e7a054e0ca807507e200920a1c99f09a62c245528a7d02fe1edc55e87bc82770484247807e821709bc1e780ee815709f4150407f8dc60b4202ac0b1013e0a8201bc1730779007e18a807f092a00dc02a813b06aa007c0f6815305ea199414e81bd039a1b44166833f021619ec37d80ab004601d41db821307b600f4018854f08a612c425b85ca827701fc24a8712815f1abc4cb89d7158e25c203fc31500fe30245e980af06aa165409d873681e710240788152815f01fc19480570a06009c01486fb021602bc21980f30c3a16ac09a859e81e71bec07980af086601fc18a8c090652015c15880f5067e1ba41ab837f02c6082439885310b220eac0a18149933e17220a1c53b0bf6144a09cc963090e2542079c0af086601fc19480570a06009c014810b01e618742d583cb07ba04d6277805881e702bc219831500fe2f4c1948057004e0ac426980f50dd20c6c0f48c5f06fe062c14c833b0802) (q (ReplayFast.packedGroup 6 0x1fc0758543109101fe05d807f010a0824319854301dd01fe042807f01760824319836f01aa022a05dc07f01d6150c2f5877d017620ba03fc0eb017e03a42a1889f00fe022a074c0bf01d6150c042820901d203be5fa864d0d6503a607580e9017e021410480010d0619340fb8614817f03ac2a1884301d602c405f40ed854e1902075c729010903a66198543010a08243be864d0f19021604280e901d6258453b895681d700240748085108e001404280e912261e8c0758071114903ae316834501fa041c4a7895704b22af44ae40e9801201c407480eb01de03cc0428a77119e0a9407640f3810a03a40c640ef810a03ac07489a10f662b8445e40eb800a0214074892714ee24e2074c07101d1029615e80a481d303bc04280e9044203cc07a80f7054a03aa07bc085065a03fc36586c711ae1fa404082930e4a17740b08265033e071c1a381f5049e083431385d90ba632f41f183bb08621554265841481eb30cc45e8c9f152e159c4d540f3986620b464f8a970ace21d2077c08501d21dec042878b054a1ecc076c22101d70d1417340e981d2003407540e9800a0214074884081d700140428b5d124d03a644d82a5124e1bcc110862d08fe197c17380fd069611941378931087a1624225846b076a131c2508ab304fe0f842a782530a99036622482b903a502be27e8692810b01c40428009186602fc06c80e9015e2bd457085430ee902be2a1853f0e9e1d4405787c281d3150c1af40d9800a150c0d540bf8a8607fa042c009010a30cc2a188490a8622a43d280bf12a201fe2c9807e817f1bfc4ac4085810a00246198005011602fc2a1859300fe1fac06bc20f01ab0b2c16280fd0afa2f9434d40bf8a86001428a877d105e210c05dc6ad0d5202be1f2834506e607140e38367186209b420986048117150c2c9808b0a86088405789210c2a1eac38d8345193e186c15282df152e03fc1f282e704da104c2bb40af8762186456f84570f1a290c04fc5070c99022e42a83b105c9021600485ad1866150c36e87230d6e164c37880ef00ff0a945a0843d05561932032c4f918a90016619822108fe164c00680b5000a0c7403f8065090a08f410d88bd054a18b417480fd0255019605a8065000a30cc110807f063a02bc045847f001a1efc4b08817119e020431680fd0696134c2e68a7280ff00240c64005816a0884619853f0b5e150c000847f00ca001403f831d044608f4057829d0452074c29484d31862171459c8a73145a0cfc13c854f0a1602ec66485c30bb60ecc303811f0aba0544093815480ff14fc2a1800d00121c8c46d8af51041019605a821f016a0194619800d0a8608843868af50109019605a800900ca150c43788551092121c321843f10c1019605a831d0c2e002423f809f04820a3c54785730aa210b4091823d0b3e0f7c0098065045e01fa05cc4f90aa2149205bc6b508de148a05ac071016307b418e84950dc1009618e81ed0916009433f40af853e0902052c505040d01a60d18068813f027c42440a18616165204fc86f020a215204dc1e306e2065a046c41b09ed02260f38610810f094c07d4085900a1bc43ba407f82aa06c40a8407992a60204403405d813e2f4202cc3950821015e403880d0902206200ec01d12c9007e00f88b680732a6c4c8401f803e230a01bc80d0102256a016c9cd0f96072c4a1401f8902234a00ec48112b50026004801f06520ac402e83050b5208bc58c8c29010e03a410a82ef003a0c1c01680368063262c1d88964803f002400f831900ba0abc2d4822f16320ad407682bb026e02941b48697051a14d2017c48d157100260178319052e0022017c3190012002c01880a1005e0c6403c8bd301fa302410b821504120ac4194807f00ae043c01c8243015d00e60ea833480630c6403c8c09042e0ca410a802f0d462f4c02b810f07e2016425984cf011a0e042a38251007207ac24a84d0805f0c64017807f063201e41588c0917a600c412180fd04120284057807f0632002403c8c0901420ac45e9803104a2090c07e82090652026c1d58057092a0b64058808506c20f2404440af813602bc0a284a5015502c61588bd3006203cc531409b813625ac3e58ae9103d028618c8c1900f100be00485a7005d01e618c8009001602c407e80b5003e01fc05b8209014201e205bc319010e002205ac12101630c646148008815726b44c884bb1399028604d814509f2028428740a78a8a25c2050c14512ce14f42a2409b8a2215ec27c845d1329025e1da82fe812b00342d9408d86660752044c18f07a901fe02e8071801a30ca030c4f90a49017e2a88bb680630cec01885a480bb0c64004405181020982022c33506d600c619a81b90675009664480d0803300641a6834511c1006644083431125002600c80090232078c25340198012170400c402382da113c1f884b2803702d455b40198012006400d8009004a01141e48015004e008c014873304aa02840588030804b005401380230052006c00480250e66095405080b1016a00c6044803109b60162012c00907360f641f683f1004e0c0421d809f01aa05da00dc0090036006612380188037006c00f83cb0049011603a83a1003100c608c81d6803700c4004842f012a006c2478051076e008c004842f0232025400f80450a322e42028c58b0b1a0f641d4841d084e) (ReplayFast.packedGroup 6 0x9dc19d406b813201c4048806b0182002403e862b104d01f6048859300fa2bd435d834d025e2d6441e40c190fe2bd40048832812301ac619800d00120884048811f090a0fdc4424091844219dc30184e10c5604ba035c59300d6025403f406b801201f400b8091186600342a180c100d614a4468861b127501ae53b806a818330cc2a180c081231124011816d0926048c13b407d801216b403e808f044101f60388af50e2d01ae57a88c080d30eac07e846a80b30024043404d89d6139c0e1847f032e11ac03b871c806b150c019401991a2150c38f40078982167426f8a77003210d434c85510aaa155c1f384170b92193c2758481069e0d0c0e4813d00d6001c0ab832502fa01a402c80e7087a11141f083eb096a18e42fb870f0dd61d0c08c86be800f130400c843509be167434c85550aae0f9c2e4864f09d60d3c0e4813d0aa201ac240847f082e05e4191800701ce0ffc0c383e1075600d41c7839101fa037423e89fb07d610f4048863908ce12d438785f6800f130400c843509be167434c85550aae0f9c2e4864f09d60d3c0e4813d0aa201ac0bc832300fa0204026800713f60244505405988fa01642c040078352318465f800701ca092c197406b82f20c8c277865500d6136c210842501b605f41ff8035071e28fa06dc0db029a024458683931615053656e839315b5036e2398c611616036c0b8406b837606fc0a68ab5009e03746308187000e0394040806a829b05e40bd817d00d22a342628a5282132cac49840d98616042200cc0d91656036419184c10b3a1724005801881b329dc3838b270c9e105c01988ab12be032406c8952813f0a942c0809f0c5d05261a28c9f06ea0a5409841478b322e9a0a2c5010461021e060887c80e701cc043414394ee047a098c2a5152e186c3268c11082606840f9412f90de04dc41f813110da04bc37e882a825f04bc0058870826f04bc5958870826304dc098883f0fae21bc1c48c63105504de098886f0a9e20fc09788710fae2a5c41583110bba0cfc5758268826304bc2de8870825f1f5c34e86a110d604bc415807f01de16640bc883f068a172464f85c702860dd2097c00d0b66165c42d412b841e060208fc901023e240c00488370a861b043f9411f920a12641454037806e1eda067c0cf0fd9047600180ee80f301e404086ec821b1f6c40381270c31040e1ac838682031fd41a187fc81ab147408140cf826e2362064c59d098210fc2408a7118562d942e285c9033e0324203827901ba11ea060c86101521d2442a40a990c202a453b886e815321d404d813e802b00a400a821880231c8c00840679002019c06780a912360c34033c0a912360304033898b01de2612033c9890152246c033853d1309030645880c10c5e262a060c0a912362624033831f0aa2057435240a98012213c05488b115ea2612054c0c111e2033c4c482930012213c1b9833f0626261c0548984819f01c44c540c18182323410789848183002442740a98a7a17bc1078800813301c4077404d809a30ec6364035809a030461d803518d9023e369811c80cf16f44c3403d80122142019c033121e00f44a389d910460a4c4ea800910f631cc12f837304860cfc59840338066323401e89470686132403382571045019e01e8cb3128d012e33b81c301a900f6411800910f600f446e8af513a900f6001890f007a0a5c43d8c8d18e6275201ec00910f6000c48782a70f9e0b1c09580fd091e0d2c4e28417136100ce004887a8043089410280448023048443b40058612002408081ed000a0084008862504320e2c019803d010a19ac3b78763094a1da2019c0a90472135a002c09906ba0d6c0c7837c80070d5418489e706120d541c281e106aa0c241c1830d028a0c24170800909da09441298067000600145dc80cf14e6023c5b983f5177a04c41e88bc5175e012c5e18a2d00662ce2047c96f0d6a25c2002c30d0006019c15b8b9d05c213b4128825315da1af404781d10cde1094004812f07b2118c1ee83ab023e11fc086896d12ce26cc1f389a68007019c18482b7173a0b8400681470d7a10a43378425019e001411a8b51145e2f1c5d8800314e9051e00683091785019e050807115da070c25b81450012055c186836f133e07940a4818500f2051c033884a8293101426087b6828f060c0408127824e1f6a0a2c54b09d9050e209826d03420a44307413f80e201fa087c321021d04162fe87ec803b00744a9407b80f60412021c043027707f4004821882730a3c1c14137841e0024418413589222abc2c285be826310742b1412f939a27544d68b2713ad022e25e808a825304a4109409b9752026a095c995020e1f3a093c807020e1dda091c1250e0611a204bc125012d048643e853d10f5047e4ca899712f62c9c4c54109845e0924126829f0211047643881a510ad042627e810882331244613410f89223012086c10d0c16208a086c0930c1621ea085c27b0c3d04262d4822f0c1a14d2082c2b70a4d03de0e78302813712245ba811b076a026a009c01302d604345c840f58d7a1372077c07f01de03ce24a86c881df30cc2a1807f07f62fec63540eb82d204340c840e998960e1206acca3081e324a007c16d04d6010400740bf8bbe094c33340bb8b6616642db408b89821eba03fc009011601fc042820901d6150c32688a88117)))) (q (q (ReplayFast.packedGroup 6 0x236432789ac8107207c191829710ee0a9c64680f512860b8c041837281eb0a5c4b58877194603f44eb84350db211fc5b289ac81e327341b7833f05c60d1446c82b70d8a0cdc5f0800a81df328c48540e18f9603f40838259132102f64a18343157a26b204bc00910ed02564958095124e02f429e8096817b0254004883b124e1b9c04e8061012f1d540984095925a249c619854312550236067820f0a0e168c406408b989a04ba041c2570655018e03188d6801700240458b2b012a0234005883d0116126400589250b3a225c0418321180a04d449983a71505023600581090115002e004800b011a0254414408d8012002c4338c630fa9002e00580b90119002e045800b1196025c462808b01c2232408780bd115d038604b88c50d6a130445c409781160c840418497088e301425b88cb0d6a2322046c09701060384045808d0b9a186a046caaf0b1a12440f180f9088e023407a40e181c201b407080ef163a2672077c0ef00da26e2077c2ad0115038604a808b055a22bc46280bd819222e204bc8c7012b002c045c09500e2025404b89bf0bd6025c04588cb126a002406e8866812f025c04a800d0a86231c0048865011601b4498408b8116038447d80bd136a02540778096817b038405e8005118d02f604580e111f6002443280950b260d340a385b5017a2662077c00d0ad1038604c80948117022c04a811d137a025c2a089be8117025411082e101de020c23f808b136a121c17c897e812f30cc04ac00910d2257c4e08083102a083c162857d0a220eac1d88b751305022e0f38705182a025c66e40838116020c4e0808b010602543de80e1138e04ac40a408b855a022a070c0090116020c1568868812b02540458083055a24da041c0710105036e34a80848173036c06e408b8172038404588fd012a24d433c87ba8117025405c808b01c223943cd80071249022e07080b90012022c3bc8835000e2162045c0e1017202540788793024a1ef40a183650686022c26983211745050e05c80e101e2049400587bc824b02e407080f10f260d0c56c87ae81e3072c078806d0cee002c44340f1839601b433b888700e223fa070c009025e025405c811f125e0cb43dc40b9817203c44dc8095125e0024036812e81730384078812501720254004814315c220f20a1c095054a2b8449a86890286043c4998b27124903c607080b9118a025444b80f11195049604a80e1017204944658077138d049604a8125126e01dc44b4125824a0d140aa8c1d1375055604a8076824b2314078cb1f0fc9038605c878700121de404a879b00da1eea05cc2b700e202e43de85a7024a038417d80f1066d049619f80b9012a1e6c09285dd0ee102e6092809500e205543fc8071024a05544078071024a05540e588151022169c1ba833f06220c4c34888130436166c29e80b882ab02540048155025e2c7c41e4155812a05740aa815882bb24dc58f89ba82b300bc0ac8b1f00ce041c56b8ab882b302544984155812a2c5c095813d005e24da092c0710016271a070c3110f7902560aa81250b2602540704155861a0382092c9c7102a002443480e11382083c2528c8d00660b8447f40e180122cac0418869119a2d344e0408380fe231c004808310c902f62ce84710b9101de16b807f010a082403b80090c9a2102041cae7010901de2cc85b3193e2fe41a280e105ae01fc00483450b5a021c15282e71355018e3f4889b052601dc004882d01060cfc19b83390546090c39282c700c60982041c89b0bba1fa203bc7e900ee00244164077986605b4463815702f20a4c2c986c70d9a0dcc3928221067e0d241a381c308fe020c121825304c201dc05e81250c2a121c220840d0231049607b8125032d020e19a833905460afc0b38725058e08840e180fd08fe020a076c3430cc60d9a072c5ad04de088404389ab11ae03b417340e18ace0d9a01ac53d006900e629d803881a7034c0f840db8b3613e45218a970c5a0d1416f861b06ea327c070855b0ab211d406d40618aa2166c2e3856d0b8a06b4030856f04ea0392036c6fd00d9052607e86b082170af43844019803230940a4401d821600720a9c90b041e20e20a6c37b0e59052629d85b48117022c36f41318262052403880328293002c09840dd952e186c2098345054a0dcc1ba864d1822031c0d080dc8263052449488bf068a002442f837306ea031c0984149965600cc04c89a8827b04f44918071028704f4491891d1242150c3178894827b04f43aa891e827b245c490891d0a7a13e41908499016e2f02035c68100d61d2a036c06d029104c60368130819301b4064411980da183a08bc06d0535040e03685d081cb01b40ce40dd80da07ca06dc06d0aed031603685d4818701b42f940c1935a26cc406872503860a4c095820f0f6e0b2c13280fd00ee065a05dc0c509d5027e0408a80812f059c08181910bca064a048c84b0efe02043ed407d80e20062039c117005501b6004806c803303bc00c806b0ff629dc077801900d61fda00cc06b00321f8c00c806b14ee1f9a00cc07f00fa0064039806b012e024440784430012166404f812e812f29dc0484073970601ca048c59900d60b6c405401980d600643f8801900d61f8c035859915f6087200cc07d00fe01ac0a18a7700320d0431d8abd101d01f606180ba80e7025c011816d00e6) (q (ReplayFast.packedGroup 6 0x5441da8229063a03dc0f8413581a60fe40b740d386a6047403884fb00d5015627d80ca805f00bc1d58033001e13e401a800902d61442017c055005e0f4c02e82d308660c8409a80d101a6058a06ac02308c9015602a82ad001e00d406a81330012003c05c812081ab0b5c0584055831200ec1e983b503120f4400085e3157200cc113830f00aa03520c4c2ad001e00d4042409180e2021c2ee8071010e0a4c048826104860cfc1a1834501d6138c074418792da03920c2c12f0276023c538400b8962002a0c1c4b3001506061f8800a82ff133c005416d82da002a0bec44f001505ee228800a8043080c113802082f32af409d4177886a04720bac0350c0204ba0b9c0ef0396031a062cc0b018905c615382a5013105be08e820f0249057e0af84a280d3083c165806906a5003600686da801f0034007408d801a02320a9c00d02a5015e0068056803f003400f4091801a0242060c00d0181033e00680ce806f003401b4079801a01e2086c00d021904060068100824f00340934105801a0412019c00d00650486006812082d700346344169801a1c42018c00d0061029e00680a682cf003432c4165801a154a0b0c00d1939057e0068b3682bb00345a34159801a1a320aac00d0ed50536006897a828f00344d94143801a230a0a0c00d11f104fe00689a6827700344314139801a23b209bc00d127904ce0068948826300344a94129801a22aa092c00d0ffd0476006884a823700344ad4119801a2452088c00d12e10426006896481f300343d340f5801a1f12078c00d0fa103be006877681db003442240eb801a20e2074c00d10610396006885681c7003445040e1801a22da06ec00d100d036e00688248197003440c40c7801a1ff2061c00d0d1d02f600689d0816b003446940ab801a23ba054c00d0fe902860068910813300344484097801a23d2044c00d0fd9021600688de80ff00343d0407d801a1e6203bc00d101901c600687da80d700343bf4063801a1eda026c00d0f1d00f600687ac805b00344cb401582360132009c333155900360388013010a082400a800d00ee00b43c588d70fd21bdc45240238892002a00cc2b70b1d004e0118015001a004c00086f30d0a1c043ae806b05261802009c0130c760062009c019002a00340118071182630cc3a68b750b5e173422583b500261722011c09b00310056038800d007a021410480b5002a193422d40158032003401e80b500120214104822108fe0054619800b026e02a43ec88470ef61a7c2b38628802b008c00c8085167a04ec004801501c609dc19a85e303f60c740a6823e807b0be400c402380e202c400c800d0012008c272812f023e268455e800b091e1bd2011c019001a002418e8327010a116c1048a7700f9006600680231006006448e807111660d142ee898e803301c4058801880730c2401c4023803201c4058807f00320224038800d0c1200f403181e301d6008c005844117f2197c1a2859301ba171c28b862e811301c4044800d012e222c46b889b01da30ca04bc071001a022400480e5036e003401e80dd0cbe2fe2044c071003201fc18e81e704e607bc07481b901110066038801880ff01fc1104083892a1b4203fc03d001a120c03f80db007b003401e8009001a050203fc7b3020e25da03ec64d10b90146256800a80730d544f3400d813204fc0068039027a01c400485ad0b26014403e82db010d01f6360820f0c9a1852028c7d301721f8201cc09b00f9003609f80090b5a01f40f18c33001a150c04384950afe03f463c814e804705b4011810b01f100b603f80771135004e19f80bf04dd003e01c802d001e242c07a88d90c9200b40288943002617b2028c7cb012e01444c88107001e03ba028c7cb001e242c028800b082e26b2028c7cb103e00e40168943022210b424583af075613ec4b54039801e242c4d680390016014420b87ca80a327340078083121500e64d689cd001e242c04b82a70c9e03244c88449091e315a007c039001e002a01cc0390f9626b4263881f005a250c2ce85c9067e30840ab8339048625ac18e813900a100e60168943135a167400981e101e6002c0168943139a2d6419f831d070900b601689ad0bda16742e4802d135a00e4005833f068a23644eb8b4509b200ca01cc02d00160dbc05e890a801f002400787cb10ee00e40508991020e02aa050c48f10ee00b44a1834b01fa18b400188d8807300b44a181ed014200b40588942805b003c3e580c7005a030c0e1800910ee00e4065899115be1a0c31686350756082446c847f061e091409486ee8197002443b802d00721d8c224848b008e18b446c830f0596082433985e28187025c063802d001e1f2c01c818904ba207a01cc00f01c100b6191836f001e1f2c3af89cd005a03c41a48347135a002443b84c10b3a126c53884eb0b8a11fc01c840706f20d2c07f80cb01fa030c099865a81e3003c4e68c1d0f95031e485800f0f9600241968876801f26b400989430b3a03c4063890b001e0cfc1a286c511b1003e0b687630b9212dc176826b0b1a0cdc14283ef036a003a063c59d0026250c1a185c9099a132c00989430686137c2ce81790ebe0dd41b985c7018e09b408c40f1935a004c4a189cd01e2326a009c0f30ec62734041890b02da008c08581e1002603e6020802a81eb00144a140838106) (ReplayFast.packedGroup 6 0x53459386990066153c17084fd01c20a941648031001a0b040168079003a039c3288262802f00c40204007800e003408f80970062005a006c015001a00e4160801501060b2c0038153015100360588014800f0a9c00382c700620054041800c800f00c4153800700c21a240314007805a00f4003814c809b00c416080dd024e12ec03b4031806200b400784a50066002c00a804d01b200042f7404d82e2056c1794031802a03cc005800f041e02a406e80cb00c201da016c02d02220024043805500620284153800f02d60b12018c00b01e200c40a34015809a0164007804d002a036c0788b170059013602b80c7009a005403f813d162e003a02bc05700ea00540268041801e1a0c020835280af01d400a804d05820824007820f024e01dc086806d1856142c28480cf016e015a03ac04d002a00f406e812b001d013602d8009002a0242025c0090121009e14a81c706f10056004804d004e005405480710202012a026c0c7004f002c013805b003e04e2013c00b004e0134149837306860584055829306e60d0c160800f02a6043a026c02700161b5403a402780b2002c05081111946009c0264075801203aa030c64f0191005e00b84bb028100c60838aca803b04c400e80311855015e122803280ab0ec4007404d805a051c3578ac3001d0116107800e808719340944041807a0ec407c403b809a01b403f40318262041c07c402b819e04141a681528053002405340278016020c07e81e30322055c05081330cae0162010c683059600b407e869b07560d4c007400380060b0406d800f041e3234050800b02ce00840668af7004e2c52010c2c101b60444078808102ce02f40998021005208ac27a848f15fe307407182a3067e2c0431e402994b6009e18780e28043027c016400381b6003c01080a10006010a010c0db003f18ac007401b80aa042200bc07d020e025a009c0b3025d002e004801f0016004c007801b02ba028c03a833f0886128c0ab8041066e070c2c682b70246017c00b803a8037007c0058013002a003c0b680610082070c0c2820f002e00c41a9401780ea130453884eb0d5e10d400e4013802e2e7400d80bf067e007c0048021014605b419d85470712004a00dc017173a002c00f8009004200a4013801b00c2044c0ae807b00ea30840ab8bba8037005c010801f0016310c1e5802b00260cdc0ab816d02ba057a009c01b18ea004c138861080570cd461f8044802f007c00b8277005605b407d402b803e0adc1518009002a0294007402180120084104800f0066002c10c810b02ae05b425280bd196e051a010c05700422e0c15e802a8043007c5ce80210057007c0048033001600540078057022603dc06980a7094a00ac0b740a7989a021a02bc009001e00cc27c805702d6029c2884057803e00cc005800f002a00d403280ed023a0a4c0ba402b852600d4300401f80ae002c001802b0252050c042843516ca0fec00f40578016000c05a802b801e005457a8057005502ce0bb80868057002c0078009011e04ec0b4818680170024005800f01e602e401581570166028c19f8b45006603dc08a84430181045607b84a3098e0302059c0b9001203cc0058015001e028c19f805f066a083c3268243016502e600480f30016005400782a3056e02960518aff00bf03a41a280ec80872bd4042402180420292008c0870066004402f402b801600ac0218115001202e208ac1e703262fb427940b9866e0cfc051cabd00eb030404a40438676010c19b82850082079c0ec8c0104760daa039c20f02f100ae00586bd03c618440518362801705b407d810b00562e7419b833b050a152c005818302fe05ec0398402805705b408580fb0b1a0afc0c180750056078c020405b801203b200ac0b9018e036c00a8077157a2dbc19f83450aa202245a28032802b00240388015018605b4092805b001e03741d881490c3102e60798015802a03740658125001e2ff403b4015802a015e00183fa802b04940638165001e005404480b90033002403840158196006403084bd0029006600780db01ba0ec426a80330b5213f400c843d00ae1162087c3b106a503ee0be8181030503de0638133181a03b2071c085010e05ac32640d3817a032c606812e8183030409d40b3810a2fac07140619706016e0b680230306042c091818101f5002e0b6800a807704dc05c80b4804b003c0418009004a004401a803b02d6016a012c009001e020c0698005001200cc03080710106003c07b8623004a02ca030c083001e0dbc2e7815900c103de09285cf0239034e06d85cf010d020e07e808281670394606802c809314cc019402f8092043c0174049876a003c1e8802f009210b400083ab001202cc2f18145045214dc05883c50e4e034a059c09b009102360b8862080b72a8c042404987a20ed40178675001e0f4c1e883b5005e10b400083ab0092046c004813b00b603dc0a2814315ea01da02dc06309f601da024c04907660ed41e9800f005e0eac02d84ef00a20f8421680090e9a04d202dc00f087617a427a805d0002016c057808d016a002409780b9072e04da046c05d072e12e463a808d001203b407483f702290236221800f011a0d4a024c02f0832107429b822f016600bc20c841d0a6e0004024863681670f4c0598267005e106420e85370166028c00083d3029e))) (q (ReplayFast.packedGroup 5 0x1c0088abd004a01da003c015000e000c00080cb02ca00340b984ea800f004400a800f000e008c2448631008e0eac1d980030186036c2868033001201c4036801a802b001c011874c800700440078003002d00460078001018e00440058139001218ac07640118012000406380ed001e083c003800100fe04645748243189a000400380950b1a008c55e84c700222c44610401386860502008c001012a01fc20b8138800b003c002800b0022004c00a80070282083c1dc8019023e313434c85ef0b0a16242a7851b0091006606b8006802b004c00f801080270004002800b000e031c0548077148e026c06540118032002400280070136001400580eb000203b41a180070276004c0074005801e00040038015000a000c04a807f0266046400480ed013a083c00e86290ace2dba001c00900020cfc007800301e201ac1a1809d007601f45a280348007003c008820f0256008400140118686000419f805f01d62d1400840058002005419f800f018e040403b80db01de0d1c1a48345011200240388b4500a600cc01a83c1077e0012012c00f000e00940318abd0012008c626806a804b003c0038c1d004a04fc004848b00d204ea012c00f000e2af40118c4d00950056000800f000e005c06380770186036c2ce8abd19361a942e48023019600cc00484b708ee122c038801505be011c0c0801b815e022200bc0070036051c55e80168037000400385dd012a2af40118c4d00b5005e011802880272af464d8023011500162f7820b0422009c07f81028003001400980010012003c00b801b01322bd4054401b8012006c0ae80010026009400b8171157a00ac16240258c92050a00dc007002600040048017091e023406a4013801600c4009801b02ca003c107800106de010c21a814702aa02140788699193618a41a8811680370594007820f085a001c05e810901ea18a42f8856b16bd004e018800b00020c7400980250756006c017802d023500be1ff802d006d006e00d80f480270c74007800700ba004c24783ab005e034404981c30196003427540318012002c0008007010e04bc038806b023a1b3c0098024805b326c26080ba80270c7400940258be2001a009c05d091e0f6c068841909e90006009830900120e242a380d900de00040a5825b0185005e00b813a803b008c6234013804a003c00480330026048429e80028027002400980db00ca021a009c00906ee004c0328164802f04bc074864f01d500560118050801b032c2608076800f001c00480e5027610fc00a800f023a190c0478005800a02c2003c007001a01340654007808a001c0068031005a005400b8067007a) (q (ReplayFast.packedGroup 2 0x24000800300160044002800f157a0f1c25084a3068a0d2408080eb02a60b2c23e80df002d003600480030016001c008800f002601dc0a0813b00e63232001c0150022001c26384430946055c0068343068a0cfc00180a90cd2022200bc04f041e173c1a982c5007e0e4415480c5025900560018076801b) (ReplayFast.packedGroup 0 0x183210001000e0568001800e003426384430b3a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20977 : (runProg 6 (evenMask 217) (s20977,get4 s20977 0) p20977).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H4 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1872 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h76 h84 h100 h107 h116 h117 h118 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u100 (R u84 (R u76 Z187 76) 84) 100)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u128 := (R u126 (R u118 Z3201 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have u94 := (R u126 (R u118 Z3208 118) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u120 := (R u126 (R u118 (R u117 Z2800 117) 118) 126)
  have u114 := (R u126 (R u118 (R u117 Z2803 117) 118) 126)
  have u102 := (R u126 (R u118 (R u117 Z2806 117) 118) 126)
  have u86 := (R u126 (R u118 (R u117 Z2807 117) 118) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u161 := (R Z3621 u205 205)
  have u166 := (R Z3675 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s20977 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5270 u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z847 65),(R Z6768 u68 68),(R u65 Z847 65),(R u65 Z847 65)⟩,Z1977,Z3427⟩,⟨⟨Z267,(R Z5420 u102 102),Z267,Z267⟩,⟨(R u71 Z1165 71),Z7023,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2243,(R Z4228 u86 86)⟩,⟨⟨Z447,(R Z5566 u114 114),Z447,Z447⟩,⟨Z1393,(R Z7358 u28 28),Z1393,Z1393⟩,(R u121 Z2548 121),(R (R Z4532 u102 102) u114 114)⟩,⟨⟨Z663,(R Z5765 u120 120),Z663,Z663⟩,⟨Z1649,Z7677,Z1649,Z1649⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z4952⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5304 u86 86) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z940 u20 20),(R Z6823 u68 68),(R Z940 u20 20),(R Z940 u20 20)⟩,(R u71 Z2018 71),Z3505⟩,⟨⟨(R u71 Z321 71),Z5441,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1232 u86 86) u120 120),(R Z7133 u28 28),(R (R Z1232 u86 86) u120 120),(R (R Z1232 u86 86) u120 120)⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),Z4287⟩,⟨⟨(R u76 Z482 76),(R Z5614 u120 120),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u84 (R u76 Z1440 76) 84),(R Z7447 u28 28),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,Z2632,Z4584⟩,⟨⟨(R u7 Z714 7),(R (R Z5796 u107 107) u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1698 65),(R Z7735 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u57 Z3033 57),Z4989⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5346 u114 114),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u84 (R Z1022 u68 68) 84) u116 116),(R Z6866 u68 68),(R (R u84 (R Z1022 u68 68) 84) u116 116),(R (R u84 (R Z1022 u68 68) 84) u116 116)⟩,(R u57 Z2089 57),Z3647⟩,⟨⟨(R u7 Z339 7),(R (R Z5478 u107 107) u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1288,Z7224,Z1288,Z1288⟩,(R u63 Z2407 63),Z4340⟩,⟨⟨(R u76 Z578 76),(R (R Z5640 u114 114) u120 120),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1554,Z7540,Z1554,Z1554⟩,Z2671,(R Z4640 u120 120)⟩,⟨⟨(R u71 Z751 71),(R Z5826 u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1782,(R (R Z7764 u28 28) u116 116),Z1782,Z1782⟩,(R (R (R Z3123 u116 116) u122 122) u128 128),Z5037⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),(R (R Z5387 u107 107) u120 120),(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z6953,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,Z2171,Z4060⟩,⟨⟨(R u1 Z396 1),(R Z5510 u102 102),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1360,Z7282,Z1360,Z1360⟩,Z2461,Z4404⟩,⟨⟨Z621,(R (R Z5732 u102 102) u114 114),Z621,Z621⟩,⟨Z1591,Z7620,Z1591,Z1591⟩,(R u117 Z2864 117),(R Z4686 u114 114)⟩,⟨⟨(R u76 Z796 76),(R Z6725 u68 68),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1871,Z7834,Z1871,Z1871⟩,Z3355,(R Z5212 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z5279 u86 86) u107 107) u114 114),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z864,(R Z6773 u68 68),Z864,Z864⟩,(R u7 Z1990 7),Z3445⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z5424,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u71 Z1172 71),Z7031,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u100 Z2279 100),(R (R Z4243 u86 86) u120 120)⟩,⟨⟨(R Z461 u12 12),(R (R Z5574 u114 114) u120 120),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u84 Z1425 84),Z7367,(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2570,(R Z4548 u102 102)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5771 u120 120),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R Z1657 u128 128),Z7699,(R Z1657 u128 128),(R Z1657 u128 128)⟩,(R u121 Z2961 121),Z4959⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5319,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z947 84),(R (R Z6841 u28 28) u68 68),(R u84 Z947 84),(R u84 Z947 84)⟩,(R u71 Z2023 71),Z3522⟩,⟨⟨(R u71 Z326 71),(R (R Z5461 u102 102) u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1244 57),Z7160,(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R (R Z2321 u61 61) u173 173),(R Z4301 u120 120)⟩,⟨⟨Z491,(R Z5620 u107 107),Z491,Z491⟩,⟨Z1464,Z7471,Z1464,Z1464⟩,Z2652,(R Z4596 u107 107)⟩,⟨⟨(R u7 Z722 7),(R (R Z5802 u107 107) u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1706,(R Z7745 u28 28),Z1706,Z1706⟩,(R u121 Z3059 121),(R Z5015 u114 114)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5370 u102 102) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1044,(R (R Z6876 u68 68) u116 116),Z1044,Z1044⟩,(R u121 Z2115 121),Z3668⟩,⟨⟨(R u7 Z343 7),Z5483,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z7250 u28 28),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,(R u63 Z2415 63),(R Z4346 u114 114)⟩,⟨⟨(R u76 Z588 76),(R Z5650 u120 120),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u63 Z1563 63),Z7582,(R u63 Z1563 63),(R u63 Z1563 63)⟩,(R u118 (R u117 Z2751 117) 118),(R Z4651 u114 114)⟩,⟨⟨Z773,(R Z5838 u114 114),Z773,Z773⟩,⟨(R u100 Z1792 100),Z7770,(R u100 Z1792 100),(R u100 Z1792 100)⟩,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R Z5044 u114 114) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5395,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1135 7),Z6986,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R Z2187 u110 110) u122 122),(R Z4088 u107 107)⟩,⟨⟨(R u65 Z415 65),(R Z5515 u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1365 u28 28) u155 155),Z7301,(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z4434 u107 107)⟩,⟨⟨Z631,(R (R (R Z5740 u102 102) u114 114) u120 120),Z631,Z631⟩,⟨(R Z1603 u127 127),Z7627,(R Z1603 u127 127),(R Z1603 u127 127)⟩,Z2888,Z4704⟩,⟨⟨(R u76 Z801 76),(R Z6745 u68 68),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1893,(R Z7852 u116 116),Z1893,Z1893⟩,Z3375,(R (R Z5216 u86 86) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5286 u86 86) u114 114),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z884,(R Z6797 u68 68),Z884,Z884⟩,(R u7 Z1996 7),Z3470⟩,⟨⟨(R u7 Z304 7),Z5429,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1196,Z7062,Z1196,Z1196⟩,(R u76 Z2284 76),(R Z4271 u102 102)⟩,⟨⟨(R u76 Z470 76),(R Z5584 u120 120),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u84 Z1429 84),(R Z7386 u116 116),(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),Z4562⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5777 u114 114),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u1 Z1666 1),Z7720,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z3018,Z4966⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5325,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z958,(R Z6849 u68 68),Z958,Z958⟩,Z2033,Z3547⟩,⟨⟨(R u71 Z330 71),Z5466,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1268 121),Z7179,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R (R Z2345 u110 110) u125 125),Z4306⟩,⟨⟨(R Z518 u12 12),(R Z5626 u114 114),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1485,Z7495,Z1485,Z1485⟩,Z2659,(R Z4604 u107 107)⟩,⟨⟨(R u71 Z736 71),(R Z5809 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1729,(R (R Z7752 u28 28) u116 116),Z1729,Z1729⟩,(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z5022 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5376 u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u117 Z1064 117),Z6911,(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R u121 Z2128 121),Z3823⟩,⟨⟨(R u71 Z364 71),(R Z5491 u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1337 u94 94) u122 122),Z7259,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,Z2431,(R Z4358 u120 120)⟩,⟨⟨(R u76 (R Z596 u68 68) 76),(R (R Z5714 u102 102) u120 120),(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨(R u63 Z1572 63),(R (R Z7595 u28 28) u116 116),(R u63 Z1572 63),(R u63 Z1572 63)⟩,(R u63 Z2830 63),(R Z4663 u120 120)⟩,⟨⟨(R Z780 u12 12),(R Z5850 u120 120),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u100 Z1845 100),Z7782,(R u100 Z1845 100),(R u100 Z1845 100)⟩,Z3319,(R Z5054 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5401,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1143 7),(R Z6997 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2196,Z4116⟩,⟨⟨(R u65 Z424 65),Z5544,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1379,Z7326,Z1379,Z1379⟩,(R (R Z2503 u110 110) u128 128),(R Z4447 u114 114)⟩,⟨⟨Z646,(R (R Z5750 u102 102) u120 120),Z646,Z646⟩,⟨Z1614,(R (R Z7650 u28 28) u116 116),Z1614,Z1614⟩,(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z4929 u86 86)⟩,⟨⟨Z808,(R Z6755 u68 68),Z808,Z808⟩,(R u117 Z1914 117),Z3385,(R (R Z5226 u86 86) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5296 u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z915 u86 86) u114 114),(R Z6809 u68 68),(R (R Z915 u86 86) u114 114),(R (R Z915 u86 86) u114 114)⟩,(R u71 Z2010 71),Z3498⟩,⟨⟨(R u7 Z317 7),Z5436,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1205 u20 20),Z7104,(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u100 (R u76 Z2288 76) 100),(R Z4279 u107 107)⟩,⟨⟨(R u76 Z478 76),Z5609,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z7417,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,Z2617,(R Z4578 u120 120)⟩,⟨⟨Z705,(R (R Z5790 u107 107) u114 114),Z705,Z705⟩,⟨(R u65 Z1689 65),Z7727,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u57 Z3022 57),Z4977⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5338,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1007 84),(R Z6855 u68 68),(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R u100 Z2074 100),Z3613⟩,⟨⟨Z334,(R Z5473 u107 107),Z334,Z334⟩,⟨(R u121 Z1276 121),Z7196,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2402,Z4332⟩,⟨⟨(R Z545 u107 107),(R Z5632 u114 114),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z7528 u28 28),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R Z2663 u116 116),(R Z4616 u107 107)⟩,⟨⟨(R u71 Z745 71),(R Z5820 u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1765,(R Z7756 u28 28),Z1765,Z1765⟩,(R (R (R Z3118 u116 116) u122 122) u128 128),Z5029⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5382 u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1079,Z6926,Z1079,Z1079⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),Z3868⟩,⟨⟨(R Z386 u68 68),(R Z5497 u114 114),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨Z1353,Z7272,Z1353,Z1353⟩,(R Z2451 u127 127),Z4382⟩,⟨⟨Z609,(R (R (R Z5722 u102 102) u107 107) u120 120),Z609,Z609⟩,⟨Z1582,Z7602,Z1582,Z1582⟩,(R u63 Z2842 63),(R Z4676 u114 114)⟩,⟨⟨Z788,(R Z5866 u120 120),Z788,Z788⟩,⟨(R (R u100 (R Z1867 u68 68) 100) u116 116),Z7820,(R (R u100 (R Z1867 u68 68) 100) u116 116),(R (R u100 (R Z1867 u68 68) 100) u116 116)⟩,Z3326,(R (R Z5202 u86 86) u114 114)⟩⟩,⟨⟨⟨Z261,(R Z5409 u120 120),Z261,Z261⟩,⟨(R u7 Z1149 7),Z7003,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R Z2210 u171 171),(R Z4215 u86 86)⟩,⟨⟨(R u65 Z431 65),(R Z5557 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1389,Z7344,Z1389,Z1389⟩,(R u57 Z2509 57),Z4462⟩,⟨⟨Z652,(R (R Z5758 u107 107) u120 120),Z652,Z652⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z7673,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,(R u57 Z2941 57),Z4944⟩,⟨⟨(R u1 Z830 1),(R Z6759 u68 68),(R u1 Z830 1),(R u1 Z830 1)⟩,(R (R (R Z1945 u46 46) u54 54) u166 166),Z3413,(R Z5239 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5271 u86 86) u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z849 65),(R (R Z6769 u28 28) u68 68),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u7 Z1984 7),Z3428⟩,⟨⟨Z268,Z5421,Z268,Z268⟩,⟨(R u71 Z1167 71),(R Z7025 u116 116),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2245,(R (R Z4231 u86 86) u114 114)⟩,⟨⟨Z450,(R Z5569 u120 120),Z450,Z450⟩,⟨Z1421,(R Z7359 u28 28),Z1421,Z1421⟩,(R u121 (R u117 Z2550 117) 121),(R Z4536 u102 102)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5766,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z7691 u28 28),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,(R u121 Z2955 121),Z4953⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5305 u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z943,(R Z6826 u68 68),Z943,Z943⟩,(R u71 Z2019 71),Z3517⟩,⟨⟨(R u71 Z322 71),(R Z5456 u102 102),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1235,Z7139,Z1235,Z1235⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z4290 u114 114)⟩,⟨⟨Z483,Z5615,Z483,Z483⟩,⟨Z1447,Z7455,Z1447,Z1447⟩,(R Z2634 u179 179),(R Z4590 u107 107)⟩,⟨⟨(R u7 Z716 7),(R Z5797 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1700 65),(R Z7738 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u57 Z3034 57),(R (R Z5006 u102 102) u114 114)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5349 u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1023,(R Z6869 u68 68),Z1023,Z1023⟩,(R u57 Z2095 57),Z3649⟩,⟨⟨(R u7 Z340 7),(R Z5479 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1296,Z7232,Z1296,Z1296⟩,(R u63 Z2409 63),Z4342⟩,⟨⟨(R u76 Z579 76),(R Z5641 u114 114),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u63 Z1557 63),Z7546,(R u63 Z1557 63),(R u63 Z1557 63)⟩,Z2677,Z4641⟩,⟨⟨Z758,(R Z5829 u120 120),Z758,Z758⟩,⟨(R Z1788 u36 36),(R (R Z7766 u28 28) u116 116),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u63 Z3231 63),(R Z5039 u120 120)⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),(R Z5388 u107 107),(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z6965,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,(R (R Z2183 u110 110) u122 122),Z4064⟩,⟨⟨(R u1 Z398 1),Z5511,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1361,(R Z7285 u116 116),Z1361,Z1361⟩,Z2463,(R Z4412 u120 120)⟩,⟨⟨Z623,(R (R Z5735 u102 102) u120 120),Z623,Z623⟩,⟨Z1600,(R Z7621 u116 116),Z1600,Z1600⟩,(R (R Z2876 u120 120) u127 127),(R Z4688 u114 114)⟩,⟨⟨(R u76 Z797 76),(R Z6728 u68 68),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1872,(R Z7835 u116 116),Z1872,Z1872⟩,Z3357,(R (R Z5213 u86 86) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z5282 u86 86) u107 107) u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z873,(R Z6776 u68 68),Z873,Z873⟩,(R u7 Z1992 7),Z3446⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z5425 u114 114),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u71 Z1174 71),Z7047,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u76 Z2281 76),(R (R Z4244 u86 86) u120 120)⟩,⟨⟨(R Z462 u12 12),(R Z5575 u114 114),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u76 Z1426 76),Z7378,(R u76 Z1426 76),(R u76 Z1426 76)⟩,Z2576,(R Z4554 u107 107)⟩,⟨⟨Z679,Z5772,Z679,Z679⟩,⟨(R (R Z1658 u94 94) u128 128),Z7706,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,(R u121 Z2962 121),(R Z4960 u114 114)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5320,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z948 84),(R (R Z6842 u28 28) u68 68),(R u84 Z948 84),(R u84 Z948 84)⟩,Z2024,Z3524⟩,⟨⟨(R u71 Z327 71),(R Z5462 u102 102),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1245 57),(R Z7161 u116 116),(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2334,(R Z4302 u120 120)⟩,⟨⟨Z493,(R (R Z5622 u107 107) u120 120),Z493,Z493⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z7476,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,Z2656,(R (R Z4598 u107 107) u114 114)⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5804 u107 107) u114 114) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1712,(R Z7747 u28 28),Z1712,Z1712⟩,(R (R Z3069 u107 107) u127 127),(R Z5018 u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5371 u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1046 u53 53),(R Z6878 u68 68),(R Z1046 u53 53),(R Z1046 u53 53)⟩,(R u121 Z2117 121),Z3670⟩,⟨⟨(R u7 Z344 7),(R Z5485 u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z7251 u28 28),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,(R u63 Z2418 63),(R Z4347 u114 114)⟩,⟨⟨(R u76 Z591 76),(R (R Z5708 u102 102) u107 107),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1565,(R Z7590 u28 28),Z1565,Z1565⟩,(R u118 (R u117 Z2755 117) 118),(R Z4652 u114 114)⟩,⟨⟨Z774,(R (R Z5840 u114 114) u120 120),Z774,Z774⟩,⟨(R u100 Z1794 100),Z7776,(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R Z5045 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5397 u114 114),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1137 7),(R Z6992 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R Z2188 u110 110) u122 122),(R Z4100 u114 114)⟩,⟨⟨(R u65 Z418 65),Z5516,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1372,(R Z7310 u28 28),Z1372,Z1372⟩,(R (R (R Z2478 u46 46) u64 64) u176 176),Z4437⟩,⟨⟨Z632,(R (R Z5741 u102 102) u114 114),Z632,Z632⟩,⟨(R Z1604 u127 127),Z7634,(R Z1604 u127 127),(R Z1604 u127 127)⟩,Z2897,(R Z4721 u120 120)⟩,⟨⟨(R u76 Z802 76),(R Z6748 u68 68),(R u76 Z802 76),(R u76 Z802 76)⟩,(R Z1897 u53 53),Z3378,(R (R Z5219 u86 86) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5287 u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z887 u20 20),(R Z6800 u68 68),(R Z887 u20 20),(R Z887 u20 20)⟩,(R u7 Z1997 7),Z3471⟩,⟨⟨(R u7 Z305 7),(R Z5432 u102 102),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1197,Z7076,Z1197,Z1197⟩,(R u100 Z2285 100),Z4274⟩,⟨⟨Z472,(R (R Z5602 u102 102) u114 114),Z472,Z472⟩,⟨(R u76 Z1430 76),Z7389,(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R (R (R Z2586 u54 54) u58 58) u178 178),Z4564⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5780 u120 120),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u1 Z1672 1),(R Z7721 u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u63 (R u57 Z3019 57) 63),Z4971⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5327,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z969,(R Z6850 u68 68),Z969,Z969⟩,Z2038,Z3550⟩,⟨⟨(R u71 Z331 71),(R Z5467 u114 114),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1270 121),Z7182,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R Z2346 u110 110) u125 125),Z4308⟩,⟨⟨Z519,Z5627,Z519,Z519⟩,⟨Z1487,(R Z7502 u28 28),Z1487,Z1487⟩,(R Z2660 u116 116),(R (R Z4610 u107 107) u120 120)⟩,⟨⟨(R u71 Z739 71),(R (R Z5814 u107 107) u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1740 100),(R Z7753 u28 28),(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R Z5023 u107 107) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5377,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u117 Z1067 117),Z6912,(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R Z2131 u107 107),Z3824⟩,⟨⟨(R u71 Z368 71),Z5492,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1338 u122 122),Z7261,(R Z1338 u122 122),(R Z1338 u122 122)⟩,(R (R Z2448 u107 107) u127 127),(R Z4360 u120 120)⟩,⟨⟨(R u76 (R Z597 u68 68) 76),(R Z5715 u102 102),(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨Z1574,(R Z7596 u28 28),Z1574,Z1574⟩,Z2831,(R Z4664 u120 120)⟩,⟨⟨Z782,(R (R Z5854 u114 114) u120 120),Z782,Z782⟩,⟨(R u100 Z1855 100),Z7791,(R u100 Z1855 100),(R u100 Z1855 100)⟩,Z3321,(R Z5198 u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5403 u114 114),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1145 7),(R Z6998 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2198,(R Z4196 u86 86)⟩,⟨⟨(R u65 Z427 65),(R Z5545 u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1384,(R Z7333 u28 28),Z1384,Z1384⟩,(R (R Z2504 u110 110) u128 128),(R Z4448 u114 114)⟩,⟨⟨Z647,(R Z5753 u107 107),Z647,Z647⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z7654,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R Z4931 u86 86) u114 114)⟩,⟨⟨(R u1 Z814 1),(R Z6756 u68 68),(R u1 Z814 1),(R u1 Z814 1)⟩,(R Z1919 u102 102),Z3386,(R Z5228 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5298 u86 86) u114 114),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z917,(R Z6812 u68 68),Z917,Z917⟩,(R u71 Z2012 71),Z3500⟩,⟨⟨(R u71 Z318 71),(R Z5437 u114 114),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1207 u20 20),Z7112,(R Z1207 u20 20),(R Z1207 u20 20)⟩,Z2295,Z4283⟩,⟨⟨(R u76 Z479 76),Z5610,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u84 Z1435 84),Z7420,(R u84 Z1435 84),(R u84 Z1435 84)⟩,Z2619,(R Z4579 u120 120)⟩,⟨⟨(R u7 Z707 7),(R Z5791 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1692 65),(R Z7730 u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u63 (R u57 Z3029 57) 63),Z4983⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5343 u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u84 (R Z1019 u68 68) 84) u116 116),(R Z6857 u68 68),(R (R u84 (R Z1019 u68 68) 84) u116 116),(R (R u84 (R Z1019 u68 68) 84) u116 116)⟩,(R (R Z2080 u102 102) u120 120),Z3642⟩,⟨⟨(R u7 Z335 7),(R Z5474 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1277 121),Z7199,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2403,(R Z4334 u107 107)⟩,⟨⟨(R u76 Z573 76),(R Z5635 u120 120),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z7529 u28 28) u116 116),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R Z2664 u116 116),Z4624⟩,⟨⟨(R u71 Z746 71),Z5821,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1776,(R (R Z7757 u28 28) u116 116),Z1776,Z1776⟩,(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z5033 u120 120)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z5383 u107 107),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1082,(R Z6936 u28 28),Z1082,Z1082⟩,(R (R (R Z2159 u46 46) u58 58) u170 170),Z3914⟩,⟨⟨Z387,(R Z5500 u120 120),Z387,Z387⟩,⟨Z1355,Z7273,Z1355,Z1355⟩,(R (R Z2452 u107 107) u127 127),(R Z4386 u107 107)⟩,⟨⟨Z615,(R (R Z5723 u102 102) u107 107),Z615,Z615⟩,⟨Z1584,Z7612,Z1584,Z1584⟩,(R u63 Z2843 63),(R (R Z4683 u114 114) u120 120)⟩,⟨⟨(R u76 Z790 76),(R Z6714 u68 68),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R (R u100 (R Z1868 u68 68) 100) u116 116),(R Z7825 u116 116),(R (R u100 (R Z1868 u68 68) 100) u116 116),(R (R u100 (R Z1868 u68 68) 100) u116 116)⟩,Z3351,(R Z5206 u86 86)⟩⟩,⟨⟨⟨Z263,Z5410,Z263,Z263⟩,⟨(R u71 Z1158 71),Z7005,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R Z2212 u171 171),(R (R Z4220 u86 86) u107 107)⟩,⟨⟨Z436,(R Z5560 u114 114),Z436,Z436⟩,⟨Z1390,Z7347,Z1390,Z1390⟩,(R u57 Z2521 57),Z4464⟩,⟨⟨Z653,(R Z5759 u107 107),Z653,Z653⟩,⟨Z1637,Z7674,Z1637,Z1637⟩,(R u57 Z2945 57),(R Z4946 u114 114)⟩,⟨⟨(R u65 Z840 65),(R Z6761 u68 68),(R u65 Z840 65),(R u65 Z840 65)⟩,(R (R (R Z1948 u46 46) u54 54) u166 166),Z3415,(R Z5240 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5274 u86 86) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z851 65),(R Z6770 u68 68),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u7 Z1986 7),Z3441⟩,⟨⟨Z269,(R Z5422 u107 107),Z269,Z269⟩,⟨(R u71 Z1169 71),Z7028,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2248,(R (R Z4232 u86 86) u114 114)⟩,⟨⟨Z458,Z5570,Z458,Z458⟩,⟨(R u84 Z1422 84),Z7364,(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R u121 (R u117 Z2551 117) 121),(R Z4546 u102 102)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5768 u114 114),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z7694 u28 28),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,(R u121 Z2956 121),Z4956⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5310 u86 86) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z944 84),(R Z6833 u68 68),(R u84 Z944 84),(R u84 Z944 84)⟩,(R u71 Z2021 71),Z3519⟩,⟨⟨(R u71 Z324 71),(R (R Z5458 u102 102) u114 114),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1239 57),Z7142,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z4291 u114 114)⟩,⟨⟨Z484,(R Z5617 u107 107),Z484,Z484⟩,⟨Z1459,Z7458,Z1459,Z1459⟩,(R Z2635 u179 179),(R Z4592 u107 107)⟩,⟨⟨(R u7 Z719 7),(R (R Z5799 u107 107) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1701 65),(R (R Z7739 u28 28) u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u121 Z3046 121),(R (R Z5009 u102 102) u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5350,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1025,(R Z6871 u68 68),Z1025,Z1025⟩,(R u57 Z2097 57),Z3665⟩,⟨⟨(R u7 Z341 7),Z5481,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z7239,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,Z2412,Z4344⟩,⟨⟨(R u76 Z584 76),(R Z5644 u120 120),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u63 Z1560 63),Z7554,(R u63 Z1560 63),(R u63 Z1560 63)⟩,(R u118 (R u117 Z2748 117) 118),Z4644⟩,⟨⟨Z761,Z5830,Z761,Z761⟩,⟨(R Z1790 u36 36),(R Z7767 u28 28),(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),Z5040⟩⟩,⟨⟨⟨Z194,(R Z5391 u114 114),Z194,Z194⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z6976,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,(R (R Z2185 u110 110) u122 122),Z4084⟩,⟨⟨(R u1 Z401 1),Z5513,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R Z1363 u28 28) u155 155),Z7287,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,Z2472,Z4416⟩,⟨⟨Z625,(R Z5736 u102 102),Z625,Z625⟩,⟨(R Z1601 u127 127),Z7622,(R Z1601 u127 127),(R Z1601 u127 127)⟩,Z2884,(R Z4700 u120 120)⟩,⟨⟨Z799,(R Z6735 u68 68),Z799,Z799⟩,⟨Z1873,(R Z7838 u116 116),Z1873,Z1873⟩,Z3372,(R Z5214 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5283 u86 86) u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z881,(R Z6787 u68 68),Z881,Z881⟩,(R u7 Z1993 7),Z3447⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z5426,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u71 Z1175 71),Z7048,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u100 Z2282 100),(R Z4245 u86 86)⟩,⟨⟨(R u76 Z467 76),(R Z5578 u120 120),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1427,Z7383,Z1427,Z1427⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z4556 u107 107)⟩,⟨⟨Z689,(R Z5774 u114 114),Z689,Z689⟩,⟨Z1659,Z7712,Z1659,Z1659⟩,(R u121 Z2963 121),(R Z4963 u120 120)⟩⟩,⟨⟨⟨Z35,(R Z5321 u114 114),Z35,Z35⟩,⟨(R u84 Z950 84),(R (R Z6845 u28 28) u68 68),(R u84 Z950 84),(R u84 Z950 84)⟩,Z2030,Z3545⟩,⟨⟨(R u71 Z328 71),(R Z5464 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1248 57),Z7162,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R Z2342 u110 110) u125 125),(R Z4303 u120 120)⟩,⟨⟨(R Z514 u12 12),(R Z5623 u107 107),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z7478,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,Z2657,(R (R Z4600 u107 107) u114 114)⟩,⟨⟨(R u7 Z725 7),(R (R Z5805 u107 107) u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1717,(R Z7750 u28 28),Z1717,Z1717⟩,Z3071,Z5019⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5373 u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1047 u53 53),Z6895,(R Z1047 u53 53),(R Z1047 u53 53)⟩,(R u121 Z2119 121),Z3756⟩,⟨⟨(R u71 Z362 71),Z5486,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1322,(R Z7253 u28 28),Z1322,Z1322⟩,(R u63 Z2420 63),(R Z4348 u114 114)⟩,⟨⟨(R u76 (R Z593 u68 68) 76),(R Z5710 u102 102),(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨(R u63 Z1566 63),(R Z7591 u28 28),(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R (R u117 Z2771 117) u125 125),Z4654⟩,⟨⟨Z778,(R Z5841 u114 114),Z778,Z778⟩,⟨(R u100 Z1797 100),Z7778,(R u100 Z1797 100),(R u100 Z1797 100)⟩,Z3317,(R Z5048 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5398,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1139 7),(R Z6993 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2193,(R Z4112 u120 120)⟩,⟨⟨(R u65 Z421 65),Z5519,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1373,Z7314,Z1373,Z1373⟩,Z2489,Z4442⟩,⟨⟨Z635,(R (R Z5744 u102 102) u120 120),Z635,Z635⟩,⟨(R Z1605 u127 127),Z7637,(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R (R (R Z2899 u54 54) u64 64) u184 184),(R Z4722 u120 120)⟩,⟨⟨(R u76 Z803 76),(R Z6751 u68 68),(R u76 Z803 76),(R u76 Z803 76)⟩,(R u117 Z1909 117),Z3382,(R Z5220 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5290 u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z892 84),(R Z6803 u68 68),(R u84 Z892 84),(R u84 Z892 84)⟩,(R Z1998 u167 167),Z3472⟩,⟨⟨(R u7 Z314 7),Z5433,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1202,Z7089,Z1202,Z1202⟩,(R u100 (R u76 Z2286 76) 100),Z4275⟩,⟨⟨Z473,(R Z5606 u102 102),Z473,Z473⟩,⟨(R u84 Z1431 84),(R Z7401 u28 28),(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2613,(R Z4566 u114 114)⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5781,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u1 Z1675 1),Z7722,(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u57 Z3020 57),Z4972⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5332,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z997 84),(R Z6852 u68 68),(R u84 Z997 84),(R u84 Z997 84)⟩,Z2044,Z3606⟩,⟨⟨(R u71 Z332 71),(R Z5470 u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1271 121),Z7183,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R Z2347 u125 125),Z4316⟩,⟨⟨(R u76 Z522 76),(R Z5629 u120 120),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R Z1495 u94 94) u125 125),Z7506,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R Z2661 u116 116),(R (R Z4612 u107 107) u120 120)⟩,⟨⟨(R u71 Z740 71),(R Z5817 u114 114),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u100 Z1753 100),(R Z7754 u28 28),(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R Z5026 u107 107) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5379 u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1070 u86 86),Z6920,(R Z1070 u86 86),(R Z1070 u86 86)⟩,Z2138,Z3854⟩,⟨⟨(R u71 Z369 71),(R Z5494 u114 114),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1340 u94 94) u122 122),Z7262,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,(R Z2449 u107 107),Z4362⟩,⟨⟨(R u76 (R Z598 u68 68) 76),(R (R Z5718 u102 102) u107 107),(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨Z1580,Z7599,Z1580,Z1580⟩,(R u63 Z2833 63),Z4666⟩,⟨⟨(R Z783 u12 12),(R Z5855 u114 114),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R u100 Z1865 100) u116 116),(R Z7792 u116 116),(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,Z3323,(R Z5200 u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5405 u114 114) u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1146 7),(R (R Z6999 u28 28) u116 116),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2202,(R Z4203 u86 86)⟩,⟨⟨(R u65 Z428 65),Z5549,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1386,Z7337,Z1386,Z1386⟩,(R Z2505 u128 128),(R Z4458 u120 120)⟩,⟨⟨Z650,(R Z5754 u107 107),Z650,Z650⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z7661,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,(R u57 Z2939 57),(R (R Z4934 u86 86) u120 120)⟩,⟨⟨(R u1 Z817 1),(R Z6757 u68 68),(R u1 Z817 1),(R u1 Z817 1)⟩,Z1928,Z3388,(R Z5233 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5300 u86 86) u114 114) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z935,(R Z6817 u68 68),Z935,Z935⟩,(R u71 Z2013 71),Z3501⟩,⟨⟨(R u71 Z319 71),Z5438,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1213 84),Z7122,(R u84 Z1213 84),(R u84 Z1213 84)⟩,Z2308,Z4285⟩,⟨⟨(R u76 Z480 76),(R Z5611 u114 114),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u84 (R u76 Z1437 76) 84),Z7428,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,Z2620,(R Z4580 u120 120)⟩,⟨⟨(R u7 Z710 7),(R (R Z5793 u107 107) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1694 65),(R Z7733 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u63 (R u57 Z3030 57) 63),Z4984⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5344,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),(R Z6863 u68 68),(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,Z2083,Z3644⟩,⟨⟨(R u7 Z336 7),(R (R Z5475 u107 107) u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1279 121),Z7209,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u63 Z2404 63),(R Z4336 u107 107)⟩,⟨⟨(R u76 Z575 76),Z5636,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1499 u125 125),Z7533,(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2667,(R Z4628 u114 114)⟩,⟨⟨(R u71 Z748 71),(R Z5823 u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1777,(R Z7760 u28 28),Z1777,Z1777⟩,(R (R Z3120 u122 122) u128 128),Z5034⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R Z5384 u107 107) u114 114),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1088,Z6940,Z1088,Z1088⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),Z3966⟩,⟨⟨(R u1 Z389 1),Z5501,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1358,Z7278,Z1358,Z1358⟩,(R (R Z2453 u107 107) u127 127),Z4394⟩,⟨⟨Z618,(R (R Z5726 u102 102) u114 114),Z618,Z618⟩,⟨Z1585,Z7618,Z1585,Z1585⟩,(R Z2848 u53 53),(R (R Z4684 u114 114) u120 120)⟩,⟨⟨(R u76 Z791 76),(R Z6715 u68 68),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R (R u100 (R Z1869 u68 68) 100) u116 116),Z7827,(R (R u100 (R Z1869 u68 68) 100) u116 116),(R (R u100 (R Z1869 u68 68) 100) u116 116)⟩,Z3352,(R Z5208 u86 86)⟩⟩,⟨⟨⟨Z265,(R Z5415 u120 120),Z265,Z265⟩,⟨(R u71 Z1161 71),Z7006,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R Z2215 u171 171),(R Z4223 u86 86)⟩,⟨⟨Z440,(R Z5563 u120 120),Z440,Z440⟩,⟨Z1391,(R Z7353 u28 28),Z1391,Z1391⟩,(R u121 (R u117 Z2544 117) 121),(R Z4528 u102 102)⟩,⟨⟨Z654,Z5761,Z654,Z654⟩,⟨Z1638,Z7675,Z1638,Z1638⟩,(R u57 Z2946 57),(R Z4949 u120 120)⟩,⟨⟨(R u65 Z843 65),(R Z6766 u68 68),(R u65 Z843 65),(R u65 Z843 65)⟩,(R (R (R Z1949 u46 46) u54 54) u166 166),Z3422,(R Z5245 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5275 u86 86),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z859,(R Z6772 u68 68),Z859,Z859⟩,(R u7 Z1987 7),Z3443⟩,⟨⟨(R Z294 u86 86),Z5423,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u71 Z1171 71),(R Z7029 u116 116),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2254,(R Z4236 u86 86)⟩,⟨⟨Z459,(R Z5572 u114 114),Z459,Z459⟩,⟨(R u76 Z1423 76),Z7366,(R u76 Z1423 76),(R u76 Z1423 76)⟩,Z2564,(R Z4547 u102 102)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5769,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1656 u94 94) u128 128),Z7698,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,(R u121 Z2957 121),Z4958⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5314,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z945 84),(R (R Z6839 u28 28) u68 68),(R u84 Z945 84),(R u84 Z945 84)⟩,(R u71 Z2022 71),Z3521⟩,⟨⟨(R u71 Z325 71),(R Z5459 u102 102),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1242 57),Z7158,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z4292 u114 114)⟩,⟨⟨Z485,(R (R Z5619 u107 107) u114 114),Z485,Z485⟩,⟨Z1461,Z7468,Z1461,Z1461⟩,Z2651,(R Z4594 u107 107)⟩,⟨⟨(R u7 Z720 7),(R Z5800 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1703 65),(R Z7743 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z3048 121),(R Z5010 u102 102)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5367 u102 102) u114 114),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1028,(R Z6873 u68 68),Z1028,Z1028⟩,(R u57 Z2100 57),Z3666⟩,⟨⟨(R u7 Z342 7),(R Z5482 u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z7242,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,(R u63 Z2413 63),(R Z4345 u114 114)⟩,⟨⟨(R u76 Z585 76),Z5645,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u63 Z1562 63),Z7572,(R u63 Z1562 63),(R u63 Z1562 63)⟩,(R u118 (R u117 Z2749 117) 118),(R Z4650 u114 114)⟩,⟨⟨Z772,(R Z5835 u120 120),Z772,Z772⟩,⟨Z1791,(R (R Z7768 u28 28) u116 116),Z1791,Z1791⟩,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R Z5042 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5394 u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1132 7),Z6983,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R Z2186 u122 122),(R Z4086 u107 107)⟩,⟨⟨(R u1 Z405 1),Z5514,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z7297 u28 28),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z4433 u107 107)⟩,⟨⟨Z628,(R (R Z5738 u102 102) u114 114),Z628,Z628⟩,⟨(R Z1602 u127 127),(R Z7625 u116 116),(R Z1602 u127 127),(R Z1602 u127 127)⟩,Z2885,Z4702⟩,⟨⟨Z800,(R Z6742 u68 68),Z800,Z800⟩,⟨Z1876,(R Z7846 u116 116),Z1876,Z1876⟩,Z3373,(R Z5215 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5285 u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z882,(R Z6790 u68 68),Z882,Z882⟩,(R u7 Z1995 7),Z3469⟩,⟨⟨(R u7 Z302 7),(R Z5428 u120 120),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1182,(R Z7058 u28 28),Z1182,Z1182⟩,(R u100 (R u76 Z2283 76) 100),(R Z4248 u86 86)⟩,⟨⟨(R u76 Z469 76),Z5579,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z7384,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),Z4557⟩,⟨⟨(R Z700 u110 110),(R (R Z5776 u114 114) u120 120),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u1 Z1663 1),Z7718,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4964⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5324 u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z952 84),(R (R (R Z6846 u28 28) u68 68) u116 116),(R u84 Z952 84),(R u84 Z952 84)⟩,Z2032,Z3546⟩,⟨⟨(R u71 Z329 71),Z5465,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1265 121),(R Z7178 u28 28),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R (R Z2344 u110 110) u125 125),(R Z4304 u120 120)⟩,⟨⟨(R Z515 u12 12),Z5625,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z7483,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,Z2658,(R Z4602 u107 107)⟩,⟨⟨(R u71 Z733 71),(R (R Z5808 u107 107) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1720,(R Z7751 u28 28),Z1720,Z1720⟩,Z3079,(R Z5021 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5375,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1049 u53 53),Z6901,(R Z1049 u53 53),(R Z1049 u53 53)⟩,(R u121 Z2126 121),Z3818⟩,⟨⟨(R u71 Z363 71),(R Z5488 u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z7254 u28 28),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,Z2429,Z4352⟩,⟨⟨(R u76 (R Z594 u68 68) 76),(R (R Z5711 u102 102) u114 114),(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨(R u63 Z1569 63),(R Z7594 u28 28),(R u63 Z1569 63),(R u63 Z1569 63)⟩,Z2825,(R Z4661 u120 120)⟩,⟨⟨(R Z779 u12 12),(R Z5844 u120 120),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1817 u107 107),Z7779,(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z3318,Z5049⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5400 u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1141 7),(R Z6995 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2194,Z4114⟩,⟨⟨(R u65 Z422 65),(R Z5540 u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1378,(R Z7322 u28 28),Z1378,Z1378⟩,(R (R Z2501 u110 110) u128 128),(R Z4446 u114 114)⟩,⟨⟨Z641,(R Z5745 u102 102),Z641,Z641⟩,⟨Z1606,(R Z7646 u28 28),Z1606,Z1606⟩,(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z4724 u120 120)⟩,⟨⟨Z804,(R Z6752 u68 68),Z804,Z804⟩,(R u117 Z1911 117),Z3384,(R Z5222 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5292 u86 86) u114 114),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z904 84),(R Z6806 u68 68),(R u84 Z904 84),(R u84 Z904 84)⟩,(R u71 Z2007 71),Z3491⟩,⟨⟨(R u7 Z315 7),Z5435,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1203 u20 20),Z7101,(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u76 Z2287 76),(R Z4278 u107 107)⟩,⟨⟨(R u76 Z477 76),(R Z5608 u107 107),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u76 Z1432 76),Z7405,(R u76 Z1432 76),(R u76 Z1432 76)⟩,Z2614,(R Z4568 u114 114)⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5786 u120 120),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R Z1680 u161 161),Z7724,(R Z1680 u161 161),(R Z1680 u161 161)⟩,(R u57 Z3021 57),(R Z4973 u114 114)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5333,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1001 84),(R Z6853 u68 68),(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R u100 Z2061 100),Z3609⟩,⟨⟨(R u71 Z333 71),Z5471,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1274 121),Z7185,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2401,(R Z4328 u102 102)⟩,⟨⟨(R u76 Z525 76),Z5630,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z7525 u28 28),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R Z2662 u116 116),(R Z4614 u107 107)⟩,⟨⟨(R u71 Z742 71),Z5818,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1763 u102 102) u114 114),(R Z7755 u28 28),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z5027 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5380,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1077,(R Z6922 u28 28),Z1077,Z1077⟩,Z2140,Z3866⟩,⟨⟨(R u71 Z370 71),(R (R Z5496 u114 114) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1341,Z7266,Z1341,Z1341⟩,(R (R Z2450 u107 107) u127 127),Z4364⟩,⟨⟨Z599,(R (R (R Z5719 u102 102) u107 107) u114 114),Z599,Z599⟩,⟨Z1581,Z7601,Z1581,Z1581⟩,(R u63 Z2834 63),Z4668⟩,⟨⟨(R u76 Z785 76),(R (R Z5860 u114 114) u120 120),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u100 (R Z1866 u68 68) 100),Z7818,(R u100 (R Z1866 u68 68) 100),(R u100 (R Z1866 u68 68) 100)⟩,Z3325,(R Z5201 u86 86)⟩⟩,⟨⟨⟨Z247,(R Z5406 u114 114),Z247,Z247⟩,⟨(R u7 Z1148 7),Z7001,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2207,(R (R Z4211 u86 86) u102 102)⟩,⟨⟨(R u65 Z430 65),(R (R Z5553 u107 107) u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1388,(R Z7343 u28 28),Z1388,Z1388⟩,(R (R Z2506 u110 110) u128 128),(R Z4460 u120 120)⟩,⟨⟨Z651,(R (R Z5755 u107 107) u114 114),Z651,Z651⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z7667,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,(R u57 Z2940 57),(R Z4935 u86 86)⟩,⟨⟨(R u1 Z823 1),(R Z6758 u68 68),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1931,Z3390,(R (R Z5238 u86 86) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5301 u86 86) u114 114),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z938 u20 20),(R Z6822 u68 68),(R Z938 u20 20),(R Z938 u20 20)⟩,(R u71 Z2016 71),Z3503⟩,⟨⟨(R u71 Z320 71),(R Z5440 u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1225 84),(R Z7131 u28 28),(R u84 Z1225 84),(R u84 Z1225 84)⟩,Z2310,Z4286⟩,⟨⟨(R u76 Z481 76),Z5612,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u84 Z1438 84),Z7438,(R u84 Z1438 84),(R u84 Z1438 84)⟩,Z2623,Z4582⟩,⟨⟨(R u7 Z713 7),(R Z5794 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1695 65),(R Z7734 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u63 (R u57 Z3031 57) 63),(R Z4985 u114 114)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5345,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u84 (R Z1021 u68 68) 84) u116 116),(R Z6864 u68 68),(R (R u84 (R Z1021 u68 68) 84) u116 116),(R (R u84 (R Z1021 u68 68) 84) u116 116)⟩,(R u57 Z2086 57),Z3645⟩,⟨⟨(R u7 Z337 7),(R Z5476 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1280 121),Z7221,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2406,Z4337⟩,⟨⟨(R u76 Z576 76),(R Z5638 u114 114),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1553,Z7535,Z1553,Z1553⟩,Z2668,Z4632⟩,⟨⟨(R u71 Z749 71),(R (R Z5825 u114 114) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1779,(R Z7763 u28 28),Z1779,Z1779⟩,(R (R Z3121 u116 116) u122 122),(R Z5036 u114 114)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z5385 u107 107),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z6949 u28 28),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,(R (R (R Z2162 u46 46) u58 58) u170 170),Z3967⟩,⟨⟨(R u1 Z392 1),(R Z5506 u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1359,Z7280,Z1359,Z1359⟩,Z2454,(R Z4400 u114 114)⟩,⟨⟨Z620,(R Z5730 u102 102),Z620,Z620⟩,⟨Z1590,Z7619,Z1590,Z1590⟩,(R u117 Z2863 117),(R Z4685 u114 114)⟩,⟨⟨(R u76 Z795 76),(R Z6718 u68 68),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R (R u100 (R Z1870 u68 68) 100) u116 116),Z7833,(R (R u100 (R Z1870 u68 68) 100) u116 116),(R (R u100 (R Z1870 u68 68) 100) u116 116)⟩,Z3353,(R Z5209 u86 86)⟩⟩,⟨⟨⟨Z266,Z5418,Z266,Z266⟩,⟨(R u71 Z1163 71),Z7016,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2242,(R Z4227 u86 86)⟩,⟨⟨Z446,Z5564,Z446,Z446⟩,⟨Z1392,(R Z7356 u28 28),Z1392,Z1392⟩,(R u121 Z2547 121),(R (R Z4531 u102 102) u114 114)⟩,⟨⟨Z657,(R Z5762 u114 114),Z657,Z657⟩,⟨Z1640,(R Z7676 u116 116),Z1640,Z1640⟩,(R u57 Z2947 57),Z4950⟩,⟨⟨(R u65 Z845 65),(R Z6767 u68 68),(R u65 Z845 65),(R u65 Z845 65)⟩,(R (R (R Z1950 u46 46) u54 54) u166 166),Z3425,(R (R Z5266 u86 86) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20977 ok20977)
