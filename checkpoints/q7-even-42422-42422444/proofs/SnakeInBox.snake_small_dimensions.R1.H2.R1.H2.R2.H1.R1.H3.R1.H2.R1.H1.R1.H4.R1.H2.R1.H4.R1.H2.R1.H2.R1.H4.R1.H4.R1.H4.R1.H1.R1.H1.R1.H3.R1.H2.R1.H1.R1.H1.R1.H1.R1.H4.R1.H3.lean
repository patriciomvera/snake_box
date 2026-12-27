import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s32110 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375445) (lf 57349) (lf 57349)) (node (lf 1351717) (lf 981883680853491740) (lf 1351717) (lf 1351717)) (node (lf 112713432342723) (lf 9150593976835685220424) (lf 112713432342723) (lf 112713432342723)) (node (lf 15504007363) (lf 7674584212968361459744) (lf 15504007363) (lf 15504007363))) (node (node (lf 95117487743109) (lf 10200743947) (lf 95117487743109) (lf 95117487743109)) (node (lf 129204227498147) (lf 7822230229749414133804) (lf 129204227498147) (lf 129204227498147)) (node (lf 44535388921869) (lf 9150566962934502342742) (lf 44535388921869) (lf 44535388921869)) (node (lf 130857655943338) (lf 107764488126532) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 46731190542357) (lf 14630469643) (lf 46731190542357) (lf 46731190542357)) (node (lf 1482931) (lf 7896107282434980642868) (lf 1482931) (lf 1482931)) (node (lf 14295916739) (lf 1103509462121775126) (lf 14295916739) (lf 14295916739)) (lf 136905775456441)) (node (node (lf 18143888236557) (lf 8265006119719660945432) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819194011) (lf 125356540198966) (lf 12819194011) (lf 12819194011)) (node (lf 122610379350171) (lf 828759097855049740) (lf 122610379350171) (lf 122610379350171)) (lf 3211553))) (node (node (node (lf 1335435) (lf 3514795) (lf 1335435) (lf 1335435)) (node (lf 12148056197) (lf 1116998268757737500) (lf 12148056197) (lf 12148056197)) (node (lf 8412670172896167502018) (lf 116561923440716) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1099005867797004452) (lf 1071957877122252832) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 81605370723245044590002182) (lf 1053936880133685292) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390243469) (lf 8633977040986658373676) (lf 97318390243469) (lf 97318390243469)) (node (lf 990906280989769868) (lf 8412724223781565628506) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 13503584176538181550126) (lf 1071971072872398928) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 954862087049461892) (lf 15704342539) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101716973625493) (lf 9150539922645040398388) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002017000365523092) (lf 134704134553680) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1720444884563640382)) (node (node (lf 4228112407) (lf 7822338305145354944536) (lf 4228112407) (lf 4228112407)) (node (lf 69823350956079) (lf 9150503900445091135552) (lf 69823350956079) (lf 69823350956079)) (node (lf 14832804045) (lf 828750302298767380) (lf 14832804045) (lf 14832804045)) (lf 3326251))) (node (node (node (lf 10000375941) (lf 3539307) (lf 10000375941) (lf 10000375941)) (node (lf 15503515811) (lf 13690830876) (lf 15503515811) (lf 15503515811)) (node (lf 57729259987013) (lf 126457528238156) (lf 57729259987013) (lf 57729259987013)) (node (lf 1108016365787996386) (lf 101166076182564) (lf 1108016365787996386) (lf 1108016365787996386))) (node (node (lf 3288604689) (lf 963870385144250422) (lf 3288604689) (lf 3288604689)) (node (lf 7449468967) (lf 116559775957036) (lf 7449468967) (lf 7449468967)) (node (lf 16040730831) (lf 126458870415456) (lf 16040730831) (lf 16040730831)) (node (lf 2007219) (lf 8781695136252470034526) (lf 2007219) (lf 2007219))) (node (node (lf 118209782145171) (lf 1116976278524887064) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802102669479) (lf 8265006136212335362102) (lf 135802102669479) (lf 135802102669479)) (node (lf 5839167561) (lf 828743704692031500) (lf 5839167561) (lf 5839167561)) (lf 3195149)) (node (node (lf 53328528777241) (lf 8043744270026546003992) (lf 53328528777241) (lf 53328528777241)) (node (lf 1441187619047604256) (lf 9150593972437638709312) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 122610245099679) (lf 1071957876316946452) (lf 122610245099679) (lf 122610245099679)) (lf 3473719))) (node (node (node (lf 1138699) (lf 3473785) (lf 1138699) (lf 1138699)) (node (lf 15637815461) (lf 14630469660) (lf 15637815461) (lf 15637815461)) (node (lf 99740291179273090748661770) (lf 9150593983432754987092) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16712016103) (lf 909828291207708714) (lf 16712016103) (lf 16712016103))) (node (node (lf 1812127763) (lf 981896874993221643) (lf 1812127763) (lf 1812127763)) (node (lf 1369121227842879504) (lf 1026915281496997932) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1008921229322191048) (lf 15436071014) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 8121147447)) (node (node (lf 101715631349911) (lf 7896017195049270280216) (lf 101715631349911) (lf 101715631349911)) (node (lf 16711622839) (lf 8043735279319965663286) (lf 16711622839) (lf 16711622839)) (node (lf 6510157849) (lf 7674539165976971395084) (lf 6510157849) (lf 6510157849)) (lf 3227927)) (node (node (lf 1008894837821472912) (lf 1008889887871205400) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 5033730115) (lf 116561655005256) (lf 5033730115) (lf 5033730115)) (node (lf 123710025113761) (lf 8191210135125922136086) (lf 123710025113761) (lf 123710025113761)) (lf 3211591)))) (node (node (node (node (lf 155659) (lf 3178841) (lf 155659) (lf 155659)) (node (lf 55528894341157) (lf 1116991671687872540) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907840311491) (lf 125357748158536) (lf 125907840311491) (lf 125907840311491)) (node (lf 8634112179769926238370) (lf 7674593220167616217120) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 918813498284261508) (lf 125351036682251) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8633859947400709554314) (lf 7822239236948668891180) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436448781) (lf 9150593984532266614870) (lf 5436448781) (lf 5436448781)) (node (lf 876589) (lf 1044942878038360132) (lf 876589) (lf 876589))) (node (node (lf 83418980840614172431630340) (lf 15033171979) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12282388643) (lf 9150485879449511854132) (lf 12282388643) (lf 12282388643)) (node (lf 14430134419) (lf 1103509463061299236) (lf 14430134419) (lf 14430134419)) (lf 1153058410315284664)) (node (node (lf 1279039888305635348) (lf 9150449835259330035736) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 104466222497946) (lf 136351656640566) (lf 104466222497946) (lf 104466222497946)) (node (lf 122610245001371) (lf 936849886958714892) (lf 122610245001371) (lf 122610245001371)) (lf 3195173))) (node (node (node (lf 1597603) (lf 3457381) (lf 1597603) (lf 1597603)) (node (lf 125906229502117) (lf 963880277192015900) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670172896167501956) (lf 117661435084876) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1892455) (lf 8560172043696106668064) (lf 1892455) (lf 1892455))) (node (node (lf 1695889) (lf 94566456066059) (lf 1695889) (lf 1695889)) (node (lf 846773498580123788) (lf 8043699245025388494892) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 5436465227) (lf 125358956118106) (lf 5436465227) (lf 5436465227)) (node (lf 131407344877742) (lf 999903577189695550) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 84022336846697872777953286) (lf 16644137080) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9002839869819446395028) (lf 117659824472116) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6376054807) (lf 134705744511046) (lf 6376054807) (lf 6376054807)) (lf 17248821441)) (node (node (lf 10805829783) (lf 8633995044390051610648) (lf 10805829783) (lf 10805829783)) (node (lf 12953575607) (lf 116561118134336) (lf 12953575607) (lf 12953575607)) (node (lf 69825498701911) (lf 8560009907512451268628) (lf 69825498701911) (lf 69825498701911)) (lf 3260721))) (node (node (node (lf 13221666949) (lf 3309935) (lf 13221666949) (lf 13221666949)) (node (lf 1035927981531652258) (lf 1008922871206674460) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 5436416069) (lf 136353133035596) (lf 5436416069) (lf 5436416069)) (node (lf 1108016365787996326) (lf 828755801064947750) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 10805715085) (lf 900825483422728199) (lf 10805715085) (lf 10805715085)) (node (lf 12819243183) (lf 117659287601196) (lf 12819243183) (lf 12819243183)) (node (lf 1712209) (lf 9150639026026098540640) (lf 1712209) (lf 1712209)) (lf 1859795)) (node (node (lf 963870386017198226) (lf 7527046284777389129752) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 9076653869361651925142) (lf 8265042165009354391606) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120967255) (lf 7453151215494289850380) (lf 8120967255) (lf 8120967255)) (lf 3326221)) (node (node (lf 87045020344130017658339344) (lf 117657945423896) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 106115691323553) (lf 9150611986836148224064) (lf 106115691323553) (lf 106115691323553)) (node (lf 1008928926708908190) (lf 828747003898052630) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3350935))) (node (node (node (lf 614411) (lf 3416479) (lf 614411) (lf 614411)) (node (lf 1515697) (lf 1053965465221333020) (lf 1515697) (lf 1515697)) (node (lf 120410282221763) (lf 9150611997831264501844) (lf 120410282221763) (lf 120410282221763)) (node (lf 15638241481) (lf 936849889374634032) (lf 15638241481) (lf 15638241481))) (node (node (lf 12013707411) (lf 13690830859) (lf 12013707411) (lf 12013707411)) (node (lf 11879702701) (lf 136350985551916) (lf 11879702701) (lf 11879702701)) (node (lf 1008921229322158224) (lf 16644030584) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 7986798679)) (node (node (lf 12416393365) (lf 8486313005409049673752) (lf 12416393365) (lf 12416393365)) (node (lf 136902151184565) (lf 9150539923744552026166) (lf 136902151184565) (lf 136902151184565)) (node (lf 12691792315561036808216) (lf 7231844329804901122060) (lf 12691792315561036808216) (lf 12691792315561036808216)) (lf 3195163)) (node (node (lf 1008911880453030032) (lf 128653061865496) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 15235326147) (lf 8265105225299742343240) (lf 15235326147) (lf 15235326147)) (node (lf 1013431976714698912) (lf 7231844337501482516506) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3342663)))) (node (node (node (node (lf 548883) (lf 3359067) (lf 548883) (lf 548883)) (node (lf 12148056227) (lf 12214255644) (lf 12148056227) (lf 12148056227)) (node (lf 112713432342661) (lf 9150639012831959007304) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258149) (lf 7674638256163890004000) (lf 7047258149) (lf 7047258149))) (node (node (lf 139275) (lf 819749693805658123) (lf 139275) (lf 139275)) (node (lf 24741897609229) (lf 8265006130714777223212) (lf 24741897609229) (lf 24741897609229)) (node (lf 121509793849541) (lf 126458199326806) (lf 121509793849541) (lf 121509793849541)) (node (lf 1957999) (lf 127555697705030) (lf 1957999) (lf 1957999))) (node (node (lf 99516071190661) (lf 15301640199) (lf 99516071190661) (lf 99516071190661)) (node (lf 1482805) (lf 8412634130898297126964) (lf 1482805) (lf 1482805)) (node (lf 5704933397) (lf 1103512761730449446) (lf 5704933397) (lf 5704933397)) (lf 2105565)) (node (node (lf 1302559) (lf 7896107267041817853976) (lf 1302559) (lf 1302559)) (node (lf 1548469) (lf 7896107289032050409536) (lf 1548469) (lf 1548469)) (node (lf 999920078253801626) (lf 828744804740546580) (lf 999920078253801626) (lf 999920078253801626)) (lf 3227943))) (node (node (node (lf 2483134469) (lf 3539303) (lf 2483134469) (lf 2483134469)) (node (lf 1368103) (lf 13422362652) (lf 1368103) (lf 1368103)) (node (lf 98530627489893313900199942) (lf 8412724216084984234060) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61029808365607) (lf 1071944679626948640) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1433759) (lf 981883680853491723) (lf 1433759) (lf 1433759)) (node (lf 3288719403) (lf 112161729380396) (lf 3288719403) (lf 3288719403)) (node (lf 5302214727) (lf 136354072559706) (lf 5302214727) (lf 5302214727)) (node (lf 1076488969238724782) (lf 1044942872669372484) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 84023517546408279781031942) (lf 900803493189877784) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 34638307581975) (lf 8412724202890844700724) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804653068439) (lf 1103512766159634536) (lf 135804653068439) (lf 135804653068439)) (lf 3195139)) (node (node (lf 12819095707) (lf 7896161310237346398232) (lf 12819095707) (lf 12819095707)) (node (lf 106115691372703) (lf 8634040102376557953088) (lf 106115691372703) (lf 106115691372703)) (node (lf 105784551419033653416149022) (lf 7674593213570546450452) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3391797))) (node (node (node (lf 581639) (lf 3391859) (lf 581639) (lf 581639)) (node (lf 12416589991) (lf 14227767324) (lf 12416589991) (lf 12416589991)) (node (lf 128107132035269) (lf 8486466160781729382484) (lf 128107132035269) (lf 128107132035269)) (node (lf 57731273498697) (lf 882806693175001126) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1450129) (lf 12886040640) (lf 1450129) (lf 1450129)) (node (lf 16040452267) (lf 9150566939844758159404) (lf 16040452267) (lf 16040452267)) (node (lf 12396644407632502292496) (lf 126459138850916) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 2040053)) (node (node (lf 18143619768341) (lf 8412490000317058220056) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115288719541) (lf 9150485880549023481910) (lf 106115288719541) (lf 106115288719541)) (node (lf 8120885273) (lf 8781316788803793485836) (lf 8120885273) (lf 8120885273)) (lf 3260687)) (node (node (lf 87046201075363972785569808) (lf 8412697165899917639704) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 7121298999747529801888) (lf 12885934144) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 6510338129) (lf 855785094336987158) (lf 6510338129) (lf 6510338129)) (lf 3506497))) (node (node (node (lf 1663115) (lf 3441023) (lf 1663115) (lf 1663115)) (node (lf 1044936280432230564) (lf 1053967664244621340) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 129207314768067) (lf 9150639019429028773972) (lf 129207314768067) (lf 129207314768067)) (node (lf 7449960523) (lf 8560199074089963962416) (lf 7449960523) (lf 7449960523))) (node (node (lf 14161207443) (lf 1026937269984591883) (lf 14161207443) (lf 14161207443)) (node (lf 106114751766673) (lf 8412535051706494795828) (lf 106114751766673) (lf 106114751766673)) (node (lf 6107603027) (lf 1103478675661520916) (lf 6107603027) (lf 6107603027)) (lf 16712130775)) (node (node (lf 10404098780955983101962) (lf 7896026202248525037592) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12953526425) (lf 117659958689846) (lf 12953526425) (lf 12953526425)) (node (lf 1794139) (lf 6272631652368769122316) (lf 1794139) (lf 1794139)) (lf 3326235)) (node (node (lf 11476967587) (lf 900814488306286620) (lf 11476967587) (lf 11476967587)) (node (lf 1613893) (lf 9150548940839411433544) (lf 1613893) (lf 1613893)) (node (lf 1859683) (lf 7453223280784909303834) (lf 1859683) (lf 1859683)) (lf 3244363)))) (node (node (node (node (lf 1204357) (lf 3162463) (lf 1204357) (lf 1204357)) (node (lf 125906229436579) (lf 963875879145439260) (lf 125906229436579) (lf 125906229436579)) (node (lf 125908377247941) (lf 1117002667207360584) (lf 125908377247941) (lf 125908377247941)) (node (lf 128108474425541) (lf 909828290536620064) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 385035) (lf 963864884028997643) (lf 385035) (lf 385035)) (node (lf 3020201997) (lf 7896107278036934131756) (lf 3020201997) (lf 3020201997)) (node (lf 121510062301325) (lf 1053959969005453398) (lf 121510062301325) (lf 121510062301325)) (node (lf 69826438291535) (lf 1044946176573243466) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 810731505810817156) (lf 125353654730852) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 169328347742228) (lf 8265096207105371308084) (lf 169328347742228) (lf 169328347742228)) (node (lf 121510330671253) (lf 1103509463866605616) (lf 121510330671253) (lf 121510330671253)) (lf 1810621)) (node (node (lf 6375612447) (lf 8633977029991542095896) (lf 6375612447) (lf 6375612447)) (node (lf 12685058221) (lf 8265060184905422045248) (lf 12685058221) (lf 12685058221)) (node (lf 14832853205) (lf 693635711173345300) (lf 14832853205) (lf 14832853205)) (lf 3162411))) (node (node (node (lf 1155205) (lf 3391851) (lf 1155205) (lf 1155205)) (node (lf 10847144912193109417990) (lf 1008918473160097820) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 98531217821735768159698950) (lf 8634103159368411021388) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 108203214755541699262988326) (lf 8781695102167609573408) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1187857) (lf 12080734260) (lf 1187857) (lf 1187857)) (node (lf 3154468903) (lf 8265096202707324796972) (lf 3154468903) (lf 3154468903)) (node (lf 7449731143) (lf 125359358771296) (lf 7449731143) (lf 7449731143)) (node (lf 1666396739890462770) (lf 1071978764487606342) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 100615985504407) (lf 1008889885857382424) (lf 100615985504407) (lf 100615985504407)) (node (lf 11437512780695877238806) (lf 126455917625396) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 135254360342678) (lf 6051198665889813790732) (lf 135254360342678) (lf 135254360342678)) (lf 3318163)) (node (node (lf 14966841503) (lf 8486457120597125791768) (lf 14966841503) (lf 14966841503)) (node (lf 1581121) (lf 8412724209487914467392) (lf 1581121) (lf 1581121)) (node (lf 123710025195679) (lf 882806691967041556) (lf 123710025195679) (lf 123710025195679)) (lf 3522869))) (node (node (node (lf 13490135185) (lf 3375481) (lf 13490135185) (lf 13490135185)) (node (lf 15637880999) (lf 1053959967663112220) (lf 15637880999) (lf 15637880999)) (node (lf 127557309112516) (lf 119860995244116) (lf 127557309112516) (lf 127557309112516)) (node (lf 1621361843598311496) (lf 999900283486847014) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 14027202705) (lf 13422362635) (lf 14027202705) (lf 14027202705)) (node (lf 1450033) (lf 9150593961442522431532) (lf 1450033) (lf 1450033)) (node (lf 123709085573321) (lf 136354743648356) (lf 123709085573321) (lf 123709085573321)) (lf 2023543)) (node (node (lf 88520954929301) (lf 774702707247513624) (lf 88520954929301) (lf 88520954929301)) (node (lf 12953526455) (lf 8412634131997808754742) (lf 12953526455) (lf 12953526455)) (node (lf 8120868937) (lf 828747003226963980) (lf 8120868937) (lf 8120868937)) (lf 3227925)) (node (node (lf 106113677861009) (lf 8486511163792654336024) (lf 106113677861009) (lf 106113677861009)) (node (lf 9445602264933327044768) (lf 112163608428616) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1585320401457250336) (lf 999900282413105174) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3195205))) (node (node (node (lf 80999653353768227677749252) (lf 864774695634010119) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 10994736874783047434250) (lf 15704342556) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8634058123378647646346) (lf 1117009264277127252) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 131407411765419) (lf 936853188446388286) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1220629) (lf 14362001419) (lf 1220629) (lf 1220629)) (node (lf 3691421747) (lf 8412580087702768582708) (lf 3691421747) (lf 3691421747)) (node (lf 6107586627) (lf 1103509461987557396) (lf 6107586627) (lf 6107586627)) (lf 16577650871)) (node (node (lf 14698143899) (lf 100065759117336) (lf 14698143899) (lf 14698143899)) (node (lf 9150449853405433594008) (lf 123157516910646) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1558297154224209946) (lf 828753600296828940) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3473693)) (node (node (lf 12013854883) (lf 11543085084) (lf 12013854883) (lf 12013854883)) (node (lf 97926681115943860034904130) (lf 981894678385999944) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15772459235) (lf 936849887898239002) (lf 15772459235) (lf 15772459235)) (lf 3244369))))) (node (node (node (node (node (lf 286725) (lf 3391829) (lf 286725) (lf 286725)) (node (lf 29140078338083) (lf 1026919677798285340) (lf 29140078338083) (lf 29140078338083)) (node (lf 117111478853827) (lf 1008916276150272072) (lf 117111478853827) (lf 117111478853827)) (node (lf 15504007331) (lf 8560027928508030550048) (lf 15504007331) (lf 15504007331))) (node (node (lf 112711552868493) (lf 83571339624459) (lf 112711552868493) (lf 112711552868493)) (node (lf 15772000427) (lf 7896017206044386557996) (lf 15772000427) (lf 15772000427)) (node (lf 42336231399437) (lf 8412724221582542372950) (lf 42336231399437) (lf 42336231399437)) (node (lf 129207784521898) (lf 909834889216999492) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 46732801155093) (lf 14630871130) (lf 46732801155093) (lf 46732801155093)) (node (lf 12148170915) (lf 8265042163909842763828) (lf 12148170915) (lf 12148170915)) (node (lf 14295916691) (lf 1103489671583268896) (lf 14295916691) (lf 14295916691)) (lf 141303956185273)) (node (node (lf 15944730714125) (lf 8412580072309605793816) (lf 15944730714125) (lf 15944730714125)) (node (lf 12013887643) (lf 126456051843126) (lf 12013887643) (lf 12013887643)) (node (lf 121510733373595) (lf 882806691430170636) (lf 121510733373595) (lf 121510733373595)) (lf 3244321))) (node (node (node (lf 1597579) (lf 3539297) (lf 1597579) (lf 1597579)) (node (lf 15369412773) (lf 105561572507676) (lf 15369412773) (lf 15369412773)) (node (lf 7822338331541218279556) (lf 9150539935839179931724) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9003056068993060733092) (lf 7674701306558673305632) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1187979) (lf 11543085063) (lf 1187979) (lf 1187979)) (node (lf 103915728511117) (lf 109962706092076) (lf 103915728511117) (lf 103915728511117)) (node (lf 990904631520952460) (lf 8486511200076538052698) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 131407411994831) (lf 1044957171689521246) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 954862087250813060) (lf 15704612970) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 103915996881045) (lf 954862085505450036) (lf 103915996881045) (lf 103915996881045)) (node (lf 1098999269653250196) (lf 134705745166440) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 1720444884563509310)) (node (node (lf 6375596055) (lf 7896125281440327368728) (lf 6375596055) (lf 6375596055)) (node (lf 69823216672815) (lf 7896161332227578953792) (lf 69823216672815) (lf 69823216672815)) (node (lf 1826911) (lf 7231844334202947633172) (lf 1826911) (lf 1826911)) (lf 3178801))) (node (node (node (lf 11074117765) (lf 3162479) (lf 11074117765) (lf 11074117765)) (node (lf 15503581351) (lf 1117004865827602460) (lf 15503581351) (lf 15503581351)) (node (lf 5436416071) (lf 128656551526476) (lf 5436416071) (lf 5436416071)) (node (lf 9076870068535266394278) (lf 936849888569327652) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 5436088337) (lf 981884780365135883) (lf 5436088337) (lf 5436088337)) (node (lf 7449600047) (lf 9150539918246993887276) (lf 7449600047) (lf 7449600047)) (node (lf 14966972619) (lf 9150621011627589025888) (lf 14966972619) (lf 14966972619)) (lf 2023651)) (node (node (lf 118209782210711) (lf 83571339657240) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015642841239) (lf 105565330604086) (lf 105015642841239) (lf 105015642841239)) (node (lf 8120885333) (lf 7010429357724455305228) (lf 8120885333) (lf 8120885333)) (lf 3244301)) (node (node (lf 35736342732817) (lf 8265105198911463276568) (lf 35736342732817) (lf 35736342732817)) (node (lf 175926222913568) (lf 1008911878103760960) (lf 175926222913568) (lf 175926222913568)) (node (lf 1008928926708973774) (lf 8781505944386189901844) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3522871))) (node (node (node (lf 106507) (lf 3539321) (lf 106507) (lf 106507)) (node (lf 1515685) (lf 1117012562409111580) (lf 1515685) (lf 1515685)) (node (lf 113813212455107) (lf 1008922873220038740) (lf 113813212455107) (lf 113813212455107)) (node (lf 15638257865) (lf 936849888971980842) (lf 15638257865) (lf 15638257865))) (node (node (lf 5570224147) (lf 1026932871938015243) (lf 5570224147) (lf 5570224147)) (node (lf 11215908654132681342992) (lf 126455380754476) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8265082710607389065360) (lf 1117019159881777254) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 8523800679)) (node (node (lf 12416393367) (lf 8043591147639215128600) (lf 12416393367) (lf 12416393367)) (node (lf 136901614297241) (lf 8265096208204882935862) (lf 136901614297241) (lf 136901614297241)) (node (lf 8120967193) (lf 8559982881516640485388) (lf 8120967193) (lf 8120967193)) (lf 3277079)) (node (node (lf 1008911880453079192) (lf 125354526933016) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 5033746499) (lf 9150539933640156676168) (lf 5033746499) (lf 5033746499)) (node (lf 141302345490593) (lf 1044917583901933590) (lf 141302345490593) (lf 141302345490593)) (lf 3227975)))) (node (node (node (node (lf 286731) (lf 3227993) (lf 286731) (lf 286731)) (node (lf 55528894275589) (lf 98964502642716) (lf 55528894275589) (lf 55528894275589)) (node (lf 125908377182403) (lf 9150611991234194735176) (lf 125908377182403) (lf 125908377182403)) (node (lf 1876069) (lf 8560036935707285307424) (lf 1876069) (lf 1876069))) (node (node (lf 7527046280383705464964) (lf 229387) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1417261) (lf 8264961094718503436332) (lf 1417261) (lf 1417261)) (node (lf 5167947789) (lf 1008923972731666518) (lf 5167947789) (lf 5167947789)) (node (lf 827469) (lf 111063023042630) (lf 827469) (lf 827469))) (node (node (lf 99516071190675) (lf 15033524320) (lf 99516071190675) (lf 99516071190675)) (node (lf 12282388627) (lf 7896125296833490157620) (lf 12282388627) (lf 12282388627)) (node (lf 14698569923) (lf 134702523793446) (lf 14698569923) (lf 14698569923)) (lf 1121531563521933496)) (node (node (lf 1279039888305635340) (lf 864774699795087384) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 103366039781530) (lf 12214845494) (lf 103366039781530) (lf 103366039781530)) (node (lf 120410684874907) (lf 999900281742016524) (lf 120410684874907) (lf 120410684874907)) (lf 3227941))) (node (node (node (lf 873787397950750852) (lf 3359079) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 125905692565637) (lf 1008916274136809500) (lf 125905692565637) (lf 125905692565637)) (node (lf 56629748359235) (lf 9150548943038434689100) (lf 56629748359235) (lf 56629748359235)) (node (lf 61029942616135) (lf 909815090625691680) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1302667) (lf 819754091852234763) (lf 1302667) (lf 1302667)) (node (lf 846771849111306380) (lf 8265060173910305767468) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5436465223) (lf 126458467762266) (lf 5436465223) (lf 5436465223)) (node (lf 1076488969238724782) (lf 8560199081786545356862) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 84023517438318590189256710) (lf 1032203) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9002857884217955877012) (lf 9150548929844295155764) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5839052823) (lf 134706147213382) (lf 5839052823) (lf 5839052823)) (lf 141303889002688)) (node (node (lf 12819112095) (lf 112160387203096) (lf 12819112095) (lf 12819112095)) (node (lf 12953575599) (lf 9150539929242110165056) (lf 12953575599) (lf 12953575599)) (node (lf 69825364451415) (lf 8781370836397368541204) (lf 69825364451415) (lf 69825364451415)) (lf 3309873))) (node (node (node (lf 13221798021) (lf 3342703) (lf 13221798021) (lf 13221798021)) (node (lf 11879637157) (lf 1026937269984591900) (lf 11879637157) (lf 11879637157)) (node (lf 7047028805) (lf 13691240524) (lf 7047028805) (lf 7047028805)) (node (lf 1108016365720846502) (lf 828759099599880230) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 11879456909) (lf 918839882200645643) (lf 11879456909) (lf 11879456909)) (node (lf 16040468655) (lf 9150548925446248644652) (lf 16040468655) (lf 16040468655)) (node (lf 53331750395977) (lf 136354475212896) (lf 53331750395977) (lf 53331750395977)) (lf 1859763)) (node (node (lf 963870386419859607) (lf 7822194189957278826520) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 9076626847213796245654) (lf 8412616117599299239990) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510272537) (lf 7674512144379207122956) (lf 6510272537) (lf 6510272537)) (lf 3162383)) (node (node (lf 87046200935750735069642768) (lf 9150548914451132366872) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 141300197744817) (lf 126456722931776) (lf 141300197744817) (lf 141300197744817)) (node (lf 1008928926440472734) (lf 828750302432985110) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3375425))) (node (node (node (lf 1155211) (lf 3359103) (lf 1155211) (lf 1155211)) (node (lf 15637881009) (lf 15033171996) (lf 15637881009) (lf 15637881009)) (node (lf 129206375243971) (lf 1026937271729553492) (lf 129206375243971) (lf 129206375243971)) (node (lf 16712016073) (lf 999900284157935664) (lf 16712016073) (lf 16712016073))) (node (node (lf 14161191059) (lf 13691347020) (lf 14161191059) (lf 14161191059)) (node (lf 12953460911) (lf 11543756844) (lf 12953460911) (lf 12953460911)) (node (lf 1008921229187940496) (lf 134702523580428) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 7986798647)) (node (node (lf 12416458905) (lf 98966247473176) (lf 12416458905) (lf 12416458905)) (node (lf 12416622745) (lf 954863185017077814) (lf 12416622745) (lf 12416622745)) (node (lf 12691900407449786155032) (lf 720652910891106316) (lf 12691900407449786155032) (lf 12691900407449786155032)) (lf 3244315)) (node (node (lf 2617548835) (lf 136349643374616) (lf 2617548835) (lf 2617548835)) (node (lf 14161633475) (lf 8412679177889687191624) (lf 14161633475) (lf 14161633475)) (node (lf 1153045214564941984) (lf 720660607472500762) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3424585)))) (node (node (node (node (lf 548899) (lf 3391835) (lf 548899) (lf 548899)) (node (lf 15369281699) (lf 900825483422728220) (lf 15369281699) (lf 15369281699)) (node (lf 125908377215173) (lf 1053952272424058952) (lf 125908377215173) (lf 125908377215173)) (node (lf 57731139018789) (lf 8560081971703559094304) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 139271) (lf 900814488306286603) (lf 139271) (lf 139271)) (node (lf 26941055082509) (lf 105564659515436) (lf 26941055082509) (lf 26941055082509)) (node (lf 112713566560397) (lf 9150621006130030886998) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826438324327) (lf 130854232637510) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 117108257235077) (lf 15301640203) (lf 117108257235077) (lf 117108257235077)) (node (lf 29140480991253) (lf 112162266251316) (lf 29140480991253) (lf 29140480991253)) (node (lf 5704818709) (lf 134702523826218) (lf 5704818709) (lf 5704818709)) (lf 2105533)) (node (node (lf 2214846491) (lf 8265042148516679974936) (lf 2214846491) (lf 2214846491)) (node (lf 1548461) (lf 8265042170506912530496) (lf 1548461) (lf 1548461)) (node (lf 990912328639266970) (lf 8781325800401094754324) (lf 990912328639266970) (lf 990912328639266970)) (lf 3260711))) (node (node (node (lf 4630618117) (lf 3228009) (lf 4630618117) (lf 4630618117)) (node (lf 56628540137507) (lf 1117002666804314140) (lf 56628540137507) (lf 56628540137507)) (node (lf 98531217785703672605851654) (lf 8634085144969901506636) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61029808136231) (lf 8560199065293870940192) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1695903) (lf 1026919677798285323) (lf 1695903) (lf 1695903)) (node (lf 3288719399) (lf 9150503889449974857772) (lf 3288719399) (lf 3288719399)) (node (lf 6375989323) (lf 14630764634) (lf 6375989323) (lf 6375989323)) (node (lf 974899) (lf 8560226106682844512324) (lf 974899) (lf 974899))) (node (node (lf 87421443301523) (lf 954846689523630104) (lf 87421443301523) (lf 87421443301523)) (node (lf 11437260579116744491030) (lf 123157382692916) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 135254830145746) (lf 5534689831825006821388) (lf 135254830145746) (lf 135254830145746)) (lf 3227907)) (node (node (lf 14966579355) (lf 8043735262827291246616) (lf 14966579355) (lf 14966579355)) (node (lf 12819292335) (lf 117660629778496) (lf 12819292335) (lf 12819292335)) (node (lf 105785658228184424664121374) (lf 7453250299084138692628) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3424565))) (node (node (node (lf 1253509) (lf 3424627) (lf 1253509) (lf 1253509)) (node (lf 1450151) (lf 116556688949276) (lf 1450151) (lf 1450151)) (node (lf 14027399365) (lf 117661971955796) (lf 14027399365) (lf 14027399365)) (node (lf 66527500755017) (lf 101166210400294) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1712273) (lf 105561572507659) (lf 1712273) (lf 1712273)) (node (lf 12819226791) (lf 8412724198492798189612) (lf 12819226791) (lf 12819226791)) (node (lf 12396644407632502259728) (lf 128658162139236) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 2007269)) (node (node (lf 1677910037) (lf 8486276976612030644248) (lf 1677910037) (lf 1677910037)) (node (lf 12416639157) (lf 900819989488533558) (lf 12416639157) (lf 12416639157)) (node (lf 6510256201) (lf 6051225687487578062860) (lf 6510256201) (lf 6510256201)) (lf 3293455)) (node (node (lf 106113677910169) (lf 119856968712216) (lf 106113677910169) (lf 106113677910169)) (node (lf 9445602264933595545776) (lf 7896125307828606435400) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 6510338081) (lf 882806692101259286) (lf 6510338081) (lf 6510338081)) (lf 3522881))) (node (node (node (lf 1155085) (lf 3506559) (lf 1155085) (lf 1155085)) (node (lf 1400875) (lf 15301640220) (lf 1400875) (lf 1400875)) (node (lf 8043708269824413548682) (lf 1053958869493825620) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 61030076604459) (lf 882809992917844030) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 12013756563) (lf 14227767303) (lf 12013756563) (lf 12013756563)) (node (lf 12953460881) (lf 100067638165556) (lf 12953460881) (lf 12953460881)) (node (lf 5704933443) (lf 134702523645972) (lf 5704933443) (lf 5704933443)) (lf 16712130743)) (node (node (lf 85232590831888008332066826) (lf 8264961083723387158552) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711688377) (lf 119858981978166) (lf 16711688377) (lf 16711688377)) (node (lf 52232909840411) (lf 7010501415318493364236) (lf 52232909840411) (lf 52232909840411)) (lf 3375389)) (node (node (lf 12013838499) (lf 918828887084204060) (lf 12013838499) (lf 12013838499)) (node (lf 46734412161093) (lf 963880279876485192) (lf 46734412161093) (lf 46734412161093)) (node (lf 6913040483) (lf 828753601236353050) (lf 6913040483) (lf 6913040483)) (lf 3342667)))) (node (node (node (node (lf 1335429) (lf 3211615) (lf 1335429) (lf 1335429)) (node (lf 12148121765) (lf 1026926274868150300) (lf 12148121765) (lf 12148121765)) (node (lf 117111747289221) (lf 7896161338824648720460) (lf 117111747289221) (lf 117111747289221)) (node (lf 125909316706469) (lf 936849888300892192) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 647179) (lf 981879282806915083) (lf 647179) (lf 647179)) (node (lf 97318390292645) (lf 8265042159511796252716) (lf 97318390292645) (lf 97318390292645)) (node (lf 121509793800333) (lf 136353804124246) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826438291503) (lf 1071967774337515594) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 954846693886673028) (lf 15435874315) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 101716973740181) (lf 8412670159695316156468) (lf 101716973740181) (lf 101716973740181)) (node (lf 1098999269653364932) (lf 134703329247300) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 140753864720572)) (node (node (lf 2080595991) (lf 109961363914776) (lf 2080595991) (lf 2080595991)) (node (lf 1564735) (lf 8412634137495366893632) (lf 1564735) (lf 1564735)) (node (lf 14832853197) (lf 7453178241490100633620) (lf 14832853197) (lf 14832853197)) (lf 3195179))) (node (node (node (lf 1220741) (lf 3441003) (lf 1220741) (lf 1220741)) (node (lf 88859811120685952352403462) (lf 1026932871938015260) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1646665) (lf 125358016593996) (lf 1646665) (lf 1646665)) (node (lf 131407277777123) (lf 828753601907441700) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 2214731789) (lf 98964502642699) (lf 2214731789) (lf 2214731789)) (node (lf 4228243499) (lf 8412670155297269645356) (lf 4228243499) (lf 4228243499)) (node (lf 7449862223) (lf 9150612004428334268512) (lf 7449862223) (lf 7449862223)) (node (lf 2023669) (lf 1071984262045827142) (lf 2023669) (lf 2023669))) (node (node (lf 118208171548823) (lf 1026904284635299864) (lf 118208171548823) (lf 118208171548823)) (node (lf 11437512784544503480342) (lf 128654940913716) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 135254830145686) (lf 6124985642184786214924) (lf 135254830145686) (lf 135254830145686)) (lf 3449251)) (node (node (lf 1318945) (lf 116558433779736) (lf 1318945) (lf 1318945)) (node (lf 35738356162593) (lf 8486511185782886891584) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025162959) (lf 101165002440724) (lf 123710025162959) (lf 123710025162959)) (lf 3359031))) (node (node (node (lf 1646737) (lf 3408249) (lf 1646737) (lf 1646737)) (node (lf 1908903) (lf 14362001436) (lf 1908903) (lf 1908903)) (node (lf 1663051) (lf 8412724220483030745172) (lf 1663051) (lf 1663051)) (node (lf 136904835916005) (lf 1044936279760633894) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1204243) (lf 13422911560) (lf 1204243) (lf 1204243)) (node (lf 35737416622125) (lf 8634103141776224976940) (lf 35737416622125) (lf 35737416622125)) (node (lf 123709085556937) (lf 15301853284) (lf 123709085556937) (lf 123709085556937)) (lf 8523817079)) (node (node (lf 10268893333) (lf 7379508360984463310872) (lf 10268893333) (lf 10268893333)) (node (lf 106115288719513) (lf 8633995060882726027318) (lf 106115288719513) (lf 106115288719513)) (node (lf 5704851481) (lf 7231817308207136849932) (lf 5704851481) (lf 5704851481)) (lf 3326229)) (node (node (lf 123708011454617) (lf 8634085116382599184408) (lf 123708011454617) (lf 123708011454617)) (node (lf 9445602263833815416992) (lf 7896161336625625464904) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 123710025212113) (lf 1044936278686892054) (lf 123710025212113) (lf 123710025212113)) (lf 3227973))) (node (node (node (lf 81000833945388945089052676) (lf 918817891967762443) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11745468587) (lf 1117021358502264860) (lf 11745468587) (lf 11745468587)) (node (lf 8634058124478159274122) (lf 8412697199984778100822) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 129207851638955) (lf 999903583229689918) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 29139004465171) (lf 117656200593419) (lf 29139004465171) (lf 29139004465171)) (node (lf 3557187619) (lf 105565196386356) (lf 3557187619) (lf 3557187619)) (node (lf 6107586579) (lf 1103512760522489876) (lf 6107586579) (lf 6107586579)) (lf 1117028512710705334)) (node (node (lf 14698111123) (lf 7379562404179991855128) (lf 14698111123) (lf 14698111123)) (node (lf 12819341467) (lf 9150593966940080570422) (lf 12819341467) (lf 12819341467)) (node (lf 1558295504352788506) (lf 7453232280287582666764) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3490077)) (node (node (lf 12013887651) (lf 1116987273641295900) (lf 12013887651) (lf 12013887651)) (node (lf 97926090784102505085681668) (lf 8486511190180933402696) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15369789635) (lf 999900282681540634) (lf 15369789635) (lf 15369789635)) (lf 3260753))))) (node (node (node (node (node (lf 548869) (lf 3490133) (lf 548869) (lf 548869)) (node (lf 55528894275619) (lf 1035926877187244060) (lf 55528894275619) (lf 55528894275619)) (node (lf 125907571876035) (lf 8486529204579442917448) (lf 125907571876035) (lf 125907571876035)) (node (lf 15772442819) (lf 828753601639006240) (lf 15772442819) (lf 15772442819))) (node (node (lf 112711552835717) (lf 109960491499548) (lf 112711552835717) (lf 112711552835717)) (node (lf 15772016811) (lf 98967589650476) (lf 15772016811) (lf 15772016811)) (node (lf 5167996941) (lf 8486511197877514797142) (lf 5167996941) (lf 5167996941)) (node (lf 876645) (lf 936856486981271620) (lf 876645) (lf 876645))) (node (node (lf 46732801187861) (lf 119855223881739) (lf 46732801187861) (lf 46732801187861)) (node (lf 12148170899) (lf 8412616116499787612212) (lf 12148170899) (lf 12148170899)) (node (lf 14698602707) (lf 1103509462792863776) (lf 14698602707) (lf 14698602707)) (lf 1153058410315284712)) (node (node (lf 18143888187405) (lf 8486367048604578218008) (lf 18143888187405) (lf 18143888187405)) (node (lf 104466222563498) (lf 1035927978309894198) (lf 104466222563498) (lf 104466222563498)) (node (lf 122610245066955) (lf 101164465569804) (lf 122610245066955) (lf 122610245066955)) (lf 3277089))) (node (node (node (lf 1335443) (lf 3375461) (lf 1335443) (lf 1335443)) (node (lf 15369281669) (lf 918844280247222300) (lf 15369281669) (lf 15369281669)) (node (lf 8412634141899923931268) (lf 954875279644983372) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1099004218327990436) (lf 8191210140623480274976) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1302673) (lf 11543085067) (lf 1302673) (lf 1302673)) (node (lf 846773498580123812) (lf 9150485875051465343020) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 990906280989720716) (lf 123159932829786) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 131407411994799) (lf 1071978769453793374) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1237015) (lf 128652189614186) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424759972) (lf 8265105214304626065460) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761367) (lf 1103509464806129726) (lf 1761367) (lf 1761367)) (lf 17249018081)) (node (node (lf 6375858207) (lf 8265060162915189489688) (lf 6375858207) (lf 6375858207)) (node (lf 11732417495893667069982) (lf 8412670166292385923136) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 53332690034775) (lf 720657308937617428) (lf 53332690034775) (lf 53332690034775)) (lf 3211569))) (node (node (node (lf 13221601413) (lf 3244399) (lf 13221601413) (lf 13221601413)) (node (lf 15503646887) (lf 963886874261880860) (lf 15503646887) (lf 15503646887)) (node (lf 57729796874311) (lf 9150639015030982262860) (lf 57729796874311) (lf 57729796874311)) (node (lf 1071984270166999206) (lf 999900283352629284) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 5436219409) (lf 1026920777309929483) (lf 5436219409) (lf 5436219409)) (node (lf 11879702699) (lf 954857687458938924) (lf 11879702699) (lf 11879702699)) (node (lf 16040714443) (lf 1035951068054077536) (lf 16040714443) (lf 16040714443)) (lf 2023635)) (node (node (lf 819742003801809042) (lf 7084324427007554584600) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 7010591510958326464662) (lf 7527172402059630149686) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5839167513) (lf 7231790286609372577804) (lf 5839167513) (lf 5839167513)) (lf 3260685)) (node (node (lf 53330676293661) (lf 8412679151501408124952) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691421873) (lf 8634103152771341254720) (lf 106115691421873) (lf 106115691421873)) (node (lf 8265145767599913156766) (lf 936830091722801172) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3244351))) (node (node (node (lf 221195) (lf 3187075) (lf 221195) (lf 221195)) (node (lf 15637880997) (lf 1026943867054456860) (lf 15637880997) (lf 15637880997)) (node (lf 120410416455883) (lf 8634103163766457532500) (lf 120410416455883) (lf 120410416455883)) (node (lf 136904835899593) (lf 101166881488944) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10134659219) (lf 1026932874555457612) (lf 10134659219) (lf 10134659219)) (node (lf 1369129474381430800) (lf 128654404042796) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 941365585509941392) (lf 136355146301546) (lf 941365585509941392) (lf 941365585509941392)) (lf 8523800663)) (node (node (lf 10805780629) (lf 8264952076524132401176) (lf 10805780629) (lf 10805780629)) (node (lf 12953526453) (lf 8634031089679745056822) (lf 12953526453) (lf 12953526453)) (node (lf 8120770585) (lf 8781343810401557757964) (lf 8120770585) (lf 8120770585)) (lf 3326231)) (node (node (lf 1008911880453079184) (lf 1026904286380720152) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13624713411) (lf 954873080621727816) (lf 13624713411) (lf 13624713411)) (node (lf 123709890896033) (lf 8560226081394077073430) (lf 123709890896033) (lf 123709890896033)) (lf 3260743)))) (node (node (node (node (lf 548875) (lf 3277145) (lf 548875) (lf 548875)) (node (lf 10773348923200854310916) (lf 864791188308672540) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 117111747322053) (lf 126457259802696) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047258211) (lf 765699902281170976) (lf 7047258211) (lf 7047258211))) (node (node (lf 918828891648401546) (lf 8455946251) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 26941055131685) (lf 100067101294636) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724082885) (lf 125358687682646) (lf 114912724082885) (lf 114912724082885)) (node (lf 827437) (lf 114361557975110) (lf 827437) (lf 827437))) (node (node (lf 117108257235091) (lf 1117015862219309152) (lf 117108257235091) (lf 117108257235091)) (node (lf 1466531) (lf 8043699249423435006004) (lf 1466531) (lf 1466531)) (node (lf 14698569875) (lf 134701315047462) (lf 14698569875) (lf 14698569875)) (lf 1153058410180968632)) (node (node (lf 1279038238836817932) (lf 7527172385566955733016) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 104465551409306) (lf 7527172407557188288576) (lf 104465551409306) (lf 104465551409306)) (node (lf 999920078253867210) (lf 1044936278015803404) (lf 999920078253867210) (lf 999920078253867210)) (lf 3162407))) (node (node (node (lf 1089541) (lf 3424615) (lf 1089541) (lf 1089541)) (node (lf 125906229436549) (lf 1026930672914726940) (lf 125906229436549) (lf 125906229436549)) (node (lf 56630151028807) (lf 8412697194487219961932) (lf 56630151028807) (lf 56630151028807)) (node (lf 61029942616103) (lf 936836688792567840) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1433739) (lf 918833285130780683) (lf 1433739) (lf 1433739)) (node (lf 846773498580074636) (lf 8412634126500250615852) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6376005711) (lf 1035947769519194202) (lf 6376005711) (lf 6376005711)) (node (lf 131407344681134) (lf 8191291221909447508030) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 84023517546404981246148614) (lf 774702701744455704) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9002857885867424645268) (lf 8412697181293080428596) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 52232641470487) (lf 1103509465611436106) (lf 52232641470487) (lf 52232641470487)) (lf 3162371)) (node (node (lf 14966595743) (lf 9150503878454858579992) (lf 14966595743) (lf 14966595743)) (node (lf 12953575583) (lf 8265105220901695832128) (lf 12953575583) (lf 12953575583)) (node (lf 69825364451407) (lf 7674584206371291693076) (lf 69825364451407) (lf 69825364451407)) (lf 3326257))) (node (node (node (lf 188423) (lf 3482023) (lf 188423) (lf 188423)) (node (lf 1368229) (lf 1035944469373550620) (lf 1368229) (lf 1368229)) (node (lf 7047094345) (lf 8265105231896812109908) (lf 7047094345) (lf 7047094345)) (node (lf 1908841) (lf 8781442903887011250214) (lf 1908841) (lf 1908841))) (node (node (lf 14026940557) (lf 1026926274868150283) (lf 14026940557) (lf 14026940557)) (node (lf 11745452199) (lf 8412697176895033917484) (lf 11745452199) (lf 11745452199)) (node (lf 101553310987325458780586000) (lf 15033417824) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 1728691)) (node (node (lf 963870386419851410) (lf 7895981166252251250712) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 9076653869361651826838) (lf 8633977046484216512566) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120885321) (lf 8191020978444014092300) (lf 8120885321) (lf 8120885321)) (lf 3211535)) (node (node (lf 87046201075363972919820304) (lf 963853891597418520) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 106115557105825) (lf 128655746220096) (lf 106115557105825) (lf 106115557105825)) (node (lf 1004422578034032798) (lf 828753600967917590) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3408193))) (node (node (node (lf 1269899) (lf 3383707) (lf 1269899) (lf 1269899)) (node (lf 1908913) (lf 1117015860944044060) (lf 1908913) (lf 1908913)) (node (lf 129207314784459) (lf 126458065109076) (lf 129207314784459) (lf 129207314784459)) (node (lf 1117020816129425608) (lf 1044936280431722544) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 10403111059) (lf 1117004867103031372) (lf 10403111059) (lf 10403111059)) (node (lf 12953460909) (lf 1116987274044571692) (lf 12953460909) (lf 12953460909)) (node (lf 1728595) (lf 1103472078591655956) (lf 1728595) (lf 1728595)) (lf 7986667575)) (node (node (lf 828750302635278484) (lf 810731504266543128) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 16711622837) (lf 8412679167994082541622) (lf 16711622837) (lf 16711622837)) (node (lf 12691900401952093700120) (lf 7674566187574735667212) (lf 12691900401952093700120) (lf 12691900401952093700120)) (lf 3277083)) (node (node (lf 2885984291) (lf 10201579544) (lf 2885984291) (lf 2885984291)) (node (lf 15235375299) (lf 8634040106774604464200) (lf 15235375299) (lf 15235375299)) (node (lf 1153045214564843680) (lf 7674566195271317061658) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3490121)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490139) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517413499043) (lf 918839882200645660) (lf 99517413499043) (lf 99517413499043)) (node (lf 117111478853765) (lf 136352864600136) (lf 117111478853765) (lf 117111478853765)) (node (lf 6778560549) (lf 855785095008075808) (lf 6778560549) (lf 6778560549))) (node (node (lf 385041) (lf 918828887084204043) (lf 385041) (lf 385041)) (node (lf 3288703013) (lf 7527172396562072010796) (lf 3288703013) (lf 3288703013)) (node (lf 121509793849485) (lf 1035945570495938646) (lf 121509793849485) (lf 121509793849485)) (node (lf 69826438324303) (lf 936859785516154954) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 117110136316053) (lf 15301959780) (lf 117110136316053) (lf 117110136316053)) (node (lf 169328347856932) (lf 7896161325630509187124) (lf 169328347856932) (lf 169328347856932)) (node (lf 1531270608053633044) (lf 1103509463463952426) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 2007261)) (node (node (lf 2214846487) (lf 8412616101106624823320) (lf 2214846487) (lf 2214846487)) (node (lf 12953559221) (lf 8633977051981774651456) (lf 12953559221) (lf 12953559221)) (node (lf 999919527894007962) (lf 828747003763834900) (lf 999919527894007962) (lf 999919527894007962)) (lf 3309863))) (node (node (node (lf 2483200005) (lf 3309929) (lf 2483200005) (lf 2483200005)) (node (lf 10846928735012479320070) (lf 963882476215304220) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 98531217821732469624815622) (lf 123158993305676) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108203214782563847118798918) (lf 8560226086891635212320) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1695919) (lf 12080021511) (lf 1695919) (lf 1695919)) (node (lf 4228259887) (lf 918828890439909420) (lf 4228259887) (lf 4228259887)) (node (lf 7449731147) (lf 1117012562812010586) (lf 7449731147) (lf 7449731147)) (node (lf 811059) (lf 1044949469739221062) (lf 811059) (lf 811059))) (node (node (lf 100615582834835) (lf 963853888912588824) (lf 100615582834835) (lf 100615582834835)) (node (lf 11437512784544503578662) (lf 9150593965840568942644) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122060220809366) (lf 5682263784414951669772) (lf 122060220809366) (lf 122060220809366)) (lf 3260675)) (node (node (lf 12819095703) (lf 8265096191712208519192) (lf 12819095703) (lf 12819095703)) (node (lf 12819292319) (lf 9150548936441364922432) (lf 12819292319) (lf 12819292319)) (node (lf 123710025195735) (lf 7674638249566820237332) (lf 123710025195735) (lf 123710025195735)) (lf 3473717))) (node (node (node (lf 1646725) (lf 3506547) (lf 1646725) (lf 1646725)) (node (lf 15637815463) (lf 1008923970718318620) (lf 15637815463) (lf 15637815463)) (node (lf 15638012101) (lf 9150548947436481200212) (lf 15638012101) (lf 15638012101)) (node (lf 66527500738633) (lf 909828290939273254) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 11879587985) (lf 1008916277022687304) (lf 11879587985) (lf 11879587985)) (node (lf 16040452263) (lf 8634085127377715462188) (lf 16040452263) (lf 16040452263)) (node (lf 114912858317001) (lf 9150639028225121796196) (lf 114912858317001) (lf 114912858317001)) (lf 2007253)) (node (node (lf 2214797335) (lf 94568200896536) (lf 2214797335) (lf 2214797335)) (node (lf 101717107974297) (lf 7822338321638029361206) (lf 101717107974297) (lf 101717107974297)) (node (lf 8120967253) (lf 6125012663782550487052) (lf 8120967253) (lf 8120967253)) (lf 3326223)) (node (node (lf 123705863954585) (lf 981868290106933272) (lf 123705863954585) (lf 123705863954585)) (node (lf 9445602264933595545760) (lf 8265060189303468556360) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 53332689952801) (lf 101165136658454) (lf 53332689952801) (lf 53332689952801)) (lf 3547567))) (node (node (node (lf 24740957921293) (lf 3539327) (lf 24740957921293) (lf 24740957921293)) (node (lf 10994466657705893576714) (lf 1117018059967332380) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 8634004080183119200394) (lf 136353669906516) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13355938164155175485482) (lf 104465953243198) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 14161240211) (lf 14227767307) (lf 14161240211) (lf 14161240211)) (node (lf 864788446912544912) (lf 7527136372163099492404) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6107619411) (lf 1103489670777962516) (lf 6107619411) (lf 6107619411)) (lf 16577781975)) (node (node (lf 10404368998033136959498) (lf 8412535036313332006936) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 136902151184537) (lf 8486511180285328752694) (lf 136902151184537) (lf 136902151184537)) (node (lf 1558297154224275530) (lf 7453223273088327909388) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3391773)) (node (node (lf 15235063971) (lf 954857684640038940) (lf 15235063971) (lf 15235063971)) (node (lf 55531042054213) (lf 8265123239698251857992) (lf 55531042054213) (lf 55531042054213)) (node (lf 7181492323) (lf 7453250302382673575962) (lf 7181492323) (lf 7181492323)) (lf 3178833)))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 1597573) (lf 1597573)) (node (lf 11611185285) (lf 1035933474257109020) (lf 11611185285) (lf 11611185285)) (node (lf 125907840311429) (lf 8265096220299510841420) (lf 125907840311429) (lf 125907840311429)) (node (lf 128108474179749) (lf 999900283084193824) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 647199) (lf 1026915279751708683) (lf 647199) (lf 647199)) (node (lf 97318390292621) (lf 8412616112101741101100) (lf 97318390292621) (lf 97318390292621)) (node (lf 990906280989769924) (lf 14362329174) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 13503516619794991923246) (lf 999913478834339920) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 954862087250813074) (lf 15436177510) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 99517816152213) (lf 8486457135990288580660) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098999269653364884) (lf 16443179078) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 69826438225983)) (node (node (lf 4228112411) (lf 9150485864056349065240) (lf 4228112411) (lf 4228112411)) (node (lf 35738356211743) (lf 8633995066380284166208) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101305045) (lf 7674539170375017906196) (lf 15101305045) (lf 15101305045)) (lf 3244331))) (node (node (node (lf 1351813) (lf 3457387) (lf 1351813) (lf 1351813)) (node (lf 11745419427) (lf 1035940071326973980) (lf 11745419427) (lf 11745419427)) (node (lf 44535120453701) (lf 9150611993433217990732) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108608643239) (lf 7453250307880231714852) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 3288473613) (lf 918834384642424843) (lf 3288473613) (lf 3288473613)) (node (lf 7449468971) (lf 8486457131592242069548) (lf 7449468971) (lf 7449468971)) (node (lf 14027448523) (lf 1026943868799320160) (lf 14027448523) (lf 14027448523)) (node (lf 2007267) (lf 8560226109981379395658) (lf 2007267) (lf 2007267))) (node (node (lf 118209782161559) (lf 1035911484024258584) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107957911) (lf 136351522422836) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108007568553951382) (lf 6272559594774731063308) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3547567)) (node (node (lf 35736342749213) (lf 9150539907251877609496) (lf 35736342749213) (lf 35736342749213)) (node (lf 175926223028272) (lf 8634085138372831739968) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025162911) (lf 936849887495585812) (lf 123710025162911) (lf 123710025162911)) (lf 3408183))) (node (node (node (lf 1646745) (lf 3424633) (lf 1646745) (lf 1646745)) (node (lf 12416589989) (lf 1117010363385823260) (lf 12416589989) (lf 12416589989)) (node (lf 58829979623499) (lf 8634085149367948017748) (lf 58829979623499) (lf 58829979623499)) (node (lf 128108608659657) (lf 1071957877524906022) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1543675923) (lf 109959619084299) (lf 1543675923) (lf 1543675923)) (node (lf 35737416605713) (lf 125355869110316) (lf 35737416605713) (lf 35737416605713)) (node (lf 123709085556881) (lf 128658296356966) (lf 123709085556881) (lf 123709085556881)) (lf 8121147495)) (node (node (lf 101715094462613) (lf 7527082313574408159256) (lf 101715094462613) (lf 101715094462613)) (node (lf 136902151184567) (lf 112162400469046) (lf 136902151184567) (lf 136902151184567)) (node (lf 8120868889) (lf 693631313126834188) (lf 8120868889) (lf 8120868889)) (lf 3162391)) (node (node (lf 123708011454609) (lf 123155503644696) (lf 123708011454609) (lf 123708011454609)) (node (lf 1597507) (lf 8265096218100487585864) (lf 1597507) (lf 1597507)) (node (lf 123710025212065) (lf 1071957876451164182) (lf 123710025212065) (lf 123710025212065)) (lf 3342661))) (node (node (node (lf 81000834017446539126980612) (lf 1026904284635267083) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 129204361732267) (lf 16643981340) (lf 129204361732267) (lf 129204361732267)) (node (lf 1679437) (lf 8486484176279750525014) (lf 1679437) (lf 1679437)) (node (lf 130857656139978) (lf 1044939579503476798) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 46732801122323) (lf 1026940568519524363) (lf 46732801122323) (lf 46732801122323)) (node (lf 3557187603) (lf 7527172400960118521908) (lf 3557187603) (lf 3557187603)) (node (lf 14430150867) (lf 134702523662358) (lf 14430150867) (lf 14430150867)) (lf 2039929)) (node (node (lf 981871590588432522) (lf 7822284261949826400280) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12684976283) (lf 1008906380545622070) (lf 12684976283) (lf 12684976283)) (node (lf 12765570287405265141786) (lf 828755799320117260) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3522845)) (node (node (lf 15235113123) (lf 900818886352863260) (lf 15235113123) (lf 15235113123)) (node (lf 97926681079912863791333380) (lf 8634085142770878251080) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369789603) (lf 8560226083593100328986) (lf 15369789603) (lf 15369789603)) (lf 3293521))))) (node (node (node (node (node (lf 286727) (lf 3539285) (lf 286727) (lf 286727)) (node (lf 29140078338053) (lf 12080021532) (lf 29140078338053) (lf 29140078338053)) (node (lf 117111747289283) (lf 8634103157169387765832) (lf 117111747289283) (lf 117111747289283)) (node (lf 15772442787) (lf 747685503771656224) (lf 15772442787) (lf 15772442787))) (node (node (lf 774698310208405636) (lf 112155286536203) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 15771984035) (lf 9150395803058917769260) (lf 15771984035) (lf 15771984035)) (node (lf 44535388872717) (lf 123159664394326) (lf 44535388872717) (lf 44535388872717)) (node (lf 876621) (lf 999906881764573252) (lf 876621) (lf 876621))) (node (node (lf 83418980732527781374738436) (lf 1026943867054456843) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1499315) (lf 109963242962996) (lf 1499315) (lf 1499315)) (node (lf 14430134467) (lf 134702523777060) (lf 14430134467) (lf 14430134467)) (lf 9445854497302812360888)) (node (node (lf 10477894764999764770828) (lf 105563317338136) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 104466222563482) (lf 128655075131446) (lf 104466222563482) (lf 104466222563482)) (node (lf 122610245066907) (lf 909828289194442764) (lf 122610245066907) (lf 122610245066907)) (lf 3326241))) (node (node (node (lf 1597587) (lf 3391845) (lf 1597587) (lf 1597587)) (node (lf 99517413499013) (lf 954873077803057180) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412670170696942895236) (lf 8265105227498765598796) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1099005867796758692) (lf 882793492593016864) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 1433745) (lf 11543863340) (lf 1433745) (lf 1433745)) (node (lf 792728653582860428) (lf 7822338316140471222316) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1695823) (lf 9150593986731289870426) (lf 1695823) (lf 1695823)) (node (lf 131407344877774) (lf 1071984267011932264) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 47832447000599) (lf 16643981323) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002857885867424759956) (lf 8412679166894570913844) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6376054855) (lf 1103509465208782916) (lf 6376054855) (lf 6376054855)) (lf 17249018049)) (node (node (lf 10805829787) (lf 8412634115505134338072) (lf 10805829787) (lf 10805829787)) (node (lf 11732696719070564040734) (lf 8634031095177303195712) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 69825498701915) (lf 7674566191972782178324) (lf 69825498701915) (lf 69825498701915)) (lf 3244337))) (node (node (node (lf 11074183301) (lf 3285391) (lf 11074183301) (lf 11074183301)) (node (lf 127005875298467) (lf 981901273039798300) (lf 127005875298467) (lf 127005875298467)) (node (lf 7047028807) (lf 1053954471447314508) (lf 7047028807) (lf 7047028807)) (node (lf 1108013067185963174) (lf 1044936279626416164) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 1187981) (lf 12214255627) (lf 1187981) (lf 1187981)) (node (lf 11879702695) (lf 8265105209906579554348) (lf 11879702695) (lf 11879702695)) (node (lf 16040845519) (lf 128657893703776) (lf 16040845519) (lf 16040845519)) (lf 2023603)) (node (node (lf 963857191877664914) (lf 7379472332187444281368) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 9076653869361651925158) (lf 7822320307239519846454) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510272585) (lf 666609715362562060) (lf 6510272585) (lf 6510272585)) (lf 3293453)) (node (node (lf 53330676293657) (lf 8486466127796380549144) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115691389089) (lf 125357211287616) (lf 106115691389089) (lf 106115691389089)) (node (lf 1008928926708973726) (lf 8560226080294565445652) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3326271))) (node (node (node (lf 352267) (lf 3219847) (lf 352267) (lf 352267)) (node (lf 1908901) (lf 1035951066443415580) (lf 1908901) (lf 1908901)) (node (lf 129206509478091) (lf 125358553464916) (lf 129206509478091) (lf 129206509478091)) (node (lf 16712016101) (lf 909828291610361904) (lf 16712016101) (lf 16712016101))) (node (node (lf 10403094675) (lf 1053954472319729740) (lf 10403094675) (lf 10403094675)) (node (lf 1369129474381414416) (lf 9150638997438796218412) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1008921229322190992) (lf 15704506474) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 8523800631)) (node (node (lf 101715631349909) (lf 8412526029114077249560) (lf 101715631349909) (lf 101715631349909)) (node (lf 106115288703129) (lf 116560447045686) (lf 106115288703129) (lf 106115288703129)) (node (lf 12691900407449786155080) (lf 828750301761896460) (lf 12691900407449786155080) (lf 12691900407449786155080)) (lf 3162395)) (node (node (lf 8265006124671624741008) (lf 126454038577176) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 14161584323) (lf 8043744296414825070664) (lf 14161584323) (lf 14161584323)) (node (lf 1153045214564942032) (lf 828750302701420570) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3293511)))) (node (node (node (node (lf 286739) (lf 3342681) (lf 286739) (lf 286739)) (node (lf 11611185315) (lf 954863182198259740) (lf 11611185315) (lf 11611185315)) (node (lf 125907840344261) (lf 128656283091016) (lf 125907840344261) (lf 125907840344261)) (node (lf 6778806309) (lf 792721500045443104) (lf 6778806309) (lf 6778806309))) (node (node (lf 918828891447050372) (lf 810742494416699403) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 26941055131661) (lf 7822284272944942678060) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082829) (lf 1026938371241181270) (lf 114912724082829) (lf 114912724082829)) (node (lf 630829) (lf 122058139484230) (lf 630829) (lf 630829))) (node (node (lf 117110136283283) (lf 123153758814219) (lf 117110136283283) (lf 117110136283283)) (node (lf 1466515) (lf 8265060178308352278580) (lf 1466515) (lf 1466515)) (node (lf 1744981) (lf 1103509463195516966) (lf 1744981) (lf 1744981)) (lf 2105589)) (node (node (lf 1279039888305586188) (lf 7822320290746845429784) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1581245) (lf 7822320312737077985344) (lf 1581245) (lf 1581245)) (node (lf 999920078253867162) (lf 1071957875780075532) (lf 999920078253867162) (lf 999920078253867162)) (lf 3211559))) (node (node (node (lf 1409392645) (lf 3457383) (lf 1409392645) (lf 1409392645)) (node (lf 8412526040113556504708) (lf 1053952271081603100) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 56630687899719) (lf 119860458373196) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731273252903) (lf 1044923081460072480) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1695883) (lf 954862082686615563) (lf 1695883) (lf 1695883)) (node (lf 1433647) (lf 8633995055385167888428) (lf 1433647) (lf 1433647)) (node (lf 7449747535) (lf 128657491050586) (lf 7449747535) (lf 7449747535)) (node (lf 131407076245678) (lf 936856480001867844) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 84023517546408279848181766) (lf 810731499300290584) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1499191) (lf 119858847760436) (lf 1499191) (lf 1499191)) (node (lf 52232641372183) (lf 1103509466014089296) (lf 52232641372183) (lf 52232641372183)) (lf 3187075)) (node (node (lf 10671579287) (lf 918817895323631640) (lf 10671579287) (lf 10671579287)) (node (lf 106115691372719) (lf 8412679173491640680512) (lf 106115691372719) (lf 106115691372719)) (node (lf 69825364451359) (lf 828753600833699860) (lf 69825364451359) (lf 69825364451359)) (lf 3375413))) (node (node (node (lf 319495) (lf 3359091) (lf 319495) (lf 319495)) (node (lf 15637733541) (lf 1053958868151468060) (lf 15637733541) (lf 15637733541)) (node (lf 12101532530700077023300) (lf 8412679184486756958292) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 66527500755045) (lf 855785095410728998) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1319057) (lf 12885426187) (lf 1319057) (lf 1319057)) (node (lf 12819226795) (lf 119858310889516) (lf 12819226795) (lf 12819226795)) (node (lf 12396576851988690042896) (lf 1117015861346893920) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 1108019663920054450)) (node (node (lf 1253401) (lf 8264916047727113371672) (lf 1253401) (lf 1253401)) (node (lf 9076653868811560468630) (lf 109963377180726) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5839069209) (lf 8559955859918876213260) (lf 5839069209) (lf 5839069209)) (lf 3244303)) (node (node (lf 87046201075363972919787536) (lf 8265123213309972791320) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 141300197630113) (lf 136352327729216) (lf 141300197630113) (lf 141300197630113)) (node (lf 1843297) (lf 7453250300183650320406) (lf 1843297) (lf 1843297)) (lf 3440961))) (node (node (node (lf 1400971) (lf 3408255) (lf 1400971) (lf 1400971)) (node (lf 1908921) (lf 123153758814236) (lf 1908921) (lf 1908921)) (node (lf 129207314800843) (lf 128657088397396) (lf 129207314800843) (lf 129207314800843)) (node (lf 1925227) (lf 1071957878195994672) (lf 1925227) (lf 1925227))) (node (node (lf 12013723795) (lf 112158642372619) (lf 12013723795) (lf 12013723795)) (node (lf 11879686289) (lf 7527091336166825705524) (lf 11879686289) (lf 11879686289)) (node (lf 5839167571) (lf 1103473178103300116) (lf 5839167571) (lf 5839167571)) (lf 16712130791)) (node (node (lf 1269787) (lf 7527091320773662916632) (lf 1269787) (lf 1269787)) (node (lf 136901614280857) (lf 8634040096878999814198) (lf 136901614280857) (lf 136901614280857)) (node (lf 12691900407449786056728) (lf 8560009903114404757516) (lf 12691900407449786056728) (lf 12691900407449786056728)) (lf 3293467)) (node (node (lf 2886000675) (lf 864785690750451740) (lf 2886000675) (lf 2886000675)) (node (lf 1017928978064244931) (lf 117661166649416) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1153045214430625952) (lf 8560009910810986151962) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3195211)))) (node (node (node (node (lf 1138821) (lf 3539291) (lf 1138821) (lf 1138821)) (node (lf 125905692565667) (lf 954868679756480540) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907571875973) (lf 13422805064) (lf 125907571875973) (lf 125907571875973)) (node (lf 13134550210374361710628) (lf 101165807747104) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 253963) (lf 918828891312324652) (lf 253963) (lf 253963)) (node (lf 3288702989) (lf 7822320301741961707564) (lf 3288702989) (lf 3288702989)) (node (lf 114912724033677) (lf 128657222615126) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826438324271) (lf 999910180299456586) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 117110136283269) (lf 125352782102539) (lf 117110136283269) (lf 117110136283269)) (node (lf 169328347856916) (lf 8043735278220454035508) (lf 169328347856916) (lf 169328347856916)) (node (lf 117112149942421) (lf 134702523875376) (lf 117112149942421) (lf 117112149942421)) (lf 2007229)) (node (node (lf 4228128799) (lf 8486403077401597247512) (lf 4228128799) (lf 4228128799)) (node (lf 12953559213) (lf 109964048269376) (lf 12953559213) (lf 12953559213)) (node (lf 15101305051) (lf 7231817312605183361044) (lf 15101305051) (lf 15101305051)) (lf 3326247))) (node (node (node (lf 4630683653) (lf 3342697) (lf 4630683653) (lf 4630683653)) (node (lf 10847144907794593103878) (lf 981896874993221660) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98531217821735768226848774) (lf 9150593979034708475980) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 108203214782563847118798886) (lf 8560289137286418513952) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 927837191354318986) (lf 12080021515) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 7449485359) (lf 7896161321232462676012) (lf 7449485359) (lf 7449485359)) (node (lf 6375989319) (lf 8634103170363527299168) (lf 6375989319) (lf 6375989319)) (node (lf 679987) (lf 1044957166320730182) (lf 679987) (lf 679987))) (node (node (lf 118207768879251) (lf 981868287690506264) (lf 118207768879251) (lf 118207768879251)) (node (lf 11437512784544503578646) (lf 125356405981236) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1108007568553951382) (lf 5903624713299868942348) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3293443)) (node (node (lf 14966579351) (lf 8412670144302153367576) (lf 14966579351) (lf 14966579351)) (node (lf 864796144030826654) (lf 119859653066816) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123710025195727) (lf 855785094202769428) (lf 123710025195727) (lf 123710025195727)) (lf 3506485))) (node (node (node (lf 1253521) (lf 3252619) (lf 1253521) (lf 1253521)) (node (lf 1515687) (lf 1026938369496236060) (lf 1515687) (lf 1515687)) (node (lf 15638077641) (lf 963886876946251860) (lf 15638077641) (lf 15638077641)) (node (lf 1621353597059760200) (lf 936849888703545382) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 14027071633) (lf 13422362631) (lf 14027071633) (lf 14027071633)) (node (lf 16040583343) (lf 123156845821996) (lf 16040583343) (lf 16040583343)) (node (lf 123709085573325) (lf 1053967665586847844) (lf 123709085573325) (lf 123709085573325)) (lf 2007221)) (node (node (lf 2214797333) (lf 9150359763266782461976) (lf 2214797333) (lf 2214797333)) (node (lf 136901614297269) (lf 8265060179407863906358) (lf 136901614297269) (lf 136901614297269)) (node (lf 6510256153) (lf 6272586616372495335436) (lf 6510256153) (lf 6510256153)) (lf 3195157)) (node (node (lf 123708011454623) (lf 8412724187497681911832) (lf 123708011454623) (lf 123708011454623)) (node (lf 9445602264933595480224) (lf 8633995070778330677320) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 6510223393) (lf 936849887629803542) (lf 6510223393) (lf 6510223393)) (lf 3178821))) (node (node (node (lf 42334217805837) (lf 9328361479) (lf 42334217805837) (lf 42334217805837)) (node (lf 90068884478223274941366282) (lf 15435874332) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8634058124478226456714) (lf 14228111444) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 131407411962027) (lf 909831590682116158) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 7748434236364146507923) (lf 116556688949259) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466419) (lf 7822284277342989189172) (lf 1466419) (lf 1466419)) (node (lf 5839151171) (lf 134700107087892) (lf 5839151171) (lf 5839151171)) (lf 16577781943)) (node (node (lf 10671579283) (lf 8633895965198249279512) (lf 10671579283) (lf 10671579283)) (node (lf 16711622809) (lf 8634085132875273601078) (lf 16711622809) (lf 16711622809)) (node (lf 1558297154224275482) (lf 8781388846397831544844) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3440925)) (node (node (lf 11476983971) (lf 1008900880973791260) (lf 11476983971) (lf 11476983971)) (node (lf 55531042086981) (lf 119860189937736) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504023779) (lf 909828290133966874) (lf 15504023779) (lf 15504023779)) (lf 3211601)))) (node (node (node (node (lf 1204363) (lf 3342687) (lf 1204363) (lf 1204363)) (node (lf 15369347237) (lf 12885426204) (lf 15369347237) (lf 15369347237)) (node (lf 125908377182341) (lf 8412670172889455689804) (lf 125908377182341) (lf 125908377182341)) (node (lf 1099005867797004484) (lf 1044936279357980704) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 647215) (lf 1026915282369413164) (lf 647215) (lf 647215)) (node (lf 95119232770189) (lf 8486403088396713525292) (lf 95119232770189) (lf 95119232770189)) (node (lf 936861435992506508) (lf 1117010363788755030) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 13503584176538449985582) (lf 1044949475108126800) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 7822230218758660702340) (lf 15704342535) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 103916265447573) (lf 116560312827956) (lf 103916265447573) (lf 103916265447573)) (node (lf 1098995421161226388) (lf 134703731900490) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1720444884563640414)) (node (node (lf 6375596059) (lf 900803496814116888) (lf 6375596059) (lf 6375596059)) (node (lf 69823350956087) (lf 112163071557696) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101305037) (lf 8559982885914686996500) (lf 15101305037) (lf 15101305037)) (lf 3309867))) (node (node (node (lf 1613957) (lf 3506539) (lf 1613957) (lf 1613957)) (node (lf 12282290339) (lf 1053954470104891420) (lf 12282290339) (lf 12282290339)) (node (lf 4899528773) (lf 1026932873683042380) (lf 4899528773) (lf 4899528773)) (node (lf 135805726957799) (lf 882806693040783396) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 5435957261) (lf 954863182198259723) (lf 5435957261) (lf 5435957261)) (node (lf 4228243495) (lf 8634031084182186917932) (lf 4228243495) (lf 4228243495)) (node (lf 14966989007) (lf 8634112177562782056544) (lf 14966989007) (lf 14966989007)) (node (lf 2007251) (lf 8560289163674697580624) (lf 2007251) (lf 2007251))) (node (node (lf 118208171532435) (lf 10200776728) (lf 118208171532435) (lf 118208171532435)) (node (lf 105015777091735) (lf 12080627764) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510272597) (lf 6493920523659648335884) (lf 6510272597) (lf 6510272597)) (lf 3178765)) (node (node (lf 35736342732825) (lf 954846692342661144) (lf 35736342732825) (lf 35736342732825)) (node (lf 175926223028256) (lf 123158187999296) (lf 175926223028256) (lf 175926223028256)) (node (lf 122610245099727) (lf 1044936278552674324) (lf 122610245099727) (lf 122610245099727)) (lf 3424567))) (node (node (node (lf 109961364504708) (lf 3449251) (lf 109961364504708) (lf 109961364504708)) (node (lf 1450149) (lf 1026940568519524380) (lf 1450149) (lf 1450149)) (node (lf 99739700883462732043010058) (lf 123159530176596) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15638257893) (lf 101166478835754) (lf 15638257893) (lf 15638257893))) (node (node (lf 1812111379) (lf 954875276826345483) (lf 1812111379) (lf 1812111379)) (node (lf 11215908654132681342992) (lf 9150611975841031946284) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 123709085524113) (lf 136354877866086) (lf 123709085524113) (lf 123709085524113)) (lf 8121147479)) (node (node (lf 10805780631) (lf 7822230218754297856024) (lf 10805780631) (lf 10805780631)) (node (lf 12416639129) (lf 7896161326730020814902) (lf 12416639129) (lf 12416639129)) (node (lf 8120967241) (lf 7453178237092054122508) (lf 8120967241) (lf 8120967241)) (lf 3211543)) (node (node (lf 864779649745617040) (lf 9150593950447406153752) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 4765294659) (lf 8412670170690432434248) (lf 4765294659) (lf 4765294659)) (node (lf 141302345490641) (lf 855766397270605846) (lf 141302345490641) (lf 141302345490641)) (lf 3162439))) (node (node (node (lf 81000834017453136398098442) (lf 10200743943) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11611234467) (lf 1032220) (lf 11611234467) (lf 11611234467)) (node (lf 44535388921925) (lf 119861129461846) (lf 44535388921925) (lf 44535388921925)) (node (lf 130857656139946) (lf 1071961177267748926) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 29139004497941) (lf 1026940571136852058) (lf 29139004497941) (lf 29139004497941)) (node (lf 12282405043) (lf 7822320306140008218676) (lf 12282405043) (lf 12282405043)) (node (lf 14698586323) (lf 1103489670912180246) (lf 14698586323) (lf 14698586323)) (lf 206716307161192)) (node (node (lf 18143888236565) (lf 7896071238244798824472) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819259547) (lf 8634103147273783115830) (lf 12819259547) (lf 12819259547)) (node (lf 122610379350219) (lf 8560054939110678544396) (lf 122610379350219) (lf 122610379350219)) (lf 3178785)) (node (node (lf 8338730055520019054755) (lf 954862082686615580) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 97926681115941660810297348) (lf 123158724870216) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15772475619) (lf 738678304516898848) (lf 15772475619) (lf 15772475619)) (lf 3342673))))))
set_option maxRecDepth 524288 in
private def p32110 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b443864eed8da23bb2790c0471e413bbe3688eee9dc7035c771447380e211ca047c06b011d022e035808a8c431b4c31043298dae0ca2195c6d7065511d6038847488f301c423c428980de0a22382c6d10e09147636a851c811301ac044408780d6021a046c06b0119189e36986268c471b4c31146258da61892291c6d50a45147e36a851e8a371b5428d45218daa1482193c6d7064d0cb636b832c864b1b5c19247078da21c1a385c6d10e151c2636887089d9b01b4766417d80da05f2781c6d71e053fce16b8faa8f331e6413b4ff1835205647ba4fef80ca037c0bf81709fdb18140154feb892e13927f4c72b0e353db6378870485c70ad406082e29de302f402781eb05261e3411a47f38bc23bc2171c3bb05c51f162e485cb0a0a164a1ecc0d709c90e9615f804f033a0e941ec8f6c8f231c4438c83d287b31e4442b87c487a30f6438983d08f2b1f243f9476790ca1d9a39bc0150e6e1e527f3c0dd02a204a27f2c0e700553f8e0d480b69fc304d407b4ed5807e3b527efc293017a3daa11bc04f046d3f7606c8fdb897e02da7cacf9500f93f6617580b69faf0eec0e44fd583be17aa3a9c47d09c902860508753103a212438e86a09fa70ae47b64fd18fc21fbe43387ee9f9f01bc16280b688ef01c423b4fcd81aa07823d5c0a10f5604aa23dc07108f53f2e3fa84d294270eec5094fc9898a1ab27e3c2d70d593f1616886ac8eab1d5405043a78e3a0e9a7e1c5d51db11d2e3a580a09edf3dbc11b485190d2214435c46b18c521ac27e0c3bb05c93da60508f69039d3efe3b0876a8f3f20743cf47db90ae1f6a7dec1f105511fa63e487e89f2b3e54050474d8e9a028276cc0a109a63b643a5427580ce09d23a4c7ff0f921d227ddc79f103a1d1a7bbc06b01960a847bb4fb983b617ba7dbc85d0f9d1cde40e87369f6b1b6c37f4fb390de204e434881290bb217c42e4f138ea60282401c86910051e663cc8f1305bd3ec637285a90e453ebe0648f7c9f5b1304356486b90da21ac7b04ad195a216ac5654fab898202da7d4c4c70b913e9e0638f909ecf02940558f669ef706d419f8144878f05ac1e380cf03bd1e6e13b80a11ef61e6a7d2c8570f213e8e02680a10f5604c27d0c3151f3f3d7437f4f818f363e041704f0980763c227afcf5f0dfd1d0643387409f13019c02781ef1f1209dc3c78f9d90ce1e6a7cdc04f1f113e6603580cd010d3e5e0c98181014201ec7cac74b10ca1cfa7c9c0bd05260b827c8c06b0072021a3a7c74f01413e3e05084330e9e1f8e42b87e29f1b1e5440e87e69f171ce41704f8983de08da7c3c9e713da1a4c4f4472f81421d2c39787a305c13e1603c82df1f071d047c0c8670f493dfe03884bd016d1d463a880a08ec3215c3b047ab8ec2215c3a747518ea23c1409447398e721eaa7bec06b1ecd1d76432875c8edb211c3b6476990ce1da23efc8650fbd3dee433874c9ef31dfc0e54f699ed21dfa7bbc043010d3dd607281448ec71d8c42387929ee71e043abc8670ead3bee0388efa9ee31ce43ca483990d220e27b7c79501421ce43a94f6d83de08d27b5c2df01421e8c7b4c8650e953d9e02080869e3b088c78e4ed18db63b423e1c6d5081a168428d473d8e7a1f0a7b2c6d50e113d8e09e834a9ec31b6c3914f5f862e3d7642d87b190d21ec27acc6d71eb11cee42e873b0f9e0ef27adc2d907793d6617f83269eaf02d42e54f5581f20c5a7a9c6f30da21c9c1ae87089ea31adc18b4f4f9dfa00aa7a6c6e70e453d2e0e383be9e931f2c3ddc86d0f753d1e368830106de0c9a7a2c1c5077d1ece3d983bf0e761f3a7a1c86b10da1eba7a0c2f9062d3cfe36a8301022a0c9a79ec127066d214e42986b89023204443687729e77035c1ed4f3990da204279bc73b0f7e0cda79ac7771e67217c3d94f31804a009c3044f2f859a0a22396c5a10832127227dc4f109f60fec00a87d710ca1cb2275c59b08da1272270c4e1015213aa30fc6d30c3d3cb6373839f06693cae00c802708453ca60f981f107153c9e1c3838b00de07c416782889e471c4438c859d1e453c9638887190b3e3c8e0f181e103560f4a790c31d1e3f03a408c4f1d8dae0d941ca83249e37056478cc0e502313c5e61d8f159892193c620470d8e4a1c323c6c2e10f1a3c4e43287a29e230e4c1c54f0f814a02a42e44f0d872e1c6a785c0a901660782784c0cf02ca017a783c7e51e0b211c3b14f0387220c041924f01835a172277fc0af00553bf60f981f50d9d3bee261847a9df3033c0d4815f03bd3bde26380b69deb167c2504ef38d861b2429b4ef1897e06b42e24eef8e4e1c32776c6ef0e15134625484d09dd7009c1f383e902420c743674ee9819e06a40af81e09033219440c4ee781ca046a0f4c59f0949078e0f480a503c53b96368870c9dc71784770c4bf09d13b7e05881e49dbb035417a4edb899a1f7c76cc8650fe93b5e08582150055177e16586ae8a7714ec36285348bb7177c2ed871a9da71b5c11186268b8f01c41f28ed28b87171c05985c29dab034c229805e9da7123425e8472845b141c28486cd0d7e0c9411682190055209e434882689bf167c38d44d989b2137c05b4ed18dfe1c8442c8ecf90da21aa766c0f502f93b2e7658c5f0a86321a765c5490aaa314a764c5010a0600aa763c6b306293b160fb82cd04913b0e2d284f50ae9) (ReplayFast.packedGroup 6 0x1bc154512989fe164a893c06b00de0aaa31dc63b0d9d44961bb911c91cf0dd488e48e591ce401447248a792461a244535123922a1a144914f379e6e21c2848c6d72121448627484a0a23f1a44340511d8de21c226b0c18502fe3582865c3972195446e38c83daa2331bc43938708811701140455117827a0a6627e853883fb1ec414c831883f707ec0fe86cea22b1b3c0fe838aa227019c1588f12a223172c05284e6a21f0364273510d8c6610da885c0e10f554426088832ca20f1b8c390510581aa440e0d580b6a203035487fc1ad016d43f601e805ea1f7195460650f995d643de3468cdaa1eb194c3278c08a1e733643468ae890d721ac42c4fb3a1d202dc036838a86773ecc2bb433386661acc19d50f1851a09d2877c57308bd43b6392871aa1d719cc230474780621d1a7fbc0371fed43a603782cf016d439e06e80e11a69439616483b6a1c706ac1db4fbf8f9a0efa3d5c04d0f5505c606e8183033605c47df812aa1c3012c01550df8c02437637b86ce8d5b02a405386ac85e30bc41cb8083055109de15881ed051a09da86dc4b90c5610ca3a3c48105261d1c03e50d9835e03b40a650d78196022a86acf330f9d434e1d48307070943462d686950e3d433e26385dea19b0dbc193442983b6167421450cb85da0f6a864c3731ddd431e10d8324a18b1c9c38d50c38b3a146a091c5050b1d047609180190239430628d90bf8d92187a85ec4ff0f8542ee16783b6a17313fc28d50b7898e1aba214c5ef0bd60f6c80e83d48843108400e8428a16b0f9421150b38d961892858c59909fe1472857c46d1fd942b6180838aa15716ac2be50a989fe1482853c22906554296348871ea1471064290453d8df214f2850c6f90691427e209909d89fa147a84dc4130a4542661ca82230659425e39485e6a12b0be41cf8336a12713f428e5091872a1c6a847c395064d423620c8624a1171be409e8348a1130a0c78850878bf219f2842c39b070d420e2cd846d0b194206209861ea0ff17f4015507d8b4e15e283dc7d90fed41e62cd9072a0ef17f42fd802aa0eb13fc2c650738da61c6a838c3930e3541be7db83bea0db04140c6506b850619fa834c5f90c41419e1418384a0cb07c4144506385da0f4a830c06500c6417e0e2818aa0bb13c42bd505b809e1f9c3f18f710e9e002c11b505980d212d43a5505780d6032405b50558e321272829c59b0b2541460228088a09f11dc23d83e503d141363a087e09fb706b406b8fda80f3061403c504b8bfe19f2824c0390111411e2df85050b19161e2c38ecc8bdb18ac34e45e98bda1c442f4504580f240340e55043835e40f60ae81448253068419881289fdb14142cb85b50b191e763038fec84f307bc15c82790f3a3e9481e50418c121b3a81fc3c903bd40f61988fd2a07702c40ef503985920bd281bc59f09390f3e19880dd1fa61d8c09443cd879e0f3438d503589fa146a819c6c30e0d40c617f8324a05f12b43a5502d8bc2079a815c1b7028940a616582f4a04f17e430f502585da3e9a811c5a10e3540861db83070715407e1d680b6a03b0b240dc8fdca03706e477b50198d5e1ab480bc5ff0d05405627e87c2a027175c266501187be10c2807c0e502993fce0da8ff2a01b1d043c0500b9eda109a804c237002610ca803c4c71f2d3bde16b8ef6a00b17e434150038eb21d0a7c2c0c1030a00bc7c24f8b890e01ea3a3cf8b0e8d40062d0851c9f0b0a3c7c24fff862a1ec43e683bc9ffb175c0e5401582563c1400a4499819a12640444ffb805210927fcc2b30c5a1e3411b4f798e963de27fbc513020d3c7e1808f1e9feb06e47754fe78d0617e4303822e9fbf3bf41174fc18dae1b441bc4fbb8e6a1eba7cbc2d70d5d3e560da8f749f1303ac3e14f8580f23eec13b479980ce0a340f687989edf1f4c1df4f6d87d20f9c3674eeb85ae0eda76bc1ab03bd21b63dd87ae90cb02f4018829310c90d360a386f9068d0d161a286c7069921a611c88679f1a10ca3ccc2b10f3121960318f8490bf018c7ef485780c63e5242ac04f1edd214e05d8f9689f713e427d484f80923baa426c1111dad212e15a8fc0909306547f3484785723e220b8c06502e108d6027823480fb018c03e427780ce09da0b9c06502e505d60328174886b014421a443380a210ca03cc06300f11186034846088630144218443980a210e221bc051086d08ee027823a8473013c11c4131809a04c2095c04d025504b6026812c825f01340974129809a04a222fc06908bd01ee031807a80ff018c03f427980ce09e2421c6d11ed920ce42f8852905b217c41647eb90be1faa3dfc85f0f7d1dd643487748e67215c399482190ae20ca405c85710151e2e42b878a8eb3215c3ac474b90ca1d2a3eac86510851f4e3ea87d28f731f543dc477d8faa1df240ac8211029201641088048fdb20843f6477b90421dea41ec84d107920be426882e90532134414473590da1cd2415c86d10551f263e4884a906f1f2441b481f8f92207a407c7c9101d1ffe3e487fe8fbb1f243ee481d903a212241ac81d10692036423880c8f0b211c3c2473190ce1cc23ecc8670fb11e2643387888d73215435c4735909e1ae200ac73500291cce39980148e631cc400a4fd3809e3f4a7f7c1931fdd0f1e0d583c69ecb1bc47b24f4787223d1a79fc3911e7d3cbe0378f2e8e1b)) (q (ReplayFast.packedGroup 6 0x14ea94dc6e7073e1c8294cc6f50a6546de2fa86dd236d3d767ae8fb4a52f0fb41f2861ea49f493c43852958aaa15645ff4fbb85f23eec7a052938d921b0c29952919e861c8289cc40f22714a3e1a4928d835e4a2e076817ca513035c27452878f663d02942c3f10a294a0e0e2818ea47f0bb491f52818de214ca93fc3b5069149f63778640a4f7098c93cc269055949de3498c0ca4eb1a4c66052738d2631b2938c1050206250a916c557245949be3498b38a4db15242af8bdaa4d713c48a6526980560c3c933c5090d9d32162d58c84a4cb14240a0853ca4c7169c435526187863edc37f4ba58d0a2e9292fc6851661431636890c4a4bb10bc31a525b8bea1a4c33a525985da0ab292bc65f0c4149563428cd8a4a71074928c22b0c49493e42e8fb4a49b29f40828c74a497069c05b52498206041449c5247843e1892922c21f0c4d490e2a985551815490610f8620a47f087c15649838382260a91ec1c5031148ee3318644a473488c53c52378cd2189a91ac685191948ce0738120a46307145e7522f8aa6155429f8bf0a45b154c29f8990a45715244d852298d0a2f1a913c1a703c9489617782aca4471a145394c5d8d0a32e262dcc5b0d0a3172910c68518cd487e59c8693167d48762a985551611486e59b92198d0a2cea822c0bb208946060319180a22312fc88845ed897217b21e7c1a1079d3e161588f849def01ac77b51cd81be47328e1c0312385454e2cd9152a2bb1b548ae510d8972443287dc64f21f53e2e05f8f8aa20b0b248824079805e01e2855c4f52155212e060884aa3db06cc8f652178366444a8f4c0cb23d1473e01791cea2ef06a48bb5215873e3d32821c0ed208542661b2909890930134424520d8602483289ec3992279484e392911ca2330dd488c45878366161a24cc0410931484626382d1016d483e1838346a19319ac8645151a2a23fc2906c3910709482e0728019004e109c8d78424a4131b2c323520787be10d2902c28d05c5480e26282d10cf21aaa900c4c7037217228ffc047024147f687a8cd30d16310a87ac6870d0a30ea671c933126215644a04bdf8b3a1472374c6e90dbe1b946714a2d960a2f7c0828a2c980b302c87a8c049def031c77b51fb8ec604ba8fcc1eb057e08d2824c0c7209147de01d80e502b6046a8fac4ff0b1d47ce3678f6d23e3180c01551ef876e0e3c1c54f2f83ee3cba8f6c4c30b1217228ccc399233140f6302846b0cf90cf6072833d20791aa60da83b68d4f1a9c05a86a8a3d70a0c1524ed9856a031476c51e9853a479e0228086a0f711242438033017e12ac1ef907b231a1f843f187d90ff20fec2ab84cca0f711242438033017e15142a583fb20f613328f2c5450a96154463051e3807e115402f51e183c23c340ef51df8be6193c8dbd1b70dfd46263199188a3bb168429051138b1205f23cfc19501821eaa13ac2750f3e444a8edc6d31e1935ee03180691af547660d191d78a5e04aa8eac48d0b8e42c421151d38b3612828e7c185239d474614f8086a39f02ec03d51cd805e060c08351cb820e1d643b55003805e02ec80151c98c3e471e3648520a38b168427e8520a3870a4c03e51c18b62207c3b251bf83d608d28dec6c90c493e6e15c8f9aa22f1be488b486b90d63ed28ddc6e123733e7c7a051b78e6a21628dac7e50fc63c143a78009025546ce2fb8620a3631b24361853890a7019442946498f620c62322c6490d8619128d7c5a12125400e0c290029bd746bc6f581831ad546be0c2817f1ab9428e27e85a1214546b636d871ea35711b433e51a983d646528d3c3e308bd442e0cd910aa34b1ec418a500380f6400c083504da09a01ea1aec6f306ba45027ffc2f91ffd3b067dd83149d7319ac3854eb79d823adc3168eb89d8318bc3198ec0a3473a3c3198ea4a3430e7c7a6919f877a46763e98874a3370e4438d5199845242cc19251978bee191a8cac2b310a9464e36486cd03fd4646183918f87260e1a8c6c3df087e10c28c5c1eb23130b0411b51878072031c02f51858926460e1f28472a3030adc05e874e874f069416183a68263066c0708130a2ff01340d18f12a2fb0324043517b87da1b3a8bcc0a307ca0124015517782b2051a823c59b08ca411a8bac68716b945ce26c85e6a2e331043478ae2a2df310c3478ae4a2db1a1c620516b81ae17aa8b4c6871841459e34389aaa2cb1a1c61450d3871e434a8b1d16322ca24ec0818a4aa2cb03fc08289b6a2c7259c5018101163545860a3801f016d2046408818aa2bf0e3c38d515d89fa456e37c86ce9e1b1ca478651598de60d843845157835643a28aac3732281454e23684a2a27317dc89c50b58c42187c02590b4a2a31be4299514f860a043c195514d8b4e15d28a5c405082e00aa8a4c39f077d023e022808ea28f01c40379016a28b392472a86731cb9450e37791418e4e1c1a89fc42f1d1944f6035806f04520aaa89dc07100de1b0c34151398cba187a89bc3950649448605780a300e201ac8904d9583b60f6a402c4db0bdd1ae640286b891cb1a3c47248a78d221c82450c07100de4014453489f9b4236540c08d40912f225c038806f0d161a1c44f9005114144d641487b4a2670be407f8316a2631bd429c512f8b3a424a472c07100de1a2434688e4a25301c4036859922513cf63768f3ca25b1ee4403512b80d6) (ReplayFast.packedGroup 6 0x324a9fac0a7014a0eda9f9d0fd04e14fc63288cdea1231ca484853ef8b4648529f6d3db06494fae1cf83bc9edf0e7c7b7929a86771b942d584f506761c7a9f4c0a90b994f9e27884f518a9137626e84d7016d320e4eb855119054f962a4856313892aa63458aa8961b1a2c58653e38d162ad29f0c6f50d9e47c630091f0a723180c9c84c8b8a86322a842c5ab21094f7e2038520a10b216c42c88131d9e42142bb533586b20ea499a53dd8a92155455b53db8422088401553d98dee09149ebc6010c8d4f563318646a7a7141c86f53d195be1a2466a53cf8e9213329e6c68d0d0a2b92573c68d0d0a2b9a13ac2b104e94f2e06293c9856e1cba9e3c68519914f162ae854313854f0e22e8e96a25b44b428a53c1897e171299ac307266a483a760c2f91d814efe2d58c26a4eb49d466653bd85f2040c18b53bb8d2e1cba9dcc3770e154cf699e86890d0a2b729dbc5a70b5231fa9dad2151e864ba24e0c5a70b52270288ad11526614ece1b18708a1ab3d2c86a8316a76319ac421539fa73e2f6c2a5898ea7434e845f4854513254ebe05485caa75b15845f1528589e20cac31280f925094eae05984e2a753141c1f74477898611da9d3c2230c454e9628386cea74712f423b53a18a82156c4e1539f8a8e15844d8539d8e4e0da4772437586ea3bba473c7270a7e154c2ab8bef11ce266a9cdc3770e0d4e668a5861ea72f0d8438550bb871642ec1c35395898611d29c9c5f725a14e461208646a71f07c49b1538d86b6422a9c5c2f9066d4e2637b8646a697006c0148422a1bb1b4c2fb90dc95ab4d2c56a5387844a189a9c2c4090c494dfe9bf9374a70715542ac855d13254e06637868915814dfe2ab855b18014df6631855f17c94dee6318563137d4de65bd855316a1487617c86e106693fc67f88534964348745848b350aa62c8290ed379243a157c57f53799606156458c4b6396c615645a4537593be26742a989bca6e712fc232849ca4db130c2e5522fa6ea48bc9369372a6ef4d941c25375a6f24ddc9ba5379989a31842a68bdca6ef150c2ac8be8a6eb30042a08c88a6e731542a38be2970b1b6c37086dd17094dc62fe82130c494dbe2a48b00a6db4db44b2855116494db62b1854912c14dae1c3838900de4d929b4c9570a962b2a9b3c06d00de0e22756c5630a92157c4c84e259c4a15442b28be89c4b264c2a689c29c47388c75685d71c49388e2e985d11c454d96186830f00554abe95784a2a6c70b141444f73820e3dcc0e553618cd2187a9afc3e508e94d76369830d0bfa1b3a9adcce70d122baa8b7d16f0d0e1a2455853598996303a9abccaf0d122b3a9aacce50d122ba29a9c687185d4d463448a8ca68f13b435b9346a69f1b14382519fa33e1c829a6c5ab23594d2e344868715554d2632690c0a68f3d5429053458d122b5a8a1c66122853bb63308eeca6871f341e14dab83c636aa9a0c29525d14bc686983a925e142e62cc90b8a67f0f9423c528189fa4a0299eccd30d1a2b9256acc330d1e2b525f6c5490abe2fb263dc5a718f54cee07f81bf250d4ce637b86030d9d4cde2d585a719114cd67978384a667106c252533187160e1c1678288a65f0c1c8ae5261838a4982757c44d0896111c757532d8b56320a995c6cb07094ca62a68c82905b20b431a532787ca4c960248424a64703e47a053218bfa084c310531f8dea1b3a98ec30707660e1298dc68716b14c660e29148a62f166427f804b262b011c29050859ec205bc842473b8e761bfa989c3b707094c46183838c9fff0e7c7ff530f903a1f9a986c685187d4c2e34986e30e3d2b6e1228adaa613071494353078de21b3a4b6c10112d94c1603b8d8aa6071aec35e8640a04305f48108388a603216c07f8648906b20d43f352ff8b521c7a97ec82b10b1497617c86eb0e6941fe2fa869324b92a3e3448a8e9eb7189c310841d20fd31961cd8f5a957f2afc97e868d18c94bf63448abf95761a1455f52fba5d24be614a83bca5ef1bdc1a552f58dee4b8a498c10312614bce06e879ea5e33cbc90752ef86c21c1a969c6dd25a54bb6348929aa5d7076c2f552e985f20c528bdc3eb22f52abe3428a4a955b2ab45574c39871e0c1c1d4838695b71bdc9074aaf95b61a343458aae95b72b6c3478c38955b1a1c342868915594b9e3468ad4a5cb010c0444bc58d162f12971c2450c8d2e663438b98a50f0e7c94343c18efa1f4c0e283931e220e140b7839b20be0f0403982d905514b8696f8cb70d1630ca96fc6870d0a30c296ecc4519a94b6e343868518792bd63458af4a5b31a145cd52d787da182296ac50d02f6163a969c64f0dfd3d467a88514988b1a2c62252d18dea1902967c68519054b36342868714754b2e01f84589edf3dbc43a502182fa4082964c54314a94b1e18383b507094b163428cbaa5873c44960c385036205f295fc7750f994af6490868512254aee2d0848d097a146c28084ff08f545468a8853aa57312f427452b7815211ea95ac1c5037e275a92cc39724b14ace32a8b06a563195451852af88f612f425249839306286a956c55f0ac62652955c0b3076d26665fe856313313f96038851b0a3a0f947f24c7b8b5231ea954c359068943161cb90c4a54f039c08c5255a4aa3392952cc1719c2194466d52a38d0a336a950c39b066943b636890eca53f141c015529d827a))) (q (q (ReplayFast.packedGroup 6 0x365e6cb81811b4536666d281811b3140366b3817f1ab136a60c18de69b3f36a46a781811b3d37be0c281831bdd074605d8185239e40340e854e9872a0c841ed47a98f0a1ea2a73c72922bd53960128118a9c7038409554e18986460aa6fc59d0bd553762b8817ca9b70fa421254d98a5615a2a6bc0a501661392078c0f102994d7e25e935ea99f0064a6754d5836e052aa69c04b0056102ca5d4d5780ce01946ab47698ed21e02a68c61b2975533e013842484f3350c6998d3b04f234f2172c2b105c9533624b9048a9970604018807a9d731ca475c54c9871e0f52a63c48d09c95316394859d1d731b548af4a678de60d8475c4a1d94ce24f40e38a1c83cf033c0d481e6a85b1c942f74ffd81863ff28c5c5f70cb6188282dc0ed28592f0e01d8f18823f00ec08f4a6f819e079a511c62d23161e5c41b865690ab416c219800d002621524c5c5a912ff25fc0e381c5126925fe4bf81c11431250e4a18bc3131607045114943928629bc0df89e09287071c0e28942a027110c80954c38d121a72a60c3ed0b26163c31194bf87ca4e52987d30f0d39495e2fb9256a97b0134027833889ef1d8439984f72849414e2369052829303940a454bb809608baa5cc725108552de378870aa0670db411194b7064a1c4c8198620a96f1b2c31054b5a83600ac0858326a9670e4419543ed8d92163c2c983ed272952c62618472a95f1b343638536a95752ac4a78555129552b65618ad90aae255aa55c5630aba2ae2565d4091595206e2d881730ed2206aa54c7190a39074e0e983b107a1527e1ca949ea94f0bb48f554a58bf2495aa51c4710b1952862848538905b20b4438435186a23d62a4fc3512061527606284ad1ed5526e02587c6a9331c943825497a6d603b4015486d8dce21b2a4ac6330c5a3a4296ed2db0cfa4b721e6c1e103be167c1e65493818a133aa48c0c505c2133c3ff87aca91f068c2949424a91b12dc8c6548b895614ac8c641098ebe1d5c08442cd80de0b3405b548989620f8c218548781be064c0b9548581da485aa41c3df087e144c1fd54818cf23f12a3fc66920d151f6334947b8bf24902a3cc5f90cfd47d62cc91f4a8ef17fc8354f378dca3cdc7d84e7f9cfe18cc73a4867897207ac433547588b619f2a39c67908e951c60828f40a8df14ac6ec546d8b42146aa35c6cb0d860d2a833c39320cd51a68358283265547e61cc82ff06aa0c9a39bc1eb0e6e47e291fc397247d4d0e0a89342a7b3198c9ec4ef783723bda8f5c39323d5470e05e91c280f302ec03c41238b2e048aa14c391285145de07291769f030acc7c04751809a1d42214c729085146d602691b490cf18cc4339188a6870654a12510b80ca442a7a7c03d1e9d07f614b81fd2685519e2ce85eea8cb0124795811aa8c700ec02f50c78732431aa30c61f2642452aa2fc0490845517606b8faaa0df41bc37f510185964402a2dcce50d0e3122a2cc5a71e99515e0358071094551560a091b0a8a7050429c545182820d2aa0ed4192839513e09a834aa89b106430f544b8bee4bd2a24c5fb0816187aa23c5fd042608fc18481fea88b08fc0ff4c938db6324a28ac4f10a292da62d185ea968f2d1c5b454438bfa085c3104ca78092047a640d3371902329a9d2c30726f1493e37c93a48dd31ba49275441835642eaa03c56318392e46a0385430ab22e42091c5b502454da69b48ad8a87f1064252543d8816140429052678dea499aa1dc06d00de0e2a3e3c0710f8d50e62e491ed286f06e41c35435897e172aa19c6c50c8d456e282915aa8631f142c8542f858a0b2c33f53ab814a4eaaa16c1af028d50ae025861e9f1700cc7c5542986020c9aa13c1af01da05123e3c3e500551a7e34f87c90f8d509606e812a96c70fac239434786960d1c0da8146968f2d8c2af8b468f671ecc18a53e9814a4fa2649c6e9192549b69368592a12b1b9c84a54238a7648ba5a8c46909390d361a6834490db4ba44369094968f2d1c5a4855516a13ab637b94190d9d38967568e24a8430d2ca0fc0f10d9d507637c9266a8370c0c182802aa8330c24a0c4aa5954a2b642a98ac2a8330c2c01553ad897e138a9bfd37f131e158c5ee537f8aba15544c953759cf2175c70a4c818b523202630d37f26ea4eb4630539fa29e0cac181802aa6fb1be4284830b0d9d30662d1901e939f30644e7937ca6f31be47b14b69a6f22da260ccc1918f2154c66749cf8ab2155460149c19382273c2d589c2a45b48b49cf49d593aa505e2d289cca82b317c643854117fd504e0a1853ca8231efc438540f81d203ac367540d86160d1a927c6dd192916e62dc85e8a03f493c8d64ba38756407a5c7cb8f281a156c2a089cc971f315c4df854f17c925ee5c7897b0ab615044bf4b8f97462e3c2a7897c92f725ec2a28b90a81b2fcc2a2899ea8072ca42a68b06a09f15444dd49bd937a500c2ad854517e1118e2318ef4952f31d44f585451935118e82784631df5251e54b85590aba251a54bca970aca252aa05c5590aca26c254cd40b153215944a6540b8a9a15444a35409a812150c2ae894ca8132adc2a8894aa80f2e3c2a68ba2a80b0c4c28a4be38dea190a4decc55137a153c5f15403933a15044e54acb95862b2c2a28956a80314e48158532a7ff1b6c9fec6df19394fee36d86e117154fe63278b38a7ef1c948ac4c938dc6) (ReplayFast.packedGroup 6 0x34cc6a682d50352057c26391608fcf2284067844309561f9c3f18f710ff24e5480c8d3f108e134a9cac7e30ff2110c25584c71a9a1744269935f9a7e40661348d4089a7031426948478ba235340d680b7055e0b4416a8d3d1a7607bc41ac62f046d20863158d452a7e110486d88350cad0fae26183ea8fab12349af47ad851a211a350c1b9097e034c87482d7203601c480c45ed84c63502170c2b7018a17b4170862b09561a8442294c28d430adc06285ed05c218ac22288210d1a195a2f6c62b088a0adc06284ab0f4e1e8c3d687e30faa1ffc86d84370bda1a84a4984d307ba0f8c2d4866f08fa35249ca8d4c8c7f18fc69f538384de350231fc1ed21e118ee31f863a98c331849bfd37f270615942af89b4927324cc49c8555128125264a489510d1e269a6d4c68d27c52526346868b1291227e6d4889e9b23055c0aa8d90949b0e4c5264ab38d162acaa55d4ab295955ce4b689beaae30f7c86d556f832a14ac097556d8956175c22184d28ea303743a8556b9a6255a669486331a1d34ae02081209a2301240904d0d9a1a18b43178d2a9a1b34443158d0c826704cc07b44cf8e92133aab3c3e5084d49c63d591b51e2300442184a4d9e2206c41c24a0b83aa17a2502c93d149a040c502496da4e225b45055565838e3dbaa18c5c9286202daab1c0d328c55586289843f131d557e9ed83288aff12442bf94e0aa9f006c01484269d8313f498f49158dc23b02450c8a1122937ae111925691d723ac3438922923b01c4037806d07120e3438c86cd0b252456aa78915123a37aaaaec413217e430aaadc5a10832515aaacc4132069555e2ce909a923b193c48e4da39b464852aaac07100d61282a18c0af015601c40369430aaa701ac0378713055555461c7943aaa9f451c891554da0321a029cbc6f3272d552e3899549860e50ea8aac06f00da0c1c7884deba2aa2286037806d0c9a228492086cb1e2136666f58d98a2ab55248aa8928a4131b1c9044837906e1e5aa9fcd390c2635128aad1552276448a8aac0ad015619348aa83b72a7d552649495478de619349cb554580e201bc34155438302072aaa0c7e91bd154fe037806d07121c4c38248438e22210a831c39720c554f6037806d07260e22856c06f00da0e4485651c78b4210648e3908caa770e4c14e82c9071606c405b5539872654dc13f9376aa6f00ac0bd936aaa6b17e40138283061e41ac8028f11098a05ec239553380de01c48025251883e4942a8fc283072647aca41c2ab01960222979c5fd042e423217ec3830d9d03ee17e80fb062d4b8e2628f96a3bf2cf4a418c74a34b033c87e4f8d8c9619b2696c6bd0d764b8a68fc64f13cd29769fc8b36945b209c8d286b50c2d04b606e812c94131b847cf92e893631f7c404492f8506434a320c6d50c82282449780ff14a124be36a86d7163d190668f8a5d145a347c4d886410daa04144dd46418daa1b5c36991630da224cc4a08ce3125e144c2888641127a17cc36e86ff23be216c18988270c2d19063318640962b1c54387951f016d297636b896a94131b4436b855d0206040450449b18daa1b5c4d88a5d0aba291407f8b149a3f28b402e80532a661b54369842707ca34b41ee86d125e619b4133825b04da18a46838d0b1a2e347468f81eb056612c411b8f8d08714bce516805d00a654cc36a86d3084e0f946918d2d829e09bc134816b04ae058c6948d2d1a3234146878d0100d212c415992f2aa6728b4a99953504de349e693843f1a5154d6a998d1b087e3472a99ca2d2a66349c1378d1aaa67017436a851317c154c61598236aa5f32e43458c34aa5b1f7c3eb552b89563b6e76d9488a09b02fca448481209954a60d0942494bb1b4436b8a5caa371c5438781d5251716f42f54b2ba51642ea52ecb2b0da21b5462a810514b9542e370906ea48709bc0b64c6998d2490c65d4a2daa1628b2a86c611276928b6a8686d30daa28b4a8d95278caa319a516c6d30daa1b5c2ac8a2d0dae4acc0828a30aa4b15744cd551b8daa2f82a85d50b0c9a1b4436b805d0c82544ca8d95238da21b5463a55218d761afc0d681a90a6d547e2dd9172aa271b4ca89855d2a3e278aa8dd51b1679547ea89864f2a3154762aa855d13b9546e3689482aa3315744f346418d7a1aec35f86410c8e14e429982d5036e131ca87951780b602daa8ac10514ed544e36986d52a23319c3278c6caa1f1b0438b943aaa1b1b4453e86d10daa1b5c63a81051679542ea8586d71652041452d550b8daa314aa84c55d1389520e08189ea93631b5436b893592c224d408289b093ab00dca4149c1938227544f055078bfe19fa73ece5b1bb60cc473e5505834e3f32a81c37320c55406073921687d70fac2c2847aa9ff503c01554fd84fe3c427fdc01b1ff553ee06781e0a9f303e484954f78b42106428d541da83a00aa880c4c722014bbe37992eea9eb09c402e8378a86f06cca1b4e4d857a0ae41588e4c839b17540e6486587760ad443254f38df253c609e8538a35b169c8d64f7381ba06547b954ef8b2e05f2a76c719055145ae897859d201b012428d4da9a2d636a4806478d852602f43c654eb8f4e0b828cec353206145ae0c2900c90d318bc15f88689bd3065c06187549b4b16842914da3a33a45226b4d16b0bcd356e6ad818302fe35a26adcd5b030a37a26cccd991a8d)) (q (ReplayFast.packedGroup 6 0x106c8ee50f18e2212921a8c395293e011c1a850eb85fe0d540888328a1cf44d430b50e1848a48ea853c6db196542161cc90a6a1030e6410d919ca05f009c00e8118a05b40b40808103140d40b652880ff163d28065008a4701fe2c5a500c1010206280262ad1e518aa15742b18c4ca03301c426190fea01329f407f8b3c98ab479462a8c889fc7136c0f44c55a3ca155c62a4fd3834e05f27d5cc2f0d1632a27cec5a7190d328e2d28c9c98fb31f42d48ca29f3732949db8cb29ed7069ca7d49919322150c4c749ad93d626b49e289b4935b155491549a5934226942aa89ac9aa31b1436683489a9f17fc2fc866c9a9b421ca6d867c9a9713f4a7b4d478816107c28c939e9a8b10346d24d438d8642026a0c4f5210934fe83494c09a7b1a245634337866e14a47a64d3b8372172a69cc2830d0534de8a984071a6b00ac303828718e134ce08b931704f131c62368682980b089c08b832a89d7021c05380cd09d60a2254fc711093a3e642514997843e495a434c2d722052196073817c90ab0614432473781ba0cc439b476d895a02fc240857302e61dc43b687950e8a117c002807a9043030c81747a7872a0d423cbc3e121d51d8e60290fb182917b635386af098a1a0a23ac4672095022e249808a84f30c04a59423b83da3e720cec58102f904c631f8f0d09d1027e9af84751a96034c9c18d4f114208ec69b809f1a8e1d8c0988d51098202dc16a82d105ae34ec69e8d431f363e943d3920521c104c66a384751a964e0c6a785ed1a7209e476a8453033a04c23b1c0d32706353c450809f0c5e18ac69d8d5105aa3eaa23ac4752706353c3b18d47056612ac222862f09a61fe43f18fa520111ac6255819502aa110c29586b1001a49c2358c15508861ac23c4c4c505963b623b1c23b0bae34da358c1950a5606ba350c5f90c4918fe272859f09d10b3606c82cc88eb067469d4235866208d221ac47b08ea166c2c74433a31e0a221d2c1990c7d08e625782c30e9d04c669d81eb1a8e46243cb8fa50fd20e94219814f0472352c0988d3b1a8e07ac8c487970ffe08ecab68d36874b12e41608633029e013c21c8437001a0e946a682390886352a1d2c23b1a6e06643a780c11a7e09b42238d4e859b0b2c7d5423981a612fc6a3823b1a6e027c9c18d4f1142111c05b90191a7e030411c86a105aa0b446a18d3b1a7a065c1dd862f1f361e4c3c281cf0b9e13a211ccd4f1a8e35443158d3f01a6027c45080b7055e08e4166824d048634f41538d39051a2a7a11ccd4f1a8e354431584b9047634dc69f80c11a7619142f68855132e09c40ca81631a6506be8da84308263030c3b1409f9a8e06bc04f412f887a404204fc09f1a9604bc69981a91a6e06dc6a685d50bd204c42218527132604ec5f441af813e352c255812f1a6606bc69a80650322067469d804f035234dc06181b51a860afc3a787e3036e353405980b10876149c21b910d0c521abc6a84131825e34cc0da8d43013e352c25583a4825f067409781311a6d04be04f8d4b018604bc8788764825f05540ce8d3b2ade1ac4410409fa6be4e0c6a7823b1a6e067469d819105660304097843b08a6351c6a2862f07be215404f84b70f2e35343f481b7086a14ac699412f825e02cc05284e929ae167c0ce8d3b05664e0c6a780b11daa017c87e953f0c4e006c0168d3903d608e411b878f0f120834145828d1a7a0a2425186790c8a3342097c19d1a764e0c6a785ed1a7207ac16c8271047634dc06082b3009e064405980a5029e058c69988690f4e212c6a181b1037234d46a680650a521d3c097809f1a8d21a60ce8d3b05663e9411b82398c5e351a04fc09f033a34ec31784b7047235340db81b91a6620861988d428ec708ec69b46b1832206d40d881b91a66439c8eb8d4c88971d943f48436874b064411d8d3702aa34cc6a081af04ae09a41318d351a7634fc69c8065009e0afc1dd80c1052a3daa170c1b5029909e66a283df104108ee098819d84ae3502098c23b1a764e0c6a788a1019e1d8c6a2844b033a352c2608d4707be04c469e915705a2350c7ed8fe31a9a34cc25b833110d104c669d93831a9e351c317823b033a352c3b18d4508962284067813101620b5c6a182e104f23e6c69987970fd2481c29285270296416c6a6832f1a6a40b41dc83a484f30cc47e987970fd214ac90341319a7607bc15c8273098251747ed8fe3026106769c1819d1a9d04c60d581a71a6635346a18d3504f214a419881310cde1ac211dc23b0ec70b849c18d4f1daa352c0cec19d1a8d08ee9c18d4f1a7635446a2844b0bda34e4a9f8a22826308ec3b1813098233044664855318e143c63ff956c9f8703bca0f4f9d856243c231fc4ad1f8504be3c787931f3a3c14097812b0662439c6a08d4300da098c0d890e91a7202dc69e82c90c7d43862f68d3880270044009812b0ec608da76cc0d1016d35260cb82b50e95211e7b690e08fcf06dc0a3400f801e08d2219c5271a990b860b58d40833b2284067844309560144219800d00260f8c6a482e10fce13140ce862f1a760b5405b8191035a06ac6a68d430ba23b649af419d819e110c25584370a4a14ac2938d331a9a06a40af905b22c2440480d8d3505aa34fc6a1819d1a7603148ca443388660b866a882e126bd10ce067844309561f9c21984310c5e149429585271a76) (q (ReplayFast.packedGroup 6 0x583e1c982830551583693a8cc6a09f150c8275473898a51ca8fdc17b0a1a03da11ac1a1066247ec11a521180de4842b05c1eb1069582605280b309d14cb69968cbcac0f169c2d28bf2ac0b1814303956c954b1b548114a9b954a2b042ac85551535580e2e985d11c6953fe01d94feac03141429b55ffa05a24fc082896aabfb4d9485d55fb8a5652229e8cf0729c526762928e251802152c4ce53a1a74233a27e8d1a71fa252226efc28328f12fc671289cb17e215846444c3d8a4e14a46ef4adf8942479c24e4ab3956630f43478ade95671a345594ae795ce4f42afcc68d0d162ac2afbc4c5230551161408607288957d614081feabe7430c291805d2be3140c08c55ef8a06570a7f0c30b1fc157b6140860703fd57ae2d387229e933d241df416182c2078a7c9c13d06be42827c1d1c31f063e4aaf4d01523f937bea0c802b0c0e4572588c6871621358e6f78d6f02fe358aaf3c65d236557968b48c6eabc717dc31255e1898a11ca9f7d2871e8206ec3d785eb1d9e4fbaa09c5bd2825577e03582a69f6f0efc7db8fb4aae71a1c589496d92da55cc52980ff164557760df8a7cabb745ac897811901ca0a62aecc027003a0482aebc14101ed429e8538f5ea0971a948255399a8864e62aeacc4d23f934466888782aba702142088fe2aba3087c8fe47a9841e087401542df81820b7c3d481ce9a231d84a714a019e5634424d9c4fd2261258e50089b3020a258aae7c4fd21850a6637c82989fab35a47ea453589fa14d25b4c1bb16d1501e25d82b70332070c3975009a01227aa959d2b3167931a62ae94069823332c2ab8c7493b731a43428c1093af275c34289da96630d8488e4a039662280c0e28af8ab9b17e4951c6672481339e9518ce6ab972e043428b86ab931a144f455c793d2571634289e2ab87021408c42bb857e0aec72455c193ba261c0e2893ea463332c9188a7cab7f1b1c29c52b1a56229caac5c0ef05c155be91a8c96996b320465a556d821a044c01555438326550a3eac5990fa921a606b8868846b0afc11a46b181861ac2a81c1552add5346061956ca5ff1b9497f4ec18daa3b02696c6631a59532e1cb9502a91f02eca6551a78962469a06cc0d924595236394958aa36b167c8da510d86c64432097c4ab025d521e1bb8eec980b0e64602478980e21e22814c0d920514f7e2d093de9787056c5e153618bf24d820fac1f529a1079e0af81e6a7af1bd49eb5481898a5202a1cc153291d5086293948c86b705fca4341d386b6074a374c6fd0dd141d62cc90749aaf018c6ab516b89fa45aa819c66720654f2e2ce8522a6e7130ca1c5339861650825a8c4af27951d1e05e8746937b166c5a846e98db61ba24c8c991137920162cf880497f3166c9b94bf586124ce25f3cbe717f216a45fa51c1a3825092adec38f26d556ee0649050aa8702ecaa155b986ee484aadbc119023a012485c54e38336538aadac2b3106904a60b49562801f1d847d2800f025156ce02681a11e2556c602283e509261092a63c4bd298d0f2e0d890e8833b06cc073819c878b0f141e5871a9df7162477d55af85a219e48325571888255c2050c1a5014156b62cf84db081e1272a9fc7272a7d0cf619e8f64ab571efc19a55a98b52569e0e28da2ab4b199c9dc55a3848e07faad0c7250e1103c6078900f0a3944d63349134ab3f100c28d559d8bee4232acdc40f248b19a492255998cd23e82acbc21f2b2b423436494f689bf1b4c26f55938b3e41c2ac8c3770e191f5685c87d520e9563e2ce85e690d31304434558d8426188aac5c59d25d556262f986510c69561eabb8ec50709502e0828188a743337c3498ce4a45b1304274434d869a05124e6cc570aba2732626c6830cfa2f6e16886ae932326442a6940a932326442a8855d17b52f7691693a117ba26d42a78c4c8f37019c3cd558589fe44bcac1c5b51fda1f54ac0d1510bd13fc67f885eaaaff14e40729400aafb1bc49dc4339824e0ce2abdc28703fd55e6333835caaef0b4c124557583620eda818c357206154fe1ca83692a7d557e3428aa0aa7f0c943638708a9b71674876433d89fa424c28d8049084a009c1f485330a7206dc0ae8145067a45727a4cf490669530e1d48307211553060ec945ca967141484154059006501442854ad90ea1c8aa49c363223951863ce8682a8bb0bcc1ed541f832a072a9f8c1571fed3cc681786091e62006c08c43cd81aa0f32275c5f918e21a848a981f100860a7c2754fa1881e189a3cbc64f0dba3e8225ac4b50f2d40ee00d802502352c76053903a940b0094014934b1eb6109a4b4ca05163a04040828968963b26e407f8b1ca7c7032404653c5808a402a8abc0cf22ad26c625b85d30a4e10c44d88568a1df12cc877539f847e4de294fc0eb253d4e562dd853a9ec70d7c7b1538786d6167408a851d0d9a1404281955ea5870e4c141953525854e0e1b690c6a6bf41dc1148624a4ff0e64114939e9fa7039c7e9523b819242ce02080889a8f08a438c8d4721660caa915d41b0d9d3d8e37a82451ec604f43668538959b1a3c3458acca3cb1a0c15584c52309475e6408cce8ec71d8c8eb86550ca633428ebd3f119b146d635d8f0c8c4741dc311516185060e4c1555135a8c24c8483b914b270d4436379870a9e874ba47a1929aa20704e4183927ea1ff0e64a0d832aa1f7) (ReplayFast.packedGroup 6 0x5a6c7b1966687db3c5c1f6864f19224acc2a889e6a5670fb4b4c50eb8a8632421f6cf1707da5a442a890eb07da3c5c4b590810d1a2552875c3ed1e2e1bf41af82450dee513c450864d00ba4acc875938887db2b6cb5582450dee3c5c32a83ed17de2ecc02e89c901fe06fc3468ac92b6e0e6c1df87cd0c2219221f6cf172d461954b3083ed21c315444cd43ed9e2e1954b51966106221bdc827855107da274c4f6830709ea16ac87088130d1a15dc4aa96572b8d4386437934d0d224382b30c2450dee2284326835f289e01742a18be12cc22f7c08991f125e95aae52d96ab0aa224fab55c05d25615aa6660854919215a9e3458f14ad4b1a3457156a39e2e1954b4e8bff0a922fbab4ec05d2d095a4659490810d1a2b22947c30707524a3c61c5685ad0a321c2a889dcad0b158c2a489c8ad071a344fc51f98d1a2baa78bc6fd11425a14b48969d0ec60174b50859d202a40d4849916b1e2e100ca0c9683004a039c9978609211247e2b41c1191bde5a0ab50cc670aba278ab4ed6912d3a30247b1856513c55a7e0a08748ad3b5a44b4dc6f9114219349ec92f52722515402a802aad331bf4b4bc05d0ec55a46b48969593c615446465693821e00aab48cc8d00ba1534604568f9d925a36ab68bdead1707741ac82f307a153261d494c8ad1315442a189b6ab6f0c1c1a7905b231d0fb62cb86d5217a42c4adb80e7281e17fc1f6544f8616513a7efc6d5262e3f7ab42d68519712b6e1d4835915b55a1e2a48c8cad0b4f244268549222e32329c4d1f127115a0e840933cad0303941a55469a6720d1a875c22121d54f262b189e2a3f31a3c56e484d8aaa319a1aac39905fe47e41aa884d0649235e1c994688757235c1c78c09075622843b196292ca6557c17693c8a63f4a7c98f53e18a0e4f82a2ec1dd28b959f61108f272852447e073811a9f6711ac54f43ab8756594a5a9c4711a710eae604955f169e305c5a9885b0f62235cb1483ab160e0be4a92831487570a0c178838f06024834526839b07563ecc7688467223d549610094a6a7930a0c8f594770bfe1a0c178821d0d4611ac5d19376a7670dc46ca48d986020d94863442986e210a246bcb4f2a4a305c46b876318122e5c959868d1546557c30893b328ed235e7da885910c63b3c3dd87d31812236446b8b97160e28c41cf929b242a1a3484a9149077a12ec0d181c3279154965cb967d0ec65494b2990ad06020e44602965b0436266c8a791f11d8259fe2a88beeaa4b5494b2d9652acfb2d3c60b8c09073e3ed4768886b10c612ec3e98a31229206f40e193eb11ae236415b868d0e5d3dce0a88f72acf71a441008f429fe313f42ce8ff1225d59e62cf85eeacef2f9c2d385ab17d13cde0938f36aceb16747865673a15e56126cac7291b295496a928be096a71bfc7da86e116a559c635186a5016d59be946834eacdb0bdc7c94811902215eab35c2d923d559a627e93e09dbf3b2428e4e8385d20bbc05b4d87814e3b7a6c1c1a90295302e05480b303bd2fae2b98fd096132c245f5848108fe360a5f5ce83090e361a584cd891d2a120c7424b019612256c2a88b00932b302c4ca855117d5599e4cd856317fd59961209192acc709c401f80d100bd598636492f49db33b641384931820224c2b2fc087093d40ee81d832a9fb30bcc7ec4101820a04044ad565da0b60d22b2dc30106d6431ab2cc79d20d5595e0b79088acab167cb14555f8d0a303a54eca9d0d1a557ab29cc092ca31a34551562997b21a2c604532b872658a28a9c283265634e269bcd370836454ab27c36b1e055936b26838120a559362368c710d0217fc803564ba1061b242cd846d18e20e042c854a3ac3e528c0154d35884a414c0bd8d34ac931e743674bf182164fb24cec99d17e1591e0d381dea477101ca364f89a47604647c4811cac8b583c1418d390d021b2c52682ccac8703940a34fc39f86051ab20c3df07f558fe39481db07a942462cf9090ab7f1b34adf563bac760caab1ec0ff1ebd58ee3668bdea15316648545639a9321b145ef563381c258cab1bc4ab086158d62b88472ac6715c40b94ea9844651fa6f0cea91bc158c62079360ac5f104c9b0562da3561b24841562b850e0e2ab14c28321120e24365830703723bac83555a589fe3b32a60cadd0d1e30ea9eec3712981301e1b38f3e953b301c3448a9ca39310642d091c8a183199420987050e2243029d9c6911e854d7637993b2a4e31bc4ad2524b8da64d749344ab9a7ba2b1c2a18ab8a36746cc0c181811b4d46ce04f817f1ad940de81b90489d7f0e4c1524e3780da492a6c0ce371b1203146c04e37817a02fc7344d5f9c6e175c75f4bab99964a5462f4b91975646bc5c84bb587260ab25d5d1b3084d2e468d98424924b2e445da8541175506be0628924801b49c400681ae96c7018c0348d5e8b0b16142618b62924b030c707444b889604aa48cc9190d0a2492b13c4b9086d58961c983848e931be429c91b10d9a315203ec4a9090213343a4807ca83b3b242904c55a49e50724d6cc5513593aa6294852b1d513e3e02884b91f1d588eab6851e87ff144c01b83feac43009c90b561f8a1a142c015561d83560792b0dc5ef035a179a825d04b18994bbe33392eeac33126c82856179a72131483556158aca15344e456139d96332c64d853f18e9584630382810cfd))))) (q (q (q (ReplayFast.packedGroup 6 0x193c4e24c7d98fa169c64249e598d615744f251fb861e47ea958d57f212548362839400a2e306e40da853a814312ec050516d86020e44781916d2aea3c9a8b6c30107223c0c8328384a07702c414483ac97af0c0c81d43ad875a48321d5c55d17c106f60de83ed0dfa19348b88bd707564ac410f93490c4d3fc62da8ff097af06f4329865519a245c43268bd7043e189c20c916ca2e30fb437e864d25624e241d58be1043e49040de83ed0dfa0eac2a1855d133645c4b598bef277704dc8d842a985520a929c4c1bd0ca6156463652b1ad962f5e32981bd2d892d169c48c6c95fb1a1c57e41bdadee265c0de4aa18d0e2d120dec1bd07da2a5637e83aa885310a454a8687154110a6344868f17ad06f6b6786552dde5bdc2a68565132e0a2c1f693fb1142334c5c08913122232344f18393225e573c9c3842919b603e49589585166e2f1c1cf8f41250e32a43d787b1037a070c76787cd253643449dd83bc885310a44f156f98d1e2552925c5f70dea13f48b595cf0816492ab7bd16f0c9a5b3c99e96f58bee5132b77d6ef132e1934b7796cf0bee51348b756f38aca157c4ee56f188160c0cb2b56ef8caa157c65c56698daa59a2b76c4fd0b4248ecab69092826705dc09956ad8d1e2d5a569d6ad15a55ba636d8720ad9f5b3c4cb96e927015bae08e809eadd31564b6556e78f5e1eec79656e58caa15342ac8c4ead9f0fb437e96cf2d820eaab6ec3ed170121364268cb8ad9f0fb437e865507555b26342869cad83156463356b7849a098c1a5567f81ca1f9ab11c0a905e9512ea07811aa49f00ac83b924ea69310648b8d67f22db45b466e50eb8a122892769c4130b3a4d221f6c64d07da43ac769841327ae45c420990272db93b4e8b890eb07da1934769944b2c453b4e11195951da5588e583865316714f5e11196c8a2e30fb432693d70bf2490481390eb0832104c8b88653154655763478bd8a2e30fb432693d70bf24904450902721d6512499096c1083245c29ebd3d707da43acb1196b70c9a053caae9684acff194cb6753d7ad6e588c9eb86532cfd5ade87583ed2d6e104c80a96e3a48a45bab5bd3d70ca65adc60756cfad9e303ab5bd0eb07da352cb6753d7ac464f5c2b28c0cac474f5c18890eb07da228432696232d6e104c02e89c90a922774b70d0c30c4e1404b6fc5032d995ade18893d72c465b7c9eb86a721d60fb4450835f2d6e194c6078bef182e1a4cb70841f081615247498bff0c5e397411f968eadc35adc3298bef21d60fb445096c9044a084c764854921862ffab5bd3d721d60fb466e96b7083245b2b5bd3d707da5b2410f96c4ac4743ac1f686f909fa5b84209909f2c465adc29c56e1a1d6445cb6fc9e70ca6266ab6ecb3b248a5b52b6dc68f16255b563448a84a6fb042c83b516587520f42875c3ed0c9a459481385f924824f5c8758c6d1582194c5f0840f0d1e3082875d16526fa43ac32983ed0c9a409c2fc92412db6103c2a196d4adb7150c5f750eba7ae4df487556d98d1e312ab6acac90d1e30a28b2d6d522ca4df42a88c52adab15748b2d3d726fa0fb48b28c6d0ca62f84b6a95e4a2cb0fb487586530a862fbc64b91652dab566c02e96d2ad9f1a1c5ec5519ac3e16329ebc3ed0c9a512a8cbc245232d4676111919ca6fb0fb49be821f2da94df61f696cf27ae4df432695190ca65b5c2ae8be11f425792b6bc9e913361a1c7d089aaaa33546463656d5ad9e4f5c9c0855d2da727a43448954ada326ac34389e8aa3b547462f856313755b3e37c86d31142193483490272d7a4c841838846a7af04f41f686d311424f5c11282130e915b2e607868915454f5e09e83ed0c9a46c4310537d8da619342fb824527ae4df4b6556cd844a084c01556cb9142193492b9321044a00aaa29c50928a5329e0758ca6ad93193431356c78bf617f4b2b56c599ba1a2457156c3814e02d427356c18bee107cb494bab8abe2eaa79dd10f1e76139ab5fd65724fd5af636985f926f95aee2aa8543184d5ae62099622827304e41da834496170c54585868f1505318e631854918ad4b269648a489da7193499088a106a60bfc1118ed30c420ca42fd965728bd289637c945293b328740df81c513b127c64f8868f14495ade0728119008e5ad2154d2e50551588e32694491142187c36485fd2c455ad6450864d0c4e188420f9076a17f106485f94f6ad6722843268f5b8c4e10247ad56898b4a33125fccbf90b954726a2484192392187c2fe956caa1302a405981e495c32b843478c3e98a35a24a848c4e983f2aec3478c1e93735acc628855113715ace2ae8543138d5ac680a92dead5f1a1c4d356ad8d1e30c22cad61f0b294cb62cb871a99434cb465056aba2ee0d12b53c1db28cd4ebe05293aead471b54367569b8daa13fc36756998c9a1912b49c6d51d923ab2b48c4150076148ab30c3b3076a02da7f2d00d1fc9595e08b9692ab6f1684a27851d0a36101cab6544f8b421404764956d0836148a9e2c49d278a1282806d00d0a394ace2ae855912b527364e68fdf8a8615444df4f1789fe3f7a1f6c6fd1e2e0fb495987630c9e1bf4a27864f00ba5462a27cc6d202a5a9a9c4c55519814ace1f68f170caa4acc7b188a10c9a09149eb969b133615745f084fd225e45acae7941928261094b3988650caa1a3455190892abd4ace1f68f170caa) (ReplayFast.packedGroup 6 0x1b840de86ff10b61ec4524912f01f21a147a08b052b862c42524c6e10dfe216c3d886852bd128fe2b1855d0dc206f451f8a4926da2c6251fc5630dc206f437f885b0f624b7c51f85a10d0e2c3c8998a38a5bf158cb5485a125bd4db617c963c92cb15544b252a19d921b34ac5827f04624a84b12509ba13625949b6855f09fa256c28d841326471a144b3509b8dc21bfc42d87b11e8203e429190931c4a1a14209824298b7158c2ae8c5a97d3085c3124a3f8ac615942a8909b160628fc5f4509baab2426c991936cad53158c37086ff10b61ec4b54909324bf03e47a0925ead53158c2a892cead4f10244de569183822a42affc5f71d8153e64849061111552760df914e988f0ad4a4e4a3fa9f23d024d4c9a9147e311a86bd5ff205a26ea5a5d0d725362cfa4fec689152524c63428b4a8203040449889fca0af2c7482b4fa18cd2088c7d0443388660e32af4cb2714ae44cc4e2558b9d92464e13f9192975f1a145d7558589da1472a21d18705592e363438b8ca56b4234aad96c7238d25d63428974a29f287c0e38a6a97730e648a7935f0c4a1b2c6024983a27a5124a218627083e5afa49dc93b256a260c5dc553d8d9a57a25f8c30117e104ce1878132a5eb198c97a4a0580422812809c0c32025073606181cca72719749c94ca78a2e329aa9dc7292d4d454e1c99152941716f45054d438cca350aa65c72729952d8e0328b62aa730d0cac553df8a024f7a19bc6e5066d13de07184f6aa6f0acc3c651e5a3ca19fa39bc04f0e6d0cf6378833ca92f01aca9d481b833e206a93fd13d24fd281600d8a049a9303046a44821833220823b6c19f0ed934de8948d36923b2474a9b50138956404a0e6c19903994d9e9b394969a8f44f46a3535fa27a4d7a9bbd53d2a7129969b393769437197cb7a493b943624ec0e38a64a63f01bc00f80ab015a44a481053139d123a4421e8e9ea5930e4c9894a45a59215542a48a4497af2f5cb2d96909de710047f14c83810648925ebd6910732086c6418bd704f2236418090ad21021b5c827803b02364c7c07380e5217650dc7794fb9803a021402492ae9da7039c0728ed299075a44ac2821b04f20c048568399229e045c7dc91f1190648ecb2b4a3f947e2d6cb4ec1bf229150cea1983eea627293498956998dea5a62ac2d5852d215a6627e9400ad2337ac99e5391a722430a4dfc5590aca26fa5d5c6fd1755315e2ac856513752fce62b8bf30a862f92b3ec6fd1c4a59965ef899098af15342ac8c56a70f0884024832c918323049c38b5eabe7595c9ed832ca41b009c90655e98606595c87d941aab8f0e449f653e58bde26b29ebd67d1e050c161b5941b06094e9e1b283950d9a140c28093eca723105420196571f8b3b245ef4ed39de616f485d4c8384823f12121d3e5190506f60de8243109a3b4a182d4b5004a4fb20dec64d114206f4769830504854a6638982a486530454897430584460c141b58329021644d290fccdb0c9e338286bd21f16750c163658303060a452c9d342a18542435a769ced30c9a06f412182231f424e4494c855d2bc94e4620993d6a53306f41218ed30c9a088c21d96d69da73b4c0de864d253247f426d840d08b14a6676981bd2bd25a1268fcd1f13c53b4eae3855d1da53f1e7e38b669da748846374bf186d60e445f89428909b596c99e4243909a06f4121859d2d223b4caf9840d23f93f1613f81fe9f7359947644243848606f47dc8c6d0c9e319c9c0959b2bc93ee6b4e81bd1f7215747e2959b2da53f1e2ae89789f735a742ae96d08fab1ca47dc4243837a090c89c96988823150c52b4243909a06f4450864d23fa1f5420084112d3a090c8274fc58aba571a121c6f500b64e440158509253214e42dd85b50b7a4a3407780b7048619147e28fc707195a7602e81bc900b1ca40ed88048fab1f540de864d08b1413e8278c530aba2722b4cc99722dd21360de87d5109a5accb4c84130b421294acd8fa6ad3321340de96b308265b8c0de5345abca1554b5450bfa7462de2426c1bd109a47f480a969d03792d161f68b810c9e2e0a3eacb452d32193485f81bd2d32136c3ea96ef270215549a256998faa45ba9d1c55516cd2d1699e87d5837a1f549d18b448fab06f4b6787d496db2db42a88974ad0f2dc42a88978a7870e5c17693b28fab2d140de87d527474914a66923e8fab06f4b5995e92d662d140de96852d0e5a64b4291110faa4e8c9e196a9986a1a1c66353c38a92325c6148c9d18fe0dc49db93c2ad0f5aa432796871971213642686852ddf31bc2aa8cc699172ccc2aa8b1e968b5bbc64581bd09b62d1402e95c2968b06f4acd8b450c9e2132645cc8b037a47f4949c4132489322eb7e83932dde06f41f686fd0c9a47f4369821f24824a4c64584bf0bb6443ab7ed5e50a865bee6148687192d5bde1c990baaddf5bbc0de95852d32570e20685a10f86351485e85010a06570c957569989aa22846a287c3021a14043d488a12ada09048c98fc52d31599613f9664addf265c0de96b32d9f136c8fe56b3837a567e02e951cab0b265c8fe4eeb83623baaabac613144553d620a80470a454e267648ca1023200ac201941c99431474acf956c98f731ec6504c8ba9ea3b141524c6398c61554645459582f216520bbc227022209e209fc30f0a1204fc0bb80f6a69304eca1b853a990b)) (q (ReplayFast.packedGroup 6 0x4a6c84a86970d2926562928a510dc21bfc43187d310b21eec767885b0f6223d463b8b1f073e4fac7db929b212a1a5c07d86958d2a1e7a4c6c429131a596c37081bd0dfe216c3d8922328e2486a4c6c4292cb605dc20881bd08522634910859f072613f428e900d2b9e4c7c203967326ca24e24c6c6e10dfe216c3d8922109fa168428e925f202a157c54a493d93fa10a40bb893d072648a44bbd13d12ea0444085935f08120c124bac229065625d4365938492eb08a489e832b21fe1b2c9294947ace6573a49ec41102ee06f49148d4b12790ca627e946c82ef45bc2088429128e1b840de83930dfe216c40191fd12ea0ca489e8229131a1a1caf28c2f060205dc13c937d250925d637081bd0dfe216c3d88411128e25d437081bd0dfe216c3d88977225d25d634389752ae5263678181230b6a14ec8218278928f45bc214898d268a251c87a498da68a1a1c61a81bd0dc21bfc42d87b108221a1c2af91fd17b2427c4bbc0f91e8255ca4a3c115128d10462148411109b21344b0c2232c9d1046214841112c225dc4ad8b1f0a862ca24bbd57312c3104437081bd0dfe216c3d88429141208044b0959500ba257ca3885591461258637081bd0dfe216c3d889610d0e25d6af29471148125860de841112c21b8437f885b0f623d0407c95570d0e25beb7d854d17b1258637086ff10b61ec47a080f9141208044b08a450d0e51c44b3cc1d0a92306a4b0c68712c2259620991bd0a3d25864b0855f0a9a309a4b0cbd30a922f524afcc530a9a2f82208c1bd12be10443428b270a862c6a208c6e10dfe216c3d88685244251c4208495fa67a257c90d859d0dc206f437f88590f76216c3d882f914123d0410080f917be148c8fe912308364a8249cc393287624e4ab6495fa4361b840de86ff10b61ec47a080f923fa351454a855f18b92576aad92f3289e53da4add55b083253dc9b8944e92a7106485449479a8e44f41148bb9210a50f420f941a927b2bec37086ff10b61ec450f9471175124e6186827f0716293443249318812506a214c429126225dc2a885650aba158c5b78b4d16ca2ddc80a859d16b655643458b7e926310a44f48429037a15744988ba7149e06fca85839f18e524c649885630aca10a437081bd12721bfc43187d3127a251c517969d1825251e2ce86e1037a1bfc43187d3202a55644d4868b14e25a7466b493d8dc206f437f885b0f6229a45fe9133202a2cec6198ad50d16256c65b493988522e545de90150b3a2e74aac8bc49263154421486e1037a2ec437f88630fa629640df9149193110a62148fc7085224c449c893d1a961a1c4b7493d88525a1a49cc42912ea24c62148fc70ac6159421489312d0e352c49c859d2ab22a8249ccd4b0d0e2d5a498c565085224e449890150d0a4c6a49cc68516d910a64af842912721b840de895d0dfe21647678961127a1a244a3895925361a44349939312a524f649c895f1279258621489390dfa1a24565495d92ba257e21489390dc206f42ae895f0dfe2164767896512c21a244b349658aba25924b3c947158a4a6c349869127262af24b2c5510d122ada4b0c9390852157455f495f8aba10a449c8a8e885324e421496d292bb24e43448944927b1a243428950885324e42a885650ac624f44ae859d12be352caac842892bf24e42a886891591257669e8d4b15a924f62b28939127a154491a493d953a40545564939927224f44ae896112be259c4b2898398ae266a4b3c6fd13221a1cacd89aa92bf08a437e937f0d0e56644d2495d92720e644ae895f12c324f4ae2495d92720e6436b86fd12ba08a45dc840b083e49fc28c8fe892bb24f44ae89610d0a4ab44eb4961a02a28a24aec685048524f649c896112ba24f42ae85650aa2314c5f08965845244f41cc830104f219a489a8ed3248125860de89610dc21bfc43187d312ba157455781bf22921a14635496192ba15745d2495d927a24e41cc895d12bf08a489e89832c762ee4b78811708160c94b5f826b04fe0a924aec565152a1b840de895d0dfe218c3e9895f037e1a1c8a48961202a4c324b0c95f12ba1b840de86ff10c61f4c0df91490aa21a14647495f8aa2257c80a92cc92bf1a1452b495d8aca24e44ae8229256a256c5c6495d8aca2a54343895d202a4b624aec551175d24f649c893d26fe1a1c6348fa118b524f62b185650aa224e40de893d12ba08a495a895b0d0e2f524aec6e10dfe218c3e9895d145606fc8a48c0292bb5ac4967493d8ac615942a88bad127a2e4a4adc22908262ee249ed015173124e60de8a171272256c49e895f0d0e1a14959895d2b36259a49ec6e10dfe216c3d882f914123d04100868522c624f4a3889ba927b1bf467189332bce14448db893c92b72594343895d2b86256c2a689611a964c8a4b2c6e1037a1bfc42d859d05f23d7c07c912f0a461a144b2955708321a1c4d1854d131925963d886fd2bd2153434389952b86269a49cca170dfa1b840de86ff10b61ec451f8939137651c44b24a3fa13616848b34a298d0a5aba50bc1bd1452285c2ae86e10dfe218c3e98a3f13fe06fc8a48b22947f157437086ff10b21eec42d87b105f23d7c8998153212a294a50bc55d0dc22bdc9b68a16945328fc2b285510dc206f437e859d0dfe216c3d88a49145244bcaac8d4b01f23d0457e4a29a5262c048998a289493) (ReplayFast.packedGroup 6 0xda6133845886a3181453f8eff0d5d0c761b4831d06a10d76335835c863b0d941b48aad14e20c7410c86d7155e1f0c36286c9049a51a2300c46b0d05163e99e94570f390f6e2618680875b15744f04395a4da163a1b4caad14e20c743008221075a046c07389ad06ca0e54393836907a63c2c8ab838a875b2ab48568a71063a084410d836504320e5436b93a7021e57cc20183db219242e437d86cf0c0a0eb21edc10f072a42b4538821106ca57cc10c866308064e9c1108365143e116402d824d2d860f6a556c60114e2088c10d8219155a4324a8e90f2969730444f54b2798921a2c66c4aad94e208848568211253e0d9410c8395021e57cc2018aad21721c44a748f0b1e02454255fc22314892abe538822304362912556c36504320e5408795f3080640d2522d5f9298128fe63e8cad0b4a325246ccc7d198919163468cd88c03097c53843db804e47c432286012866130423584e686cf32048eb8cb50b4a327a181c68d13c50bae5c286fe843308641b3839506ca28fc1168c071b2a097c129826d05d60cb489b91f7215a52bc9ca85bd1db108b687e805f00760cb210cc3650432527c3d3825f1e12459210cc21906ce0e5436b90ad1e3a088c84c822d0d8e1b2c18194ff169a00eca25840b0c49086646c942906ce3c0c1338b270422097c01e90ad072a3c2494f83db07a21c445ab86c3148a301c02b810b296a056c01e83670a763b84556842104322b7a556c3ef09862e8a522c6f50d863e9cab1805f015229143b19313155e12845569566955f29143b19465157e313474f8aaf0aca26a45a54b579e0600f4856836704224a7c5a68f03007a42b41b38211253e097c78483d11f2a14e25a6c15b0a712d2e9628cc8964f1bc48a04b238b7617a258dc46b20092c6662a86c9144a1e72588cdd71cf20cc472b464b8dea47c43254b0f93c60fd44dd476d81be1db2582c5ff1603499c9f0802a95fb460c626410981ba0424a124af78bfe3b02576c027084d2b468d88624948b2a5460a436786ca0d9a1d6ca45072a1b5c0fd9115075a2192522c301072a4cc481d886483ff07fc908864a86cf0d9c6038395148a0bcc0678a3f06d22672565c4471d1d2afe9c3807107ca27f255ecc3907522aee82d8344955f2abc4ee41dd83ba59c2517cad115d92676517899c956f51b4aad8ec8938b271460749fda83627f2557c4cb13552ab628c84072242595a517ce25145d2a862d084a286cf0d94781826706ce4e744c8430580e211ac1824367872a097c1b28d9506ce48ba54ed6710c892a3e547862d0c5e3a4a547ce530c5639722f6c5ed0cfd29fe33f868100e21e721b4c39506d21c9c1ed4a5381763da2148ce3b1af20a44724436786ce294c7774a7186ca3c0a1a8c7a706a2447c61c4a69804e007408d46018c0219147e483ee85370a6c9c74219a9360f9410c842694b359dc5f396071805294e133953e949f12fc2f54a49993632c42d58ce8948b43f402f8117065928fe394945c945f28bc2b08547139528be4ef854f191128a67508e950ce6398a50fc5a1072a4e9ca36851d080e043ca9e93ec942f106427049a383d654dca984995932a268a505c5a91d1d27f6b2b832693af1b9483f49c5a4ee305a4d4c4cb1891269e07c8f469347321c66685ab1f3526569db8ca31f3526361928327008e3b9a4bbce931cba18bc75349758cd61c324a8d29517562f82334c66908265b8249ed07728324572498d2fd0dfd033606691c692474fa42f440cdaab610642d0943d255e010ca0e92f3010e02a4066847b0e591a5e55d855d12a110a62b2854d138905de86f91f11d5903f607e8b8701fa10a434b892302ee24c49a8492381fa4d4407e897512461a5c49e8429037a25dc5b38559169d25de8ba9139081e136c5c28fe314161bfc039885b14222d9c5798775020a41b47af816f05ee5bda498c36b126125d607e892316ce150c5b84965aab6471c846810d022641da498c39912ea44f41149199064a0444498493d81fa2de407e93a3124703f434b9351085225740bb469781fa572a0bbd17501fb1a5c21489610d2e05dc07e86e1037a2cec17c892314121bfc7af820110b603e48e387b1270251c453c492382ee45ba34bd33d02ef10a4b2d817701fa1b8421481bd16760be434b895d12463d7a34bc0fd16760be40bb86e1037a3d7c34b892394f2041463746979676334c0de8a090b420be43708f5f01f21bfc42d860f2b0a21420bbc4292cb61b840de86ff10b61ec407e8b3b0d2e05dc37081bd0dfe216c3d880fd16763d0407c859d17be148c8fe841f037a282410086e10dfe0be442c87bb12464a820bbc1bd01fa2cec37086ff10b61ec40bb86978d2e51c4af24177a3fa03f40de8b3b1412080437086ff10b61ec47a080f912ca1a5484e841f08160e4c34b8cc70dc205dc0de86ff10b603f459d8a090402218c3e987751e8a49841cd82d9055a01cc82f816f26d51a5e07e8a788d2b2fb46634411a38e1064979822b283905de5e680fd8852104449e86950d2e05dc6a5814f12c206f49c086e10dfe216c3d880fd28e25b5207ec52501fa281a34bd33d0d2b05dc2148393131a25dc0de8429029e104449e898d02ee352c37086ff10b23b3c4ca852501fa265c5a540fd8dc21bfc43187d310b21eec767885b0f623d04a3880fd111629fc1cf93eb1f6e))) (q (q (ReplayFast.packedGroup 6 0x88c1c885f906021a5c1b6896104f20124180839120d21934a99836504f2012418083912a6617e436b8691210e1f1c1f280e7281e0e1c5bb86fa86cb3b441cd838701ce00ac2058a6882370c7408d80fd045a0db492a432195261a345e3421b8b461a44b16411b8436046a181c68b135d086e180831d04360a0c5b691ea8237046c1b4830306ca0c74116836b07220c040da90ad064209e485491fb08064f6a190c4ff1a6616641808391215a08b41b6831d0dae0c84087879d0d9e1bec81a8bd50d2f55ec1438663847a0c7a1b2c303063a08b41b58391060206d4856811b06d20db43318279042208845d583648cc70c041c890ad0dae043c08b8b650f3a50dc18d82871d921b3c29d86fa86070c74116836b02360db487990f9170a198c37f83031a3e193c2ae8c6c86071a5c46083028cc7218c3e996a12d061a345498a8d2d3a25520dad427217606d41c343c7809201047f1432b8d1a2ec44aa419da86e067485d411b863a08b41b6811b01fa4952120d065063d046e11682570482086c08d839906562ab41b4424186d2046c1208a45045a0db418e86d7081a4f2c395839120450c7e1c283b706370e140d8838a848308b41b586d70bfe0c0408d8279044242b41088b0106da2f1208dc369045a046c1b6832106360c7c120904904d20f1a120c31d0dae10342d08be7093a12948a3846b04823e9a08dc22d04d20c8408d9049078f2f04522411b86d20154116836b0dae17fca2586f506da046c26d89ac82371b5c116836b0bfe0da402a944b0236007c37a825700b60c7c18d866306da2a7488f8387286e0f1c2f489ac84830904b2b4be789b61cac8114bd58806595a5e9c68d15812f168278a9696db0ba49644369845a098c13c831d045a0db41b5826904c62db48c3831f055a0da25b6d18716da2f061cc82ac96db2db413c4bbd85262ba25b6d18700760c6c18f805f014a42ec88f886501ce2db25dcc4c70b9909062ff82412be92e56042802a96d706fc6d14941972a2502565c72b15492a7e8f58a4494e300fc02f422d872208b2524ccb9147f1a3456b4a2fac36077c2f743518c0e0d424b0c2232949252e95c84a286a30d443ce49259c3e05546ed48c18aba5442426c0b52555141e28393068fd731dc9398c6e8c77198493e459584461a822c7c0a701521aba1f3c6e70e4256ac438422d96d629c4856822d17e2009c180831d0b1e167c1f38b650a16163402b8595207a21322cacff524220e121f3c31d045a0c048568bf1004e2dac2c78a3f14e2167ca14802912c23cfcb2d894b0dae02c405994371ece16548b6903d0c0a3bcc77a90ed0946313434884c907e20f9c31d87eb1d462b2cb2947eb8fd6594cb728a488fd71fac5f98ce88fd7594c18e89250fd615643228a2e8fd7230494d88710fd6113c2938c52947f3fb49a48b648b1f2dac53890ad045a2fc479f965b063a163c51f80b1016645b481e805d245e3bb43574a3f804e0c045b2859b0a1616342e580b5098e40f48b648d9947e23624edc5f30c2d163e5b58a71215a08b45f88027005250a44b0965b0602252c18e929f13b610049a483ef16ca166c2c749dba15a08b44a5942917e2009c1808a7112c23cfcb2d831d153e1b0c378805702b64d2429d90bb16ca06748239431177203f44ed4bb9850a18025b5ca71215a08b45f880272cb60c044a5831d060a11a48b680b116c92a7e856942900524a7c18086d722f63db42998a9f286e42ec0ce871a96c33abc5b08eb308863ac2553cc1f0d161a345534b61889210fc75a4a7194e208b2460c8c116c216ac5b54b5b8d1631225abd48305492b9ea888c7492970884884435180de02b41a8489791ca225a1b4c0fd15cd0d963958b56845b0c74116836912960c0478194290442447c5ad8387286e3c0c0d58301218e088c1b24bb18d1a15745604baf860625525d2d21f19d1252e1b4822d1e062ebc5d28223043619aca5b830312952e965d7822d1e060884111821b063a0da41808b5b286e19aca5b942902360c74772871125aa078c5d8893b174a38725d8c68d15821514564494b9296253c29f894c975f0da45a5d51d16952eb60e081bf17810da61168f03042208841b490ad17550d961b285e897573b249c84ba78d9255147644ba598f6323c2a58cbc86d33c0c1108211045a0c741808327021e42b4b2b8ec92476100c85c8b65014a02cc2738368973b48ec5224b9593be07144c44b5b860250a488f90ba845b08b418e83011e0650a41108b5b0e4a536c08d80e721760e1c05280b3286e06ac2f4863f0bd52d6e180942916b63c0c110831d172a046c07390bb286e2e6629d8990972b3c0c11090ad04223b24a1496572476088c18090c714892e4e4d5868b13c52dfe2cf90ec865b1a2c5ae422da15a2dfc116832d06024f5a196c32d044608b499e432d845a0cb4192933d0d965bc43124b8d816a588a116c22d16ff0c04863422d9e0608841808327045a046c0738027063a0e1c5ee8b77a2e257f25b7c4071f662a92116c31d1e06084411089fd004e088c180822d230e02945b28b6d9a6e29125b2c17d21752d6ea138f95070d26164ec898496af2a945224abfa7423a9218ec31d00ba0862538c9612cb6291218ec31d14e2086c8488abe955f068c6fd436589b6291218ec365063a50a2556c6cb0d8e4f5250fd6ab07a1) (ReplayFast.packedGroup 6 0x31ac6518620926f258c49b4991a2de51fc4c84b2398162c8a4c8c6fd195a264409183070d424d2c2fc95330da600fc62a4cada0d2048c4af8ca386be096c9d24abb8df22aea512c4fd144a107c205893c99331ca41ac8c958752418a644c307071e0ea48698f2f1575320618495a298fb13f4849900d144a046263dd40d0fce0d12639c38f266931ae09e91b098b704f40b6418983120d4c0828c2a98af4d646634c45821e30aa619c4510bcd30aeb6d8a84984f2fdc1f884f1183f0414896947097332b04a3889f88df71ca42f583d103721732091c1230df6412492c4ac7ade6599a37dc6fb22dd2806599855f160d1beea3f8bf302461b4c613812328fe1bec37e86a120d2197c5008f2b0bf22bf405985bb071e2b1c0a28b98958f09b49d94a018e523fc460f46fb8dfa280483486a128fe48bc37e865f0df617e4a9986d30816107c9b28ac6940341a437e947f0d42048c08786d3184e197c2fc8afd183e02cc5008f2b132205340ed9242984f0e3c5344c1f8b3a102c2fc8afd183e421c2e394b1212d307e26084c7212d2c96592855f26dd301eb0a90e117dd048e07e86a1180e048c2fc8c1d9826306e2368d3898270e4c14191e485bf0ad41dd82de98232f9c3504c0781fa1a845f3812297e31c641564be7aa3e01148b04b25964a1534581412381fa41a432f8122970b1bd493441238246043c4a98be71709048e09180fd0d4254cc205841f26c92f5662589f18d1e2baa091c0fd0d42043c4a9812313e2103c5c2cb850dfe216c3d88bd50ab228c45839471169d2f5637f885b0f622f524f8c123170a043c4a98be70dfe216c3d883530ab20d2c4f89471160d048e07e86a10826107c2fc908d021e1b4c5f8812317e72f94347838b97b2157c61a4123a25e048c57e85bb178614ea091c59d09fa3fc47f681230e263f941c5957a97e31bf407e86fb158d2f9ea3f80fc97cb2b5c2af8aa297ab31dc5608b67163e2ea41cf92e9052a1cea5e4c46d235631342c784c115bd2e9e617868f159d2c666368c53085e2f82563c6cf2d362e9c57e8287016a17b253ac1eb2a6e46224dfc45b137d0eb62aa83ac937f1a448434983acde463a1d5c98318ae0eaa4cfc9bf17ca15744cf4a698e524cb24a9c64d20d206f24a6c1a32381213e2a88c9c87233db41b5422d85fe45743039656822308b49b4410b82160444015436d949a05f21b5cefd20810a8602182a086a730843478ac086972a343478b5c860b13642f74221844230da13cc68b184103364a980cc849f1674a1e422d845a158c2a4894c845b253c2a88ac6844732ec53a81c51791088629f8c2a8423193481381bc82372eac57441178d1e26aa087cb19021e0e4408d908106a6467477690f2821f0d2c08b836d215a3c0ca14821104424a7c08d94f30696045c378830106da3c0ca14810f049e08b2087c34b06da045c90982230b423d9480a84fd021e1c4c91d912127d9045e1a5811b0de60db4781822104220c049c19429072242b411186d717e6045c793827906d6039c2cd8c072c3e11a44238be70b19045e08b834b02361bcc1b68f0304420c049c19429072242b411186d714d22fc41828605207a213c626858f0982597a534c1170696046c1b68f0307222f5208bc11b06960db4781821106024e0ca14822314d20d2c37982ff21020db48198223021e04541a3823f022e093c8184c07869640cc36b82110442587c304922a97e7046c9fb834b8722046c8ce908106952f9e9d794352cbd2aae1418368931b1074312434b963243ca127c24f0e150c8e051805e845b08b417f8f0306960c8c4c64223955608b4840822314892f5e209923697ab1bcc17f898d0696093c9cb4bc18ca2330a5d8cd5b1b2e027a5d6c28116ad2eae3478c4896332c64840811a96df547c020916096332c64111c22316dd2d96b7c89aa822f1b5c08b810f16c92aee55d838695c336a45704b9d805611c4a304b778d1a27ca58cd33d16de0884108811b15562c645d38b77215a2e9c5ce965696ef52a47ac4b6f95563c0a5b6c4550a352c6608d82ff15561b5c58c86f7048a2f5c2ff933916da51a49e990ad2b8d2db65eb82450dee1b5c2ff933905fe4de48568f0327b64f644afc95f0a8615645f74b19a67a046c17f8aab0dae42b4781821104422db458c904e96db1b5c555811b05fe42b41c88f030422088437e8bf10c0a31545228305207a31342c784c1010e3bd424f8401245d2d9638c8b650c1200ac367851728ad198e0e3866296cb101c8bd8aa11f324152580c4c718992b367cc849c955b1a3454649af927626bc1904aab86a6046a54ecc510d1a5022534c391215a045c5b79656944306fc0c449afad06071451f4663837e27da2cac6630b2926260aa83be92c317fc96848c18d161a3455546978d1a2b6218ecbad063a071c5364663a5b631122cad2db19a9100e5668c2c87173b14331436ba66209e4432436987160c6c432431d93122eb4510427981620a2418d411b823608b41b6831d04f203f45e78ce917120e7c1b589eb27424a6c43a87d32bba0efa1b2c0fd28b5046e6f5811a84f3046c2ca85f91d52088c18e822d06da0dac1c8830104f21a5c1b28c1513d62f3c5c48ce914fa01240df8f6f0d22421c3e3810f0ab631d21b2c11b1d5208b41b58365182e15944f64365863a08b41b5811b0b2a)) (q (ReplayFast.packedGroup 6 0x201681e867f050e00aa32ac4671745183e37e8c6913491146228851a83bb043c0ee41f387e2185a0eec60f0caa182c54a81dd0c9e228407e81f30dfa4fec4b08aa9100a0be45a283930506032c300820125d21ebc3dd94bd16ba2e943d4830f0d492d7614582f9073e3ffc4368f43276a1ecc0ca8691056e12ec060947712361cba5a2d1f92d064cec346805d12a920160ee860f114203f40f993f90d1a20145424aa98c1e182c0ee88a101fa07cc5a2868d100a2a324b0c60f0c9e22840ee80fd03e62f2c3468a93100b0e4c14180cb0d4a180440248b5a7be13fc85490fb1a69201618787a88c1f077407e81f30c1e22d44028a090402032c8fc480583ba183c45a86e103ba1bfc42c87bb05f252f434688630fa63b3c07e81f31412080406596831526229440240cb87260a0c8f591610c0201ac042936514ca213406548b5940e2cfc37086ff10c61f4c42c8ecf17ae0a2c57d88b7116a201690a93eb2536501c8a4460f971607cc0ee8af314222d0c07e8fb510b6218c3d887d3155a201408283931f6a2d9c5c98b990c1e2dca402c31706320bdc1008aa68c1f03e48978b7115522f7a2f8d161154e02149b2421ba536086c90a436985060c7a0eec1dd0be2182c0f98655037a201454a860f202a22841c796850a021f0c6a2956d0d9a0a1c1b448058be21954305959f152907760f9859f1d7207cc2f8859f29ce19543058a95100a07cc2f886550c162a5426d87290b3e06f4450864d209e544c2f7961b03ba25822f8c10f0be10fae26d859f081a563c86193cb0bde0fac7d7849e8be317c45ae860b19cd2d765f685f1167e2d745c54bed8be247e25ebc68d150917c6342810f03e617c47da885b0f62182c59d8bf917ae572ca388f4101f231bc2d08cc71a8a424c5f64bd78be22cec5eb8fb510b61ec49e18d4097f317c453c4bd78be24f3220bd1ad082e45325c9c46d1a72454c3648cac93570a0c833961705e22e8a2f8c10f0be1183e23684ff202a103483a905303662fe22f8cc19172617c44d58fb510b23b3c3078b5d165e2ccc8d68bd728b1183e7da885b0d1a07cc2d087b10db62a145678a0905f23d0430780f910a2424c27a8ac8983317c44d58aad17333ed442c8ecf0db62dcc5bc91ad0b4e1a44391839b11ad2e4e4d590bf1726322c5aed525141117c62f881f308da2d743648d3896bb3ed442c8ecf0db6420c2d1872317ae407a2f8c1f30be217fc5ae84ff173117c60f9859b1f6a216476786db17921b242f886050c0e414c84185a30e460e6c5cc8aad1f6a21642cd885b0f621a34b528a8524ba0e3c0bd891d1a6e01149a34b99955a2e4e7da885b0f621a345cc8a84935707cc4d5859f1e1a304484882ed2786047486b8cf319f209948f54b5da356420c3488c18935707cc848868d03e6167c7da885b0f622a345428eb9173107ce30581f28d4b0a0ca3b86a5063d07ce08781f30d16365432a8c35152a158c02e89aa83e7350c345860d04021bf46ca864d114206f432a8b931e2a2d745208b9f152a0be49748d5b0f5e30842ce94f503e63b246508c4b267626aa0f9c02503e659a46148c6518952e4e34595f918224f0c610855d172536566a1860d040228241964c3b88b64532306c1230c1a27cc61d4cd7861a335a632c39f142b3b3c3dd833693e727cc3478a152092458250ac60d02462b72116c22d225d183609191fd0c1a048c1b68a448c1b043c30689f3824647f2306c68b18961a2c30683ed02461b6c7da868d10b61dd43d88803060e28544f94aa7a0ce31948f54a159a8628545538d47820a0c6430a8f50942b4584844807302de41b461049f39a7a28544f9906723d60e6c16c873a962717fc75649158bfe4bd2308c7bd0f621844974460d821e1a2c6a38b131a7a2e7c5ae8a4111d22dbc17c839f267618443068f431ffe4ed443687b3122a14a415b84bb01c61e7a6add4710a861ebc6148ecf12c24bb46254d478d160cb437086ff10c61f4c5b78123148a34f407e832d173e59ac9f547a58fde1e926a1cab5166d347e02e8d1e9a8327a453c9133170d34f60918d33948a529c8fe4d1f81a61392671c51d201a146ca6781188a0f1b442834cd78c0e55ea55bc419156d328e00d8ca2801f0cc40074c818c063202300c6050c011406280923a99ab350c86044f7809a13da050c2c301411cde01a8736874b030c1d249d98772276265ec0411f1132d62c894a2995b5934b254ca380425632007c2bf001d032e065949696df1a2c625436d8506547c5f38b6f0032007485484730d960db484444739a72585c2394c118daa59d2607d4370b952f5e1cd869111ad2ad63458b12909f213c4f64aa98d9a3502527d5410861164603680710b2127c639492ea8807100c3468aa8933327c455a49918f8e546203ec0bf00f925be52785ee882f1a44a3a438b8d1e30ba091c4171322048c5eb896e8247105c607899117ae105c09191172de60e2c3438998981f264420b8123021e2fcc608896f92de1a1cb7d854d181d304620991bd21852fce88b95da9323105c3508413132230445f94991824617e420b95330d42102c20f941922ba104c60381230bf2105ca9986a10816107ca0c968f12c708fcabd4417882e264460896fc882f26444b183ab248a26440919155060e258c1d583930da6105c5ab827f2296515462a49638246) (q (ReplayFast.packedGroup 6 0x462c4e243498286266c32d866704e2319473e4143983a305c6618bff19923d4c5cb814307363d2c3e58ecf1f622fbc64a85f70bf230344e291068287330c5ff814f19923d4c5cb81c70622196c46d814317c2040c08e81e31b41050e379830706924bbc3898eb3070e050c0a08ee702f933266618bff0cb6305c5a78cc91aa20e7c5cb8f3f0a962fba6a8c2f9182e3cdc5f78f3f1eca13f45cb87110a3a03e486a4cc9969e305c6618bff0cb62f84081853f17de1bc46648b970cce450269fc6e7066a50447a64cc985f20e7c86a4cc38cb6199c386465b86c2196a64ad32f187b155c5f0465b982e2d3c32d8c3d17de325455183771336199cae68373297227145cb956517fd32ee3488ddf1389325664a83771335325661e8bef192a2f842ab8bff0cce52e264acc3d17de352caae4c3d8cb6305c5a7810f160e0ddc4cd81270cce0dcc5cb909510da1cf4100887520d2271494d4c238736532c5cb465b8dde196c5a787050dde043c5838c170e4e1c948c58b9717fe08049da886d0b4616a42d3812517de58045fb4c1d821e2c1a60dc8030f62351a330c5030d92369420d880486471984a4c4017802e0c8a5fcc22b042e00aa5fad365071908861108c2297bb032497244b98c6612e48ca4bc980a201a4258874e97830acc8df4b9b8a7214ec2828f0e943b1c6493c49d9829e28744ec81c117752dee8a781c1293a2efa569cbf5048e464a460c8c115a52cd60f8810f045d2b662cd8c1b1791277e84486cb1a71127e20786a10bf244e462690050152135424f804323a1276e1c985f91bbe0a0c929860114ca4d9416b8368921b1ca426f4697921a14046a58cbb13b6277c3d4869693bf352c65d869713b624346a58cbb278e168427e900d28da1e7460e49db821e2cd427e946d07e246bc6a58cbb0b42403480a86d5004a043407489df173629b45bd91330f6a20a44ed820917ba2b624edc90d0d0a33245828cc31782276a5eed1af01ce03a46a58cbb0d0a42246644b9ba1d613f46a58cbb0b424034280890d1bde4f1a297c75d0fbe14bc25b8f1123b1260661f8b59073e2e6a4b9c9e112e60e7c4c04b6d987a37824bfc97f13852d760138d3695db51048c74abf80322bb255ec2b31de12ac60d48dc8868f2ac455e899d1562047437987090e220d1c817811928325a0255ec99d0de6365438487110a3a2f72558c99d153b096c9cb4a979562132c56b466989821aba311c359048a2af21d8d599024509161ae8359047e0914129825b049a2a5c02a805b2b32048c31183b1192a3bd2311d599024641a4abc83590cd2104c7648f6f283a188c55f80e71a7d2a5e12d824d20d20d648c3923f19110f1620c8626876355e44d643afa38e048a1aec3af078a35441d4872906b2418c54e835d152d0ebe1ac83c50e52354436a859d16ba36746ad900d023200940728345075e0ec478e83c916da09c46088bf89ed73e7c18c4d9d9aa2015412687c31a652d762ce8bdf27961b14281841516ba4e221e2cd5106ba26b436a8d5100b60d741ac8d9d1f123dac1298bc3078a0d127b5c3a906b20f447b58c389b3b0d642d08f6f05da097c6ce4f898daa015476f823f1ab614727b7cf231ed1356e3628d5a9ed31c4488d4abf8d4e170c4ca8abe9eb318345934d51875235426cec60d156535466ce872906b253246ce81d72d163d4c1ac8f0900be00640a38d512cc937b672984b71cb136767a9899c9ac30fb476841ef809e07ba3cdc667272d17f62fe8f4521850ae613f8c8083df07bc15c879a97d346cc6f691b31ac236722fec5fd17d13d1636492511d913cfe3938f649e6b166c8624dfb8df237ea64ac72919293c9e2ce968f1d92102c28d43eb89b6167cac783eb2c3636a42e64ba5ab4a21945ef430b86162e9278ec59d06091c1e37987250e0d3c5613386249e071c949774eff8de6568277ac35d0236136c2078fa703d110169b0947f2d7a1014b664ef38bf217b2777d0a5210d3b9e51290b89db3259409149bd88d226f21f7c5f9083216844b29371044a3b24a0e83ef2ad93b4e28095952dbe53da760c66522193ae6379865b232d3ace183965d070d3ac611794bb26293abe204841d283126f628589bd0b3650d42c64b538c0a2d4c5554ead8506419c1e0839b10ea3ec2754cf35031d3896aa59492864f0bfc9ae81150e260c9a4a5c94b09c1322697886f9191137ee18594509bd740bc9ef49fb95b2255c0e089fa9927324c3914c69861231a26ecc2ed21e5372682d83949b5302a423384d715bd365e6a283c70f85365637986d11ab71b2436694689a8319aca5b4d37a002109428f434780324034366834699cf14fc5f74cad860e419a4d4cccb135230525abc1fb16ad322e1c98aaa98d3083ca224acd8b422b345504c6580ae40e25e0cbc11801306612292f692cf5aec4b34bf9808e08ba5f6c309273d258e183896293fb49bc59d429faa5a590210ac21507320a7c4fe4ba58a12575a203c0170046109ca2b43ef880e11ac1f7429f8b421804203846b053e128a5d1c3a9241d2e6603795de96bb0094184823f068d1f0e3e195f11a892d167648ca09603043c20687c31a8a3f8c02e95ee955f00fc2134aa98bfe59c49684a95845e07c47f349a5960219f24b0c46b0055100623584010c0a4ea21d6c3ad26f5067e0cf8aaf1b91067e0cd819f1bb1) (ReplayFast.packedGroup 6 0x13c40828fba946350bc15449c58eee1dec79987d106ea0c624cdd20126e61a02497c3071f25239e0bd8b9c838303fc89981c11d51236e0468c7290cf12342e394c71ff61084a6791792161206e8b181dd23bd1c7e8a396708dd3149c21f94210fca20342b742a38072176c1518f988d3f1624a58423d847a07e418f4675803653922c0c3ed03b90bce136825304be2a3c7238e5b10ce3a9a12ac1dd170109162b885c2845f037c2b9881a83b3130c2f441898cda1d8c6df408d860e0e3c1d49551021e0d6404681892c7e188c37c8fed251d0626183808d06b22b6c08790d3050a0a1c4978c39075209141e8879103b2095469e8189210e00f411741899a7a0fb41ac83d127c6069c0dd810f0d2219a42c7921103c24e3437486ff10b23b3c179818904ce3a7a0c4c6750dfe216c3ba816f17aa16040c44675961252ec30e8e99090236320c4c189147216a451a4581a0ea2652179ce9d1d2e362c38f8481189509561d48359048a0f44497879103b23d4c08d41d9811a0d64183955115b6434c142892f04aa19f436181d9251e3f6c8e980c915bd0956334858f15bd09167a9892f18720ea412282f30236236c94692a904aa092c83490f285e724bc7a98245011a2b6c867908721e5091612282f3011a0d641c783072aa2434c142892f18720ea433a94371fba1a7c2c08adf04be34f234fd28d2142170a33ac3ed06b230e41d48ea304c20954306834511b64a32122c08d06b20c1c61c83a91ea6168c122824b0cea0d149c6928d20ea0d9e02e922e848b168c61c83a9048a0d9c306869f11b702341ac8adb11b50d9e18383a9187254149c685a3011a0d6456d892f1ea60d9c08d88db8b36076456c42458b460bcc0468359071e2b6c8698285125e0ea47a983d50e22076433e866915be34f408d41d98d921b0c2c6928e811b0234129808d06b20c1caa88c390752239a046c99b18720c1caa888db0e5247b41ac810f21a60a1449783a91ea60f444e292a9214209140ec8e3708ce11bc0468d3d06ce39147358bbd1b15266e1ac83a913360f444e2824d2551271646d87290e221c3c869867b060e0a1461c928d22b6162c2378ab103b238da4cdc359060e554461c83a90496239e33a834502724a342378fd891b70ea41c7835907aa30e41e983072aa2069c7ec846f0d3f4a3412992a8874f0b0c25d83a70e3a1a7a33ac3a9071e0c1c55d8ba28cc3412491f465b8cc240021d5c1b921d10dd614a83c286af1b4c927421b843628c21aac2730ce9086e60e8215182a086c3068bd90d161a3c604821f1545086e10a8c1506aa0e6c10d8be1020a0d5c1d5895f2376305c5a786db2cda3d7a1abc215182a086c1f681bd169e4fec1ab421b8436302410a8c150832084410d8c090832168410a8c1506ea1a841008d4b0a462fbc07c86df1ed50dd610d8c0911b6141cb6543558436302446d83552d960dd4283d2f31e8a53da1bac215182a0d540de96cb0436302436988db17c21574082899b2376257c5a78c6b24a6305c36d8d611ebe271417b8c55042e2b4a1aacc17043630242fc8215182a0d5420c908d289a13ac100864d17ee0dd45048b4e86eb4cbc43585ab17dd0d561aa8aa3042a305436d821b18121b4c5f0810506ae2d3c1f685551f6a2ffc42d88630b3e539c3d887d3172e4be418c435797c2041410d8c09042a30548dc864d12a2257c81390af184d0d5610d8c0911b60c9e2fc92530da60e4c5c9828320d634e458d8a6526ca4b8c84489ab149a1a947668b128437085460a81dd07da305c7da868d10b621645518c1b1d9e2f8410d8bff064e5ba47b086910b46557cb168bf70b562fbc1c98307155644ba193c215182a07743468aa3064a557a10dc215182a077460b83ed1f6a2164767868d1546557c10d8325873632b210dc215182a5ba47b086910b46169cb168bf6842b305c0a18c0906ea239c5ff83271336196c6068b97146208545838f4b01fe141c3e590d52abe2e4c76786b32bd62fda10aca31181a2e5c1aa865b0286302446d821b169e557cb2982ff06ae0e6460282150649303632d83550b424314283c1432ca50d56193899b11ce30f45ff43279462239c5ff81431812236c6068b0704320dbc5cb821b169e0c9c17f8be12abe594c29f835517de1814283421b91ce2ffc0e281431812305cad391490b4e1f2caaf868b17ee3b3c10d8bd8981b239c5ff8375028630246068be119ce44645cb81c518363efa606c8e717fe050c6048c17181a2d3c7a98b97222e557cb298bef060e3ab2606c8e717fe305c6068b972612071407c8da32162169c5fb4c0d8286302439396510d160e5c5528bd891cf239c39281430da241c4b2948e78286595232dc1432c510dd60a19653182e0dd45a7839f18450dd61cd814318125944656955e82871e6c0a143498e4e30320a1cb4f06920b640a18b97021e2c1c32d837511ce30363338ee491cf168c60b872517fe16a42d38bef17ee1bc4282853286eb305c1cf82f90cb634fc9da82310402199c13841438286266c333837486932d3c36883490e4e0e3c6068aa322be1a3c5ec85a109be2f844738bfe981b087c5a783490cb6462c65d8be70d4e0bb47374be78bf20a0c3508c1318e22f9a1a4c10f160e0be460b86e70c162e5c1cf8fff233e0ef410086910f9e1efc84a8f2d024a08c451183491bbe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18320e6cdfb00fe38140d48193024239440a780030092077c08c83c905fe0d320c9ce4b024239446bc80bf00c601fc702814f0006342c08791e3007e4fcc1388e5300a212ac0c98dcd02a636bc6538119023a00940738f23082637cc758819b05161cbc15a8e4f035647820c9c1211ca2000c0a791e327e601fc702810f039a36bc0c984132059064e03f8e05035204847288003029e478c72984ab1c9609c401f81931af202fc0f081df0b9e0ee426987fd0e720b941738e4905162cd203dc0bf099e01ea0e6c03f1e35064e0a780030876478c9f94173887a394a090c5311af102e625784ad1cba440472c407f8cb201fc0ab8dae80ff053c01d80e500b3043c08c4005821e0472001c173000639640678e0501a6395c2ea84ad16f602e40318193099a1fdc3fa87fb0e821e1400281cd00f6000401888211c76097c72582db00fd001602c8daf019e381400280a503022f6202cc0d31cae000c72c80cf1c0a17542568b7b017200bc0c282751ca201649e7807a80b300140698e57015211f424091831ca900162b88059024237cc0028d7903022e8a002c003000a15c409091f51be601640648e0502fe36bc07483011a5504860908173818e35e2090cbf7000a01641bf8e4f000639640d280d31cae02e40678e050baa04841dd8185039e36bc0a7803b1e3d01665d180d31cae000c72c84ad000a02e405285d5033205cc72780591b9a16cc2d8881f0f0e05540e545b3800614a472c4275890e4f3c7c54173800639640698e57018e35e409081cd07762fda090c0031cb206640698e570baa018c2568b7b01721dfc3c388190ffe16cc266871d090239743568e550cf20aec3a5807d80a2394a02cc0ef033254e41a18525028a16c40a7881f0f0e072a001c003019e381400280a5018e35e402c8181030a37cc6d780f3060205f401d90b9024101660018e5101a6395c0638d79000a195c0678e0516363e2c39f876700b254e41bf93e91b9a58cc6f9405981a6395c0638d79000639447c587450f0a034472580050cae033c7028b1b0d961b1c5bd80b9014a342c72783d100fa0eec02c8a1903923f0c63d8dcd024e283203ece4b1c0a393c1e88a128007031c6bc80d11c96001432b80cf1c0a2c6c5bd80d31cae02e405285d7119206040b98df31caa21e4254807d0706000400182751c91232652980c71af2001432b80cf1c0a2c6c0698e571ffa1e1c3ff88c915fe0f947298e550902404a464c0d31cae294c0678e05000a195c58d8ffd0f021d042eb80c71af2034472580b9208a01ec464848107ca395258dc197032a393ca9c8dcc95ff031c6bc80050d8e1b340518d0b006200bc71d8daf01d23d3a529c0cf1c0a195c00286cb0d8e0294685814f02aa3f0c6e64173830a05ca527ce5500d23522464c00501460a4c71d804b26c921e600286cb0d8e1b34685828f10f1195e32b8e528cb305546e646578cae39440638d790066034c72b84870a4a04bc3f087ef0e822c6a32bc0d31cae195c32c487985fa392232cc659000a1b1c3668539019e38140638d79007e149400286c70d9a2dec0698e5701460d0c07794011ca6056c6d78185005e413472a83e526c91dc608781208cb32e8c72781bb01a200fc1e880d11c960eec15a8197018e35e40318525000a2dec0698e57014a028c2eb8659029e055c0aa8daf1b9a3dd4729941900a20f74527465980c6294c464805910f1195e2558e528b0b195c2c086588a6341ec72943a5895239520c9c0d30912395a0b9caff1b5d001672980c71af2033c70283a501a6395c0518d0b173a394401f800508fa120472a83e50b0a52fca70869f0ae237cc0c081930ee20d6c0b98daf01b60384b248dcd0a621f9e0ad87e68ee31dc43ff94d0800b034c72b84ab019e38140638d79074a2dec05290130ff21fdc3f187ef0e82473c6d78b1b000a10c4292852b1b9a056cb214b1b818e35e40678e05239e36bc05c80a500f62c6c0c0857117b321946f94b9d819e38140638d7916f6034c72b84870066404c3fc87e30fb6522cb2089d51b9a143c8fb8dae963702e405291cf00f6469c58d4b978a4a52221d2c0d31cae39642e88e591ca6031c6bc8ba300c601440698e5716f60e945ec80d31cae12b40688e4b056a0ac47278e49172e1fdc3f78741173a39541f1848121de2c1a5cec0d31cae02e4053867917fe470c71d906505160e045ce807e97ff11f4243947307ca39425ecce5d17b22fde0688e4a97c315c48c14bd980c601440698e5716f60adc1d28ba3819e38125cec1811be52e5e5bd80d309a6395a5bdc0d3169f395c595c4431ca52c6e6d78aff1ca92c1e1c08df295ff06046f980e722252b4e90b8df295a30e0472449b5936a07144994abb99f21c6a558c3a907a52aae0de8a089473087c09149d987da21aa4c7c20112a50406080898f144e03fc57f43c58726087c51c8627083a566c64183c500bd26165bd95c089bf27644c243c5843e28e489384df24821b0c9cd821f078a3d6c920959b156128e6acd821f0cce28e45558397247e137c5529127010a41dc91793bb18c12ac69dd922e95571b4c838859b0726137c10f8aab12ca199c51c86190d96566c9178ad1027a04ec5954aab8da6564c1c986672b362a9463040f79dd203da51cc21f0da61894136839314712a8e9268b3c94731c6c24d82ac946b) (ReplayFast.packedGroup 6 0x1834073834c80630044728843f0142173c2558193017e13343fc91f70fc6522c6e640118062394c05c8e550962004472b94cd1af202842e7807f08a60bfc7848dcd1c0a14ac05d83a317de06047f6853b0b7a2f62018ce530172395425880111cae53346bc806300a2012405085cf00fe10ec2238e5b05fe3b54784826704da37340878e051c76392c295819500620a4c16f90451c9e06046f992330362219415890750b6e075e23e8d1e8173004472b800308a6531a008ce5300fe12ac22180b903ae1fd48fb800502ca3734702852b032a00420ebce530172075c00281651c0a404c23e805d28bd075e08795d88173394c22184ab0142173c00181d707ca140472a90511af202fc24084cd0ff202e43f18b9683af0f2405cc50f1ca6110c25584c90142173c03f81d717de15a422a870d081a104c404880b1cb61f7c3fc84d3291210dc7258e550c522a3c05c87892bee05942dc43c98a2e143c72984430956132405085cf00fe14942b4880910161f7c3fc94891caa56042da84c32962461423e8d79017e13321d2c47d09260e9426643a3832a507c29580110efd0dfe02e89ac869b043c8ff42e581ca043c695429f88fa08e624190491af10856a668d7880231f7c3ae8431002204aa085d1f71b990286085805d014200120cdd3d1025d064e001847d090e0b920acc2f92dce3d02085c0a102b23184001815b0216395c77094228217042c72884491e1238142eb8159014225446004159821639440ac80031dc2395c224821482b3396437e8f091c0a042c728807f0ba61ba4729410b8216012405087708217394c050807f004a007c01380eb01ca039c7958dcd1be611f40cd81590a4a37eca71875f0eca1d843a087ff0f0614ec29c85a30de22d1c63089cf02162c847848e052026395c24b8d79291e060405d93b5039105660508abf01ca3734729922f0a562fbc22386671cb5028672980a11cae000c0c9829f0bae17447028e59035a05640f04193847213f40508e570886064c0018dcd0a7614e42d186f91e1200ec02f8e05022a175c3588b0318062d241d182f91a7d0a7e0508e570886064c03f815b132508e60508e570886064c0018d0b17de149c29582391cb23734089810d22ee06dc8078e050bae23542e190b90b3213fc183817717f6172c60184c3098e39743498bfd1a9a2e4c56f4193853e394c0c981d78a5608e40ad8dcc8327394c0c98e510876028472b850f00fe04bc3f2880d0ad2175c2e88e051cb205940eb419388aa064a172d0b31af10a7e05081931ca64054292843b1cae143c00190b31af20a7c22a8e50853f04bc0198487053d064e02e819300fe394c4e482398a4e14ac72c967f1b99064e05084590826012472d843b1cae01fc29294b71ca612ac08781191786036c0738dcd1be6066c0c9844a83af06b4a7d419393c6193c4f540a1832613840eb8e51047239541f081930a1e000c21d80a1022a42cc6bc803309060fec3eb87df1786394cafd8dcc8143075c11c8e5505ca42e405042e5887639441f0850f0a4a40d424c8d790066120c1fd87d70fbe522472942398326000c11c40a180fe170c0504239897a139a0ebc45309c2064e729847d0a1e01fc11c8e0505ca3944a3690b9087e0f7c27e89b10326396426a85c5032206e40d981b7068a37cc6e680e10a5604ac3af87650fb2203c0eb42e585ca0bfe0ad8ed485cb123472a84b1092e35ec6bc82391c0a014423e850f1b9a14ac17284471cb60ac67028dcd032a02ec03f826704da38ec725803123860a4c3a1873f10ae1d846a482b129c6393c5838e4885cb14ac1f1807f136252247e88e590fca15c425f85c91e0a06cca718df2847308e42068f08847301fc728946d217213f43f98fd322ee39646f98dcd0a524f44a1041d787f207742b641939ca610fc5f7852b0a4e373472c81b7278102e64e38c85139502864e08e5880ff028472b814f1daa01fc70280b90bca064c291803b021e07320c9c10f029e04748168dae8173028472b814f1daa01fc70280b91b5e558c01d810f0326073608e811901d6146a0c9c10f0e221c640f18f0b023a1f0c79d40b980fe38140a98ee91b99028603f8e05029e000c05080b920923e9c2cf8f2505da078a05cc14f000601fc70280b9039a064c0ef41cd814201fc702814f035606a41a2918720923e9c4ba8b012b36043c40d811d1b5d064e05c80a100fe38140a780031a16075c090d1e11f4d02e67298051014201fc702814f000607840f18191034e06b40d583b91be6396472780651f4e40941458c471c95028603f8e05014206b472c81a71be602cc0e68dcd024239446bc814f000600fc02f810f0876054c2948e531b5e047420691f5230639542408bea814307346e68193024239446bc807f1c0a053c00182e502a636bc8f18f091cb610ec0508e4f05920f241db40a19ca614ac45080b9009a02fc03181a1014239648808e5d151e08e43f196268143394c05f80630ba202843c48e5509023b6a050ce5d151e0282172c14f000601fc702903f068907360e6814f00fe09d670281a9028e007c0a58003021e188c0ef41cd839a064c03f8e050352053ca138145004e006400182752b7a077a13ac1a9028a007c1e4884d220907360c981cd1b5e01fc70281a9029e000c6858fcd03be484c89787a723be0fb472d8261079a)) (q (ReplayFast.packedGroup 6 0xa3ea668e5684ef003472a80690006030c2eb8de90ffe06e61d2905081d701f4075812f887e394a075c0a11c9e03ac05d80c11af2392c1368e5b01e61f5c3ef95711ca503ce0068e5507c200146d78513006e0ffc1fd861308fa0a8471d40eb801a3954034819705860f840028daf0a2600dc3a787db053e0fea050c0051b5e03ac72885131cb2003472a807f0006028472e8ef7203635e403684832006037c6f940a1800a36bc0758e51006e39640dc8003014212fc8748e490376003472a82bd01e64074036806b1be6227c6bc88770906214a079c00d1caa39243398e510006392c079845704ce38ec13b87a10f2a1d4c25a40f39c920af40068e550ce6394472d8e532ae218ac98740eb9cb206e400180a1097e43a4724800d1caa394c1f180eb1cb62284223901b203a39748a28e4d151e4c3c86d40eb88a606e400184bf21d23924006826704da38ec72580eb1cba0b5c7d69017200d03ae0f6800d1caa00146d780030ce63e147f58d788143395c0068e55000a36bc72980eb1ca211fc050812e81d7395c0018e5900f635e4035901b1cba2cac729800d1caa0f8c0798e5b08aa03aa097c47f13a903ce86d87e30ff25342075ce571656086a04ec84b1a921e8a03dc0051b5e061403d402f8ae211ea006c00d1af200e40178e59000a36bc0018e530a4e022423e848f0926395c728812f2a5a2752017c0eb001a35e407980051b5e124c728848f1cae112424a802f1be6000c685809d02fe38140d691e103af017410d40f3801a35e40018f9081d700346bc8039001a35e400180888173037c0bf91cb1fdd024600c830f2112021a017c00d1af201c4001802f1cae024472c84c30b1206cc05b9185055e394422492170032009c0798089010e3bec833847d0516406c1648e5d1c9612bca4840a18fb61fe48094091812202760068d79005e395c0028daf00fe41242498e511b4a144c2248a2700ba24ca048c00d1af200bc72b85d1095a412423e84931ca2112404884cd03ae1fe2048c02f1cae00346bc845b2092124c7288449000a36bc01b847d1f4e1744256816f00fe024c04880c3018a38147258291053a3ddc6e68e491c7614a40f6894d09f62042017c00d1af2123c824400d800a36bc017800d1c0a02ec0c2828f00f6396404e8df30b12171c7288513290a37347b985cf23d902760068e05000a36bc0c2807b01721d64075400d800a394c04e8e510142395c221800c813b394c04e81091b9a00146d7843f056200347718e58821300146d7807f000606a40af805f003200fc0a38e51213a558204ece53000a36bc03f843b001a028422b8e511cb6144c04e8dcd02be042472c852728421f843f28757101a47342b68df307da509a084c5e11dd1027672983df000a36bc2898051005e018c03f800301ba14ac1588e59035a0b7c8c69207013a2a3ca128109002a48443af876505f639243ec880f03da0ffc3cb856c85bf144c01787e10fb2122c1fd42b1a8723c1ca10400d9ca600146d7807f1cae01ec05f81831be60a446e6800d05be39642e882b085bf16242618f00801b14ac255807f0006342c2e782b11cb240642f185dd055e00340d0871b06f6393a158c4ab0a5e3f2a148c1a7290a3be477480ed29de425a147c0051b5e01fc05d8199030a174c03d81cb01421e0c72881d78fc60746a108e528067396c45085cf051601ec03980051b5e01fc0018453007e3b54019829104e20b1417a83b903b63814a6281d1140a11f49b19069039f10847fd8fc4806701ec2298ed500661c340878e5b051607d400194c70cfa06f453e40339cb622842e7828b00f600146d7807f000613040e7825f1c960a3c72495af05a2395405b803303aa393c70283bb03ae07420e7c4c10b9e0a2c03980051b5e01fc001829104e23f3c81494d703aa0ee423e81d11c09066e0cd8e3b0526392c1368e5b088e394a0cdc21b08a601ea0c9c59d08410606226821a80f7395c2448e571ca612ac59580051b5e00bc03d41398996086a085c0051b5e4d0c3af8741090a473a075c0051b5e05fc06f807f1fee028472840b9800a36bc3b58fee81430f9401f845323a9022e0608fd68067000c037901b1cb200146d7807f10d2130470283cb018206646f9817f0ae6072c3b4835a806300146d7807f000621541dd82df1af2073c145808b149e1dfa002c0051ca5004636395a0800b004472880a10b9e01fc21f80050a1e167428d80eb0062373429594d910121f7c3ae852f2912538c72c8ad31ca900c605080050b3a004428d80eb2b9e143c72883df087e01fc8bb8e0513621f9c72c4005806235e400282e51b99001601980a10b3e0044728843f00fe14ac05c8bef09b6395c24e819b000a37cc0b280e7242e17a205cc52b024a000c0188d791efa004472880a100fe342c29d85b50b7a0e4c43285db1be6066c72b403180660044728843f0142173c03f80311cae136c8fb8dcd0a562fbc29d85b50b7a17844328e05030237ca019c10b017239542588003216635e40088e51090600cc1ef843f0142173c03f852b20223f443f087e50ae21f64782880d000a0ff4a71856f1be6077409c88648173000c8598d790062395c05085cf00fe47dc6e6852b017237b42f08e05030254046f941819a22550a05cc0111ca210fc05085cf00fe14ac80887e51e0a2034a71856f1be6) (ReplayFast.packedGroup 6 0x9d623e89f284734964395422f8dde0c8a10ac4130b3a555c02381cc820304044b4842f126907b653d8a6308ba290a0e8d42b0c41073e183898283971b8c8cf41c98bf618920dcd6612621066e38d86c1070905fe36b919a82e70e4c1569299010a09fc015414b8dea5284b4c412f821e2bca090d67128ed042e01f80cf00bd04268ef96ea81e742f41f540eb8b163b3206fd6210d3d036610f8be6817f01ec58f855d12d602ee2ac81d6814317e469c8217045654d4238802a812b1b4c2cd94e7060e30e486983a902f605e413f809526ee0d5c20489bc812b08ac042925880ff02340ee407b80f630ac03f8b3700f628e203fcab500f7028404a807f166e077403d8b3317e61034a0140a180f62ccc03f8b3703ba2fcca0183c71a89025603f8b3703ba01ec5998bf3280616846a2805d0399022e9578087256e2b3203fc41904222cfc6a593ff1652106437f808b167601fcb6a408b90b23b3c42d881309d62cbc2d584f5269a26fc2ba407f9172141a03ec4c92d4d01ee2e785491402405459440798dba24c431b406d94ba2cf201cc2e102d900de0d594fa80670e7c8cf4031ac06357a006c01f004a5a7a002c003292a25da001c0330062381477480051cae00e40188e05006606a4729800d1caa000c68585cf02be00dc6bc80bf090254ac21d8108806f4124090849b206d001601980311c0a01b42f085e51cb200dc0af80311c0a06a40068e55000a36bc03f800303be052c0a2942721263fb40778df3211e15cc49b4037806601e401b80311c0a01b40018033035201e40ef80050f4e17946d7909321ad01e60188e0502be00ca036c0311c0a3ba401940398a4a00c4702803302be00de01882748067394c6e6852b1ca6003472a83e3096237340198039087200dc3af87ef08c219bc03686290d4d01b6729800d1caa0f8c2588033006e1d7c3f784610ce2397201bc00d1caa394c6e6803300720f8c2588439000a36bc06e805100d201fc00191d929c654a472c8df31c9e01b480d8a8f1cb6099c71d8035006e11843f8873303da2b4201bc00300da406c0068036807300146d780dd001a39541f184b100fe000c3f087e50fde3c1423091d929c654a472c8df31c9e01b480d803787024512019c00d1caa11f401982391ca100ce6e680331cae11f472980311c0a000c01b8d7908a601e472c81a3007101e62f093ac807314ac22980051b5e003472a84b100a201fc00194250eca1d843f49489088e396c1368e4b09ca46042608e5c806f0a3c019c47d001a39540188e05090211fc6bc95bb1ca100c6001803100f635e401b8e51006611f48284033807200c472b8e530886003472a83e30fc600c472b80332c6d00e601880391cae1754061800d1caa1fe4268403780f200c403d8d790072395c2ea800d1caa12cc0cc80051b5e01fc1f0847f02e6043c01b83f1018613343fc87fb0fb61e141fd81cb020a40dc58140799ca610ec018807b1af200e472b85d50186003472a800307c601e472885272c6e1f8c3fc81b880f3003472a83e3007200c472b85d5018612cc23f84cd0ff200cc3f19636806301e440480051b5e00e40188e510a26174c03f808b025e15a203cc0311ca200e43ef81d08067149c01c4031806237340028daf007214a49a187610f0601f403f8079012a507c2e780330876003472a810b1af2125c2704079807200c46e68529000a36bc06e800d1caa12cc0cc806900fe01e43d5403180fa003472a8039096600146d785d3011600c41178df2806301b472980390ba600cc03e800d1caa12cc0cc806900fe000c02884471cb6099c1368e3b1c9603040188f791c9e0adc7f98e5c8117149c729403380fa00e40cc807f0ba600cc0e5807981760852019c7810e8253340028daf007201f42e98d7900f2473c23e8453007e00144428a2b0066073c1338667024628ca03ec0051b5e061410a4039801a395401c84b11ca500e601c8b4f01d6397401c808b0142393c0cb8e590376003472a8069000a000c03e8e511daa05b40db92111ca6392415d8051088e3c4c72d873904ce09b471d92051c9501f6097803981d639740508e4f1cb206ec0068e55000a36bc001808b00fa00e415a82bb1c96484412f81b3036e38ec6f9816d01be05fc06c826d1daa396c728861307c24fc41ff87dd0eb503660028daf1cb203ac72e80030142393c045807d00720aec90881b31be605fc0db8dcd00fe395c2eb83a31ca5022e72c84c7037600146d7807f1a16030c05d80c11cae35e4725806b059a09b40db8e5b04be05b4a6682a31c76189c8c38e51221e184c6a28513136d00e672c80eb1cba131c0508e4f032e003472a8069000a36bc001874d1e261d2c3a087390efe066c6bc806b0072022c0bf80871be60a2c0d980b705960b8c725408b832e003472a80690e9a1d043a5877f033635e43a787db00fe3de40458ffd0b9e392c72b80d904da114c72d80f31ca1066e0cb80051b5e01fc0c2807b00f2022c0e4828b1c960ee481440eb8142393c0cb800d1caa01a40028daf00fe1a4416182771af202ec0c280eb1ca601441f18f8f20b20bcc3bf808b1c9503ae13b8d79000a36bc0c280bb01d639440508e4f0586065c0068e5500d2394c02884470e9a396c3a08267033601e213bc0eb1ca209dc595828e84ef03ac72880a11c9e0b0c729805104ee))) (q (q (ReplayFast.packedGroup 6 0x17e42709159063a353c3b1847a8903211c12f912a88ff31ac8ae40458df213f4a78915d0c0a0e4c02290eb08fd0116875804488ff0bb489587a8808b012437c839309fa1b54893964906b20bb492c8081008a3dbc290447b935238d2024d15d21d617e417184fd0092011ca368f5908eb40d43888b30863b0c744a0444d821e0ffe08e851918f90dce7328e750776385a0ffc6f5003607fc356864a806f1e4401b8f6886cf33cc38d43498dea48320e6c52300760732170c077038100e61b98038828713f4a0081430a710a863458b80828703bc28480270032050c84e41db9d7e021a0a1d6a30c3234da01cc10f00720d2459b921900721c9c7728143021e199c59b4143821e1c9c384913b00721b0c3638ab513562f5a01cc727223a1c2401c814306ce0ffc0ed8ee50cd6086c6298667191a0fd42f982f90db20b843468c7f0d162b2479a8c2883b70d9c15087271dca19ac333821b03b615042a38c5f27862f4a1ffc3670e4e3b9488e8f5316e22d9c33583d58a82086a1b3c3d50e4e3b9438486c506ce432410d436788760d9a150c3d50e4e1c243628ee50cd60d9c3938ee50cd6199c1ea83110072447408e8db904360a8458783f50a9e314a1eac3d50e4e3b9433586670436076e393911d191a151c2a08cb903b6319a1eacf5307aa2ab4393911d07aa3d4c5b88b8b028617cc30583f11dca193438486d90d86450c335844d043608041ff8617104a20ac4eb9589170e1a44835444d889a431424d9258889b0bb439390cb072e3b9433587090d8a108478480cf0a3a586415643d585f2050c2f9860b07e200e43938ee50c9a1c2436c86c32286447434683170f6a1ebc414861704021cd433583d5072e0bb4862944324b24f74b0c43d5948a4cf45648ad909ea2b3a1e9c3d3299d0d9e136851f0a363c247b441438e4e44748a18ee5028619ac66084311921050e0a181db8b3a1b44a734143a28631b4393870922863b9488e8143236a3244b62854503b6279a0a1cc410d16324466886650a82050a0edc727223a076c38486c322863b948da859f15b20d5c13686fa807300e439387090d8e03e48479143167200e48a19515228600e46368039228629dc07c87270e121b1428f803922862f7c88e90b111b2170c80086c318821a1c66e8afd2c2e2b8c7d3930480731c9c88e803906ce1c2407c8ee50d8a314c800834904ce34ca01cc7271dca19ac1b380f90e121b141ea8039200210e662f84318a8e086a01cc7271dca199c1b3843101f21c9c88e87090d8a0d9c772866b0cce0f5421c851d2162147c38c85c3299e00e4774844d085e2964a37444d9d1e14a46ea4439886242c410d842f0b863a3c2a789c0886330843458c6687ab1c9c38486c701f2423c3628bdf07a90d9e1b3850f0e4e1c2436380f9211e0f5686b87271dca09b41c793b286cf1c9c38486c701f2423c1b383d50e4e4474594436786ce0f5608287271dca19ac10d855314d50d9e39387090d8e03e4847853f166500e63938f5300720f52079c651043503362188439019a55bcb7d808b92ba022a066c54d019a10c410d80f323fa23ac1b3916e81e71034079443192be017421c40cd88623b2a045c5a10a02033420c81132172022a218c10f087206f421880f9089a11d459d8c970a921b7c23d8f5f04020bdc1e2860d196e140485e893925cd11d63428475191a152462e4475887210c407c810f037a0f14100847b0d1211d223dc5490dbe3dac5994475adf62574564444d886203e408781bd0d2a2c94342844b078a080418c87b910c61bfc36f8bef0abe321a218c44d08ea4b846a28430889b11d41e2844d043e2b5223ac55f0a922fbc6a296fa889b351406684318d2a1a14218444b8436157c2184439ad0a213c8278439078a08040de86fd1f6a216c3d88c072aae03e418c843688735a5434295c90aa2325a21bc10f05f503ce9e58b0101e510c6994821a8823043c59944058cee1aaa1ffcb83085e2dc21fec4fd2afd0fee1fd892d128a07144a743fb8cc65a444f743f9936a25f21f5d62f01f90f962fc867f1de6163c51843e18cce29121efd275197d0f4e012801f2b6e2afa1e8d0b12b4a2d740be43a398160e8a1a3ca6706c20d1a1bcc10f06f10f3635983cb87da1bfa1e4cf3310ba4ba44c786fe839b073429143c7a8ee59ec8f54229873208a481843c5ab2a048a1d7d0930e223d921d2c6e127150a8ea9982a28747069c82b400d803200321bdc36318b50da6a99840486cf104c2fe435b811a32221abc59f1b510d463038962853f556c14f434daab63b4a191d55b23910bfe1af8bec85fb009465142fb817e2cf2179c6a308e907fe30181fe833b1c640ce42e58b222642171c5ff06a10b8627886b90a290b7e421909285931b847ff839f04020b22166c20101f20eba165c21f078a048a164c9530e750b0e1f68fb484c3583c1309160857b2dd4662839f17750aeeb308cac85630e4c1b441e18b0e0bf2064c2ed173247ac1cb8f531872434c56d83a906b209fc1e9879107a2496439480c9034e0ac40f094c306cd0ac606481a703c21a9cad28ca12b6e183427089a927423a82151c0a117cd03ce206901509b6430c07990f109fe3df47d789228543278c2ad8c66853f1684208429d94ee1944539410392ae2a1c0818ac28523194c10d428f83fa063a13bd08d0245) (ReplayFast.packedGroup 6 0x62e493814b0316232c1c98b7e831701940318489102e1df40c5818d037e03e41c9892700ca018c5bf848710f641b47a388ac89130194034905d0726121e49387250da21c6c5bf859d11bd120e03e8901124e1c94241883f102a1b44032806920ba23d42ce9070890b417447a4483a57a2484034806724b6265c48d44779116052c03e892700ca01a40318477120a234c83081c50ee6204479c84f109ea15e447b88fb0b464a0223dd07d120111de032806908ee41843b98f3920fa01f448044778296233a03ec07d12550e5634588cc80fb01f41ca88e90d160a8c48944758d162312231c2832112419c2c1839b114e1a021cacb9300fb01f449082238d0e23a203ec14b119e249c2cd839321da01f4286850b044501f6231807d124e166c1c990ed02960c3c0bd9437217643ac1ca407d88c6168c493859b072643b44458909124253e411181c50efa1a14411891300fa1762231c9270b360e4c87692d50b1a11a4111c92700c201a4033892129f21de4342883d1226496c5fc8222889b1674a3393cb17be53342e385eb0b0e2d8a20ac68f11dd1016448868f11790fa673b8e190776399a1c8c68f11d10dae3198d5c86cb018405b80c71aad0cf648b868b11dd0a6634588e08447462c48d41ed85c634e20e7c68b11d106a66199638833b56443338912829700e44934115821e22da056c28322a6277c775868080df01bc03880ad015e5532035c3932b9e45ac0358d4b08160454a9a813baa662fe45d6802a822b01ac02c8d4b06c901ae0748947225e573c00f84fd00d656c4246811508c6560208ad5cf01d201ac2468947225e13f4ac085bd10ca4caa035c05901d2251c8978115027616f4432839322d6140403595fc827703a4ae78497225e13f4ac0411581d20e4c2ce86d50942176c074894722d6573c00f83930a6a482c946811500de02ac0569020822b03a4280814081d304ec074801f1e1103a609d805901d205a41bc40e98276007c02c80e9264a4c9c1f48b271a7203f2074c14b0276412402c84fd2b9e03a485c819d022a088c3458a431742071461b4115a1720454ae780f9003e01640ee860d1406080418c87af1d9e06a42708b08835326046188c2d187e51645ac419d82b614ec29c91ed08ee1b1c844414b803e052c70d81718436110c70b414b803e138409d801f2ac6056c069939509c904ee84e90b1003e0164824912f029604ec00f909d299e42c40be8059072613f40ce8532827702cc9d591830a7604eca1380e903520de444f8da11c3638746b38de70eda38620a5d12f209201641c98525029606dc0d681b324f605b40748da11ace379c6e5815302e1052e00f90b109fa4274a678059072605f40a58539033b1b1c85d414ba16244bc02c8fa91e1e079400f909d299e05f49d684fd0a3a15fc82483932056052c212804b0c1a4b7436590ba82970fa433e80fd02c6227c0f68a33148629b42658e9481d30c740ee893a806f0e4c552801f20e60cf200fc0590daa405402e80370826105407496990296009400f80ef160a47f2074c19d00b203a40ee829881d303a460881ce86173ef415640e9861644bc0ce805d00b20de401b901509fa143c07485cf0876149407e93a10d4e159c40487df2b064cfc74d94891d2503a6897810f00ba00dc20a811901ce03a4844430b80b2073c0ee819d053300dc2099015164d073e0ce805d006e104c80a8b27279232e20cec05d00b213f437893b10e224ac201bc10f213a01740e780470232039401b8059206a3c840ce853a806f073c13195cf00ba0a6401b903485970c6417d429984be073e81a8711276240543069245164d05de357867c828300ac9b294fc80b3073c024c059222e050411c830700921be427e86d502ee457477e836b07224b5cae781e30532043c7988deb0a4242a412f90fd230e099cb5b824d014e02a406994ed251a2c24202889f000a28f214cc263028105de02c8219222e050411c830700921be427e86d522ba0e44798839309fa1484388829880b3050410e830700b2007c0bb40598596168418391172cd2448402c912e859708e4241429986b20bb45584141a22e05040e7c049202a08e48fe4141853205040e791c50c1a0b2a0a0c141089a0c1c14c84fd0daa437c01f8b90828311341c982990472073c024912702820a94242830722ba18f437c84fd0daa471487d91f304d637ea0a0c393224e1134183915d0c7a13f411c81cf053201240a0966921f612120a0c6f902820c2c1c0834e889b113427e829920011136183915d0472012437c839309fa1b5423d801d090d0a66226829882ef13f436a90eb02ed11362268239039e012485c8475090a16847dc447582820162165c04928b508e60e7839309fa087c23a841f22d60b2c8398521008208e2165c1cf00921c442d082cb28b511d61c9821f224e0c1c8ae85fb21d624f20e7c1cf08ea0c1c1c9915d0c36449c51241cfa22e073c84984fd201a043c8758118839f11d418380490df20e4c27e86d50e2216842cc8f650e0a524c8ae8f6d039e121e304836b00362d5a0e7c6f90c7a46c40068f7b039d12163068594890701248fe448180e2258223fc67f2bc21a0a23dd187244a017a024c307008b11fc0228049225e4574302860715ee1be41c984fd0daa427480090930e220a640a08481224e1834015841503c6)) (q (ReplayFast.packedGroup 6 0x4437092e90dfe19340ee88b30bf20a8ca24847280d322bc97488be80c3019403387b1030e02541dc801100c2276c0ee819c80cb01043d8801105860f2c76388ba80c701e40338775030e0184032806300d2032405081150d1622cc8368888822b0194031837481930dbc033406980d20194409905d0a1e01043d880110192241497482c3118501e60348065102641740338041030e02541dc801104460dbc48282c30195019e0c5810f00f2019c45288b70412244a033c07900ce021e346891280f3061c00885f904ee080408780670d1e0d34474406780821ec4008888f25d20c541e68890808304540c588130f62019403481cf0082019c03c820106320c5407c86b72152021c347857b11c1021e0328069010d01e6020822280cf01040e78011031601e409180670d1a1a2c44a407987e2004418887b1040207d4974807900ce104c202932f0722224c2a6889880f300443d883150d6a4ba4413868d0c2e0fb44484067913a1a3c4714041839e0044188818b0f62061c0318067008208049748079083610642068a95166a0f94ad883ed1afe09946be407983161ec40208201063203e49ef83150d6e01842d081cf0a4242a428196cd02ed01060c585a1030e073c3d8807908361a849a3804108da05de409806500d205da020c5a10f62106c9a3881300ca01a45508041215205de1cc868d010f15ec44d40798316140403087b10316004419e85a1039e204c3ba8827030e19bc032806900c60a1435a86b705f201e41438ec9010e471ca0e83e507e210341f68d3502ee027c18986171aea354c47e8679070215f46bb83a71ae505de2d08061030e01e4143941d238e3b24032806902ee124c6cd83131be1021e03c8fa700c2061c143802b01ce55b436a80950772004437e806500c62d8c6ac86790cf60de46b29693281e246c1a0836b1aa901e617c86b50022061c030834f06ca021c6ab80e70f3a00ac13b807907c90d960c3806100ca01a40338df50d06039c3ce4087830e018423384930d420f9403c802b01ce021c7b380a706c90f961f48010869f0be435a85a1002201848e3834f07ca124ca0e807907d3077446243e580d2019c71e83131b650d3e03180671ae20c4c04f407980220fb40c38061004a335c3038c81100a08c448d869100f10a160c587b1030e018418b80f9238e0a14764835100220774489428583161ec418b825981f240020bbc061030e0a1c015849307d20a1436a8095002201a48be838101da479c8f483e507da2c4c0bb86c3069e09647388eab077638ca0bbc0a902ee061a1f4c09500ca01a46fb917d070247a41f443e5812a0ee400886fd00c207741bc88892d1e4184483433d8d9a0bdc18b80f927be43ec9b241cf812a062c43187d30f62061c0308283039e18042f8818707262e4c2d0809500220a0c1dc806900ce080418c831501f20bdc844906706360e6c1df83bd05b2583cad2928d0a42124c3408e611b9e02b4348835f02a2358444141cf830e1ec40c58011053e21647678061039e18341009317062a0bdc844906702f60e6cb2c86912dd20cf20e7c011039e080430641cf830e1ec40c5829f10260c5435b81cf07330194034857b11f90a7e5f3820106320c5407c82f7053e0e5615192c286eb22b4836888686df2e4c0c3418b91ea043c032877500c6062c45b42238c1a00420c3c1870d0a24820c3c921002202541dc80fd044620ec42e818686bb004489c8d4b11ba156447b4223802202541dc80fd0446246c37b806500d2244c49585f70586216c409830721ba0d74480905d215623d4aff88f886bb0044282969b11f2150c47a422380d2019c92d892a812b004404a82231226061c0ee422380220254111890106ba3ed4495435d821e22dc008806500d20fb44a98211118e080410f88a525d21a3c3d788e91e7210642424299821e22ca111c011119e088c0ee8061071e244c3698a690532242448d854924ae197c2fb88f90426089430f8555170a102c47a42998022088c46386e1119e077448986d3071e025453489090ac61bfc440855505225ae447a4223812a00440c3c2c3125502564678095030d067646292e91165061e008891300fe4af204ac10f10b6204c3d88775012a00440328063116e061c463418ba0da222a0c3d2e91e82080407c8123238e222c83688f4812b023445b89210d12229404a820111160194031906d063223d407c829f044502561c7801100c201940348123121a2424495809508f5032603280690191052e141832707c90326457905d116101f602c835c806f087c06440118296233c01b8011114900de08788b7006e2424493868d00fa1e6c489407d918e222c830877b0fa21ddc79981c506ea4ba201bc927006e1a340ce8880806f0454445892700ca018c0df80ff0d1a061c3bb8f332266231c7818912802301f4493814b00ca01a403184770316241444688d3121e00dc47b905d09e2205c408877d037e41b40c68883117603e41cc836f0022433201bc92708ee062c4878725111a01f4482806500d2018c2ce803711f613d42bd8811102e06ec3be818d01f211320c5c4771212249c24195cd00fa062c47e839300fa249c5bf82988317249c392888b0da20194034806303160e5434583930e361674478905d09e2205c408877d037e41b40c6887d134e22da1cac14b0729) (q (ReplayFast.packedGroup 6 0x1aec38b870f0d7e2aec80f84570bde14e4631415d84a2057414643058daa1b5c0b4811c851b1b5435d86d10d7e14cc1bf425182ba1b544a8415d8e2a1c3c2f541038206057402e86d10daa2d2a0aec10302ba3474690819b8886086a0aec0d32459040e081821b02ba34842218d1c8207057469080451a2e1a4438a87170e1e1b4436a86d70336348c22a8d1d0bde586c2f38d1b019e094490885a31a260c144f5907b19d632f413383671a0e0a941468102860b1aec36a86bf203e27347ef84110a71066e0ae88a10e2a1c5c38785ef2c36179c06792112036066a16ac71f2a25057635e86bb0da21304182845709b6348c68e815d0006191c3178cdf1a3e544a0aec30508ae348c45084db09821b4436a82d509b2057468f8bc4860b130406980451a2e1b4c368821b09ca11ec133866d1a0e347412d86290006268c21f830488f7086c69184471a391126224821a88ef150432044758a4a2f12226c0451a3234241468d14882b059c65e43cb9a1a55aa162ccf70c5e33ba12ec6d10daa2f12022c253058a193402286d30d7a1aec368825c860b346c24b8cea858b09b42264291888e086a12ec6470ec5011602e804484a3057c0b28cfd1a3a14ac03340458daa1b5c08e80450e2a1c5c387825104d60d9a128c6d50dae435a022c26900ba348c02286bd0d76094c0018d1d0c5e191c36886d51372337a022c0450d7a1aec129826d0c8d057638a870f2a424a2a022c26d0da61b441488dd9089a0a440ae82690da2337c3608717008a000c3178d1c82bb1b440ae86d50d7e53cc5a5415daa1e1b4c36886bf02ba1d8c128825d28260b1417782e916290b1636986d10ec61c5c18282c526390c1638a870f1dba0c1212ec5250da21b5436b8379023a019a128c6d10da65a5c0aec5250e2a1c5c3878d2304ba094468781eb0796053c1af951b21ca19046928abb046a057468043cb8a4a1c5438b870f05d6190455d42eb8daa1b5c08e429185220f2c23a86d50da21b5c175885b05f61054636447585221b4c66843cb8da60fb40ee8cd085231af423a942f0bda543c23b829107da3b1468686d30daa0fb435e942f0e2a1c3c35790cf016645cc1e544778d7a11d4a1785ed08ee5204698956904a2348a23bc6bd08ea1aec35f89a50a6511d60de844d84d2348a20acc1b14ed10468fb806684bb342412e8d22880b4c6495f923c87d30e7c17c8317142a1eba1f2c30700150b3650482cd23750f5e131826f0c41088655c868f04410c0e1128302879b0c34b1543cb83ba1bf4573855519710f06560868d18cd07fe2ac81fe874f0c9c1ca43998f5e4ba21c8c10f017d0dd636186c723d60a0c52696171d0508864b3822086df3c5481342a185422d621b5c68914f10d96540854315050a1634d828485cb4b5417242eb801a0baa1aec3931b0e542471b81e515da0ed41c3434f8bf254d41419005273242d214cd29b242a12ec1cf82f90fa61ee439e83bd077e4ba479680c103320a621a0c6672b210cf620581c88607263409142b99e8a085c15c42478b3e476a006c3ed1f6a00349fe83ca801b003402c83ed1f6a2bac12383ed1f6a43da123c00d1a96003402c83ed1f6a26641f68fb52db107fe2af8c5e801b0f2c36e83ed1f6a33841f68fb5001a3d8c4cf400da7b20fb41ae834f1f6a0d0419e800d03fe091cae98302848f0cf40068393224e0f2c36c945323e24bd20ffc393224e0f2c36c813d253a56fca5085bd06ca00ac12395ed03fd0d96ae9860c8607157418189e4801b0d741f68fb5067a34b400687a9228e24621aec99706790d3e1f68fb518ed0d061f68fb51ec60eb219ec3cb0dba0fb47da8ce1067a0fb47da85ff18ee156497a8c16867b0fb47da935a813b1af43698f8c8013002404e40158012005218fc0090ea10c4e00484b8858f0024ad942c380121cda151c00909ed0a7e0048b50853300248d4428580121e7a11bc00922fd088e00487aa8413002439841f980121d520fac0090e9d073e0048f12833b0024399418b80123e8a0c3c0090e5d05de2638d3a8257163c35386690982531c8254115a91a54ec25f8d1e81ab092476281f923dd03264268d3a81431a2c51b409b994a02662aa8c58812f043c5864095820a429a043cacf00fb1a3465440798d0a32ba034c21f0761019e3208cf280cb1c3c38b83d71f81018e06a8fce80c3043c03e4045858e3b1418f40418ab6086a008c28311ce4222005d06705060e6c1e094ac8013011400580110082216c00483cb0dba246c36f82c311f60d7420a4045810e002e008804110b6002416188a90022010442d800907961b7448d86df0586061c47d805911ee156448a88dc8013231c020886f10b61f343de8187002202541dc86fd0012026c04b86e10dfe24ac1cf929b242a1a442d1800b0c5218b4022921d0666084484394790a523b140018379029e04ac3b2881f229206ec2e985b1082215c42e385e88017010404a87cd0f7a061c337800b0012026c04b80990d3a21143b08fa5046e0ccc294898902550116008804110b61b8437f87bd25a618b490e82988083043c0338041030e0044030820100f2018c16183cb060e23dc36f804511f5018e030820100ce00443068187012a0ee4065406180c2018c0c380670f62019403480a1115622f414f847481431ec4031806500d201840c380670082) (ReplayFast.packedGroup 6 0x1f404b80a11b2e18341008215039e297c59693010019028603e855d18b1025e03e809b0436043c0a7800b0142025c6cb855d162d025e04b80a18136086c087814f0016063c0fc8d97014107e603e818f0aba291a0c7c07d03ba026c006885b0f62086c087814f0016157407f8319040218346cb8c5882c7199437994988137159403ec07d196102668f583930506032c9638e82812b3e0c0c7407d94c2026c005816327ee32cc99d8b7280f303040c3400b994a043c5978cb300fa02645308079012a002c3338bb705f207141cf87b3040241a4657400b9952026404d807d05f229840058095038a0e7c3d9868d195e3eac10080cb159d026e04a8bb68133298403e810f165e02545db8099073e32ca04cc1c5077e1a1434387cd195230bc3d8913328e2274c4ad8c5880fb002c5b9407980f2025400580fd196101e604a800b16e632c465289030026155406c856318b22b3c4e983ef0715002e0058acf00fa01e404c8cb106c2199ca5b407980162b3c6528099196231fc21880790d1a3b04654407993a632942a58c7e80170264658830706c2002c75c8c1919524a348448078801702646588361012a2edc6528a61038a32cc1838cab001632bc35386931c42078c02b835c801732cc65586e3072602545db8ca514c20c1c656828300160ecc1da899b204249944ca40998136021c02280950dfa1cac04d90711f5632942d080988137329437e809b22aa0c1c1d380950e560e4c2aa8caf18b22a949a9409b813632949ab85f9265e152463f4095812a02340fc935684070114ac941f9812a32646528095011a07e41018cae83f307e42e789948407025401c8cb1001a21647678cb326162b6c65541f9812a1be41ac928e812b00e404a8cb1039f07746544095807232c40b180950c1a08045b98a090c9a06f4a3d8ba6812b058c5b98a61012a084420c840f18b205ae2ac821a812b0be4166809518b1058e0878b2e82bb1b94294872282132ddc51d406d8c1a080400688591d9e216c40987b100da2b844608403082e1adc27a8b0a80db0e4c656828308e60ed41d980272041019e3038025050e0c341e68c71258100ce303802500362012009c32f03ba2f1c19781dd19b60cbc07e866f0dc20e7c03680130dfe3b44435906f10b2218c25d81990f761f4c1de82b701820422009c32f03ba043c03393eb0f9e1efc3e687b10f961b840198691234201b41cf80fd0dfa29cc4888cd105f651dc17c933b1ffe03ec90e83a515ba285410382030582068c00980148213040c34e40678212193419781dd021e01b41cf80fd0cde1b8437e891119a20bec56e85ff05f20b6c16e8067046205743488be3191a153450a8a230731057608786fd05f60a547a1410985b2043c036832f01fa077437e8cd1078e0bea081c7c9103a07e411b804f066501b6314839f0dc21bf4087810300664fac3e7885d0f7e3ed4316921d00d9040e087839f0dc2040c10d86531da221ac837869b0d320664060832f03ba1bf448882fb030e0a545044103821e0cbc0ee86fd14e60bec99d805d13c5019e1f38f491a7e12ec34e8199103a073a032c0c10332061a022c06500ba1b5436b811d00ca017436886d508ea0194081843b008a1c5438b870f0c82019c67d8cf504c6095c1378ced19de55d455d410380ca115402293030e2a1aec38b870f0da21b5435f805d0212149429c864123ee33ec67b8abb2a26040a084c06500ba0972032c0450da61aec36886d50d7e04240ae806502d600fc76a8421084e058c81e93030a72095c06683cb19bd05ae08480450da61af435d86d100ca09440b5876284a3349c10d416b84ae190a0aec04504361b4c368806526061d8c69484431a5d042610d8d1d088e019469141038c56337a032c0450d761b44032409d8c563242032c25b013901160818263008a019436886d50dae05ac8ef4045820609bc36a86d702d60474022871702120ab403286d102ba2ba2084c6d100ca05ac4f586d304a209d408482eb19da184c66c41098212040c38a87170e1e1b5436b8abb082a47dc68281551a01094608481030e2a1aec38b870f0da21b5436b8ed504a22aec20a811f23ee52849f242758212040c36a86d719ea10548fb8d0302aa33fa128c10304ae042403287150d7a1aec38786d10daa1b5c76a86471696337c2f78415058905ae02e810982061c5438b870f043604240b4826f02d62aec2238cf682d70194a918477043505760228ced19e20a4c04f410980ca040c02287170da21b5436b8263230e0ab48ef8305021233b45de8cf080cb0574081806502d61aec36886d50d7e14cc5e2415d820601940b580cf0d22168c0d6815d203e0b540de415d808a1c5c081806504c6033c0d69211054a05ac36a86d313ca16040ae826f089905764ac855d1589019636a86910dae05742d1825100ca407c4b6805d04e9019613a815d0206011445083ed00b6406c02e806484eb094410d854d0c81094608187150e2e1c3c128821b04ea05a42ac828d04de2aea146c6d30daa549a13ac045230e098c13a830519e2027c676825719de0acc7c1425182ba168c36a81030d221c5438b870f060a0174128828d1576407c22b85ef07590a360db864d114206f41f6951300b62aa4a6a425180ba1b4c36a86bf04a2544c2c0913118a10946081830502ba168c36a86910e2a))))) (q (q (q (ReplayFast.packedGroup 6 0x26418d817d08ce0bcc1af8abf0d0219b4260931283a701ec037806104620774305951d0b3e074c183837503e602620e9c07b2a3a018403784d70131018603d806f03f2077430581d300c254720e9c07b072e0bb4152827d24b2077464183590dfa01bc1dc866f04620fb430581d3016e129c23382f30cda391c74c8e6d03ba0fb437e82310c1619b423e807b0516185474494cd1d3e3a4406283e305ce1e94230423180ba08c214ecd4718dd08c614e80f703ba003442d83910c9208043d8951d0b3e218c3e9807b062e1ad435b82f70d661a1430a940518de08c45538ba8853b03dc1c8831121ad08b62d0933282130ba413e82a50c021ea203dc6850d1a01ec03f8ae481fb16340054095a3ea002a03dc60b00f603f403d860b021226bc34581dd001a218c3e9885b0eea1a3454889f7129e0efc1e182b5021e2ccc07f80950c91061e2d682b7030d07ce23382ba82130774183807b0c16042437c829d225e45acae790eb023207cc856822d26790a7603d832a8213043c346829d03ba003442d87b100f6182c5eb83090c1a080418c868b129203fc084430981ee2a6214ec68d021e2f4c0ee800d10b627e460d836480f70c245e981dd279a01ec306814180de0d44adb407b8d1a0a74087820103ba003442d83ed0646050403d4323abf203dc5f2429d821e0774100800d10b60c243468a8113ea0a74324430983ba003442d88030f620e446a3968284431bf4110430596c2086a0ebc1ff03ad0bae39581cc859b0fcc10d42b991ae0a0c34082f10ca90a3e27a92ff067621bc0b788131876277a11cc1bf01fe0a3a0fec1fd138a4a0a114c16318ce01646468229043608e42a38cb8847301641c991fd16fe033466c422981ee47f20b1c2cd060e08e415c843b02c6317c4cb8c6d0bea08a463a81bd001a1b7442d886110b231dc3f58839105e3b3c76885490c6a46b41cd86871fa20d54b1242298472265c0b18c5f04523d4c5d48ec10d4e1fac175416382c6265c11c8c6d060e31d40de800d10b631dc3f588391da20e6caf296252b5a09cc16dc45b24b50ae616682390726086c087803717520ae44cb82db18ea06f4006885b18ee1fac3ba8ed10a9a0e6c6298a51232224bc0b789bb21ae288216dcb7f22d10ae611c80370572265c62f8ba9021e1a9c3f582db05d726ec0e382d485b70d8c9388b191d250b5608e90d71b550ae662f839318ea00344cb885918ee1fac39595e51d9e46b483c800a8473087c94982d522aa08e415c827f1e8a0cf43cd82db04da094c13496630c4d0b56949839305aa0ab216dc21b1db22594b46835f1936337c4d484e1227d0b568c3896520910b366698c6f059a09fe13f9446859b45547a294f7057208e41c982cd19aa536c66e8c97043610bc62184e118ae0d8474642cd8472033467242b9a2aa0c1c15c90dc853b2a140828ac083c30a7410d41938e4a59e40c9942c808b01140f042c5808a2c4a15dc04527890a660228748851b011462a4131808a04c2142c04524d109de022900a84eb0114838425d808a3c320fdc04503f5093e02290de83e701147b641cd808a1c6a09bc0450d9d04ce376833881fb158c5d740f7821e01742d0840d039902be8aa8cad05060aec80d83da81470c1c1ca40238146008c56340a3804603ec12f803d021e07cc05180af2a6617e4764821f07de099c1eb836f2892534cab680fd0bf254cc01e90b10a3a11fc3c88f6926ca0e0407b40fd814607cc057953301f6099ca24956d043e043c2fc836f29a63e9c02b83d7007a3b24011821b0abe153409981e502da04dc076889f14a902be07d81f3043e099c191916e814703ec10981f2804703ec0f9821303e603ec01e824f00465a3c55b80a3015e54cc272953b01f9008e01480231e4d093e07d859d21fa469406985ef03e603ec2ce90fd046203f42fc8017007a084c76480d3230e043c127943f06de4fd405496cd0e2624749b58afd01ce492cb3e424fa05e093a128c21f01f7086c0f9895304a217e413b86fd021e0bec12e93fb0dfe21643dd88630fa63b3c42d87b10d42048c8dd902d21ae15342ac81ff12be294463b859f215e03ec13a8c6d051a2ea494d82c9212a452434c8284851b27c43ea85c7134909d60228c770c520a64a738ba884bb15645b3425183e60f1407e81f30246086c0b581ff048e4e0210ac59b001507ce0ee81f300262e020f9c21b03e607fc10a82378b3e08c602294e683e7011410a81f30b42539a0f9c1f30436085e2af8a48842b29140f9c1dd03e632e42af821a83f31ca410141f398220774b60821a839f03b429d418f9d22149c75140a185f20e7c3d9409b8ac2086a043c39f0f5e1ec476787cd242a2da41df407d86ee25d2005c07d010e002c0508341031d01f603e800b01361c94658409b80fa32c4005820301363eaa0c7c07d1961026e00583410141025e1fa821a80fb01f44e980970176316204bc10f0016026c0ee800d07da216c04b860d04022c340a0c7b1104e192418a80f90d6a07cc9e54097812e028448195b6814301f44e9409780fa274c04d81dd061200843058097010d026e04d80a12b2e0284005807d0c1a08ac10b89031e4e274a050cba700fa256c4e9409b810e073c03e89d111fe3eacadb8309012f56dc012801b0a0224e413f8141149a35141e8407d8016043c0a7809b0436) (ReplayFast.packedGroup 6 0x345c4406d801a31d2034c00d0046091c92a4049801a339201bc00d26a9008e006945a8027003492a401188120722006c01101f601243478a4100221834112821304020124011800d10b23b3c42d88130f62004c05d806906320c5401b80f90d6e1a3c858800b17aa23948b78f270bf2105c61a40698026311201bc60d040201240088023001a216c3d8831901fe045a011c03701760fac0114049817601a401180bb00220d343068267002602ec008916f0bf24cbc034804909c2086c54b83ed0dfa3a7c1af811080d301a40084049801a216c3d88013002202ec08780490c1a225c61582010426089418c8f2712aa03fc4fc404981760d34008c01300222b74024806d00264cf405d8187006e0c841c8800d10b61dd40088a73047205045d7406d821e02fc05d804901ee086c009821700da080406686c5017601240c3800d10b61ec418c80f9225e1684009820501fe4cf45d7806f06ae0d7cadb865b22060a1c0338bb9174a1c4c6b481b8819b02ec1008049030e003442d87b104b20c62036c201017601240c3800d10b61ec418c80f9021e004c07b91291e2e22d437c80cc80932914009c1630176166409b816b0c0a00dc024860d043e04d405d86fd01d2004c087806d04a905ae00580370092183410f8011026a04dc141839301761bf40748013043a29941cd96dd2a5e15249318c8e82c704d41c980370dfa0baa09ac137026a0124306821d041e02ec087859d00de2d149c48edf1e3e039c8444137809257443064135872602ec0119549060e086c01b80490dfa183410f80e9043a083c0088135019a10a42258edf16a65a3a09ac0bb0092183410f821b0b3a157ca974049817603dc0c38049026e087c09a80bb030e04dc10791552b6d04de05d81370b4209d209bc0bb030e03ec07b80490436004421480bb030e554c07b80492b6e31a4066413584360044214412389fe002a07dc34d017502361838136806f03ec1c780bb021e048c011954906b200dc04683a921a630e4183835b21163cbc76c834504260a6c09a928d29a6287c854412381f601a605d80f700d258bc8b740fb81f602ec60880fb002202ec0918023003e090c05d81870c1a08741078023003e0bb41c78371019a583c8958bdd1d923da4650412381f602ec2878011011a08a207dc0fb011a4cf207dc0bb030e291205dc0fb024602ec00896a0824701a40b58122817702ec091c0fb0246074c10f801117ce058a091c01118cd028605085d3276903ee1c886fd03e6048c108832f01f6080411081d7153628240ee81bc83af048c1108c5f03e6084419780fb04020e4450481ff0ac606f410d963103ae1a3c4d041d78246075a110c211072207cc19780fb04022aac0f98559043658c402e81230dfa183c34794aa8423088410883ed1512048c0de81f30dfa1a3c5aa9631168d08860f9821102460fb40de86fd0aaa2d1c54596312d5908461278221001a216c113820104a21ec41088390844f089c128422183e6093c091827d06d258c4110427d82d6094609181f327020d4cb188950849f2d9c0f980fb0402048c1c88a11020a155418c8f5d16f90576b18834a824707cc0ae81230aba156410d963100ba2d92118c4bb056e068c03c415d82ba06f47da885b0f62048c1c882310402084618c8105042108c6091822783e60ec40b5421186d627e20aed35b03e6048c2ac821b2c622f52091cc7702462ea411b835282474e040f9815d0246086c0f981ddac620d4a091c1f30bf20c0ca99854d16ce077410081230d423abc1a8828d18a50776006885b0f6207cc2fc83032a660e4418a82f718a60774146415d8bf20c0ca9983910db60cbc16483c9073e1f3c43883bf253648540dd819901821a4415b85a30976421c2f480fb0402084c4368a0902ba0554111864d0422036c94b914b0b8e0b94248842281f70ec407d41f383e60f02105c59f039908160088a7283e7156410d805d0aba2eba0eec287288d074e03482508313116c24f418781ee008a03fd4b300150046345801080f7093c1624061a152002a008c06100221a145cf807f18850046008806118950046030860b23fa0ee42c08061030e182c37e807b01d20a0c0ee8307195a42241cd89d91da21a44b08906b0d021b240c480110016498c9df4011860e455400893170c1906262ce8fe4830f07743458189030e074c36d807b001a2164767885b102601841838cad050642241cd816f1ac2276434885a32c221a0422d905d0016118c0bd860d196a089c55a8c1b1481074e0308b6e8313018430591fc830f09e4030c18700c20e440ee800d10b6200c3d8860b0d0a0a7491c418780f607740308059019905f655092bb094902662d0945728390186118821b03ba0fb4006885b072201841008a2d07ea0fc432480f910c61f4c03d828b07260c1c03f8b9305064224656800b06360e6c76691dd175231dc1df83bd1ac227642d780c111e6061a030c23107220774006885b07da01ec37e806101320c1c5c9916119160214041805f00a60d7c0a78c690b42143c197860b27be05f47e2802b1d92507406d81351fc20b141f8866d145a015c7488ddb041608149138e1f0312014423e9003109236343af849304120f8c74c417d8b42551489086c917bd02660e9807b00de0184118821b03ba0fb430586fd07260c1c5c982832112)) (q (ReplayFast.packedGroup 6 0x13242d0813b2aaa0e4c03b800d065204348494113828601dc10b80e980ee050c074839300d62b2a086c1132dd9037e06f814300ee003400f84fd01aa16840868329201a0f4c24686850306012426b806f05c65bb43418c4d0dea07ea086c05902c2050c1bc807701aa16840c2814300ee003400f912f2b9e45ac1ba8f1f0cda1a1408641858e5609d410b418386521684849814300ee003400f91212dda04ec1c9811382260a6a0b0c0d509fa51b406f80d5092e01dc0a19259042d044e89382812c0a0aac249868281bf037c03b80d50b42050c849800d0d0a0124aaa96ed02d23a7c12d8cd681bf043c0a1805904b2044c11b813b05f6496403980de8277050c03b82168227050c12c810f003e01641bc8255225e45ac08c80e505dd043657b804881ab01dc0a1821c811f069ca6e4077803e050c06a912f214613841108077011e424c84e82d3083e102c08990690c420434024833927763af483b845d0371044e06a90a3043e07ca086c08f00ee18849dd96b4811f01dc0a1801f01aa44bc851822109c201640478379230e098c134923f0c4e29c4067810d013e36b46da8da70526090a086c01f0286016404783790432075a047c01f0286035489790a304421384a1481d71b7901de06a909301aa01dc30e909c80ef01dc06a90a3028604da03bc113021a023c0a1801f01aa043c851912f00b202ec17d807724b2045a03bc11100ee0b8412c83710451044e0a18134811f035484e814301aa428c047836d004504360a180d5214604d4824810d022601640a180d5225e007c851822109c209546c48dbd030a386c02b9226822709ac5da814301aa428c08d410d81aa050c897801f2146088427082d317d254240868161035a14ea086cd891bf2060c6de40d59a96050c08d821f1a96035206fc0bb0222070409a40d581aa04ecadf40d582860ebc06a806b023503560a1813b075e016400f84e10442095416f9035081604340898023136646c402c9533005614ec4d283c719ae0a1c06f830501aa0e3212ac37903c6095470d43af82860d3e330811a867b026c088431b89c20884177cdd702aa3c2470d413b81ca0b7c02c84fd02760e4c19e82ef0832259435094271eea40ac7b380b3086a128a177c13b072607ca09dc14305de106420f80e508160c6c09d80228637050c177841902350bbe81a82df85be043c5e142df85be16840f942dfa362146492341f1804a0c3479481f10636537200fc01f01ee07ce08d814383e60ebc1bb81f321261c449d8814283e71bc402c81f307f906b60d6834e83e713f43788b4c82870b7c378814300b307cc3cd80591a9607ca02cc059023507ce08782ef0e222cc417785a103e50bbe8499035222e0ffa0f9c05903e508a611084e11b11022e0a0860b01fe19bc2878135045202ec99d82590116008a152c6a105560a941779050878f00ac1438a7f0d061314b1a431d863a179a1e2d6352a990ec61c4828300250ad60889477056a03fa11ec23d04b908de11b83b08787286c10b43b187620f0601c806903f2036410e43b980921cb413e43b18072046a1d4cee30b3a148c76a85ee865b362473482931c8508463268211065a1bbc9dc8ed48423084420c832d132e046a108c00d114208440098217091a125cb2243a582223b0c0b1437d85a603f2196c32d06fa0e941c58762873300e457a432d80720df422984e10b4258241d2832d065e19341d883a7073250d40788b6d07510ec61be83a508a60eb4196839f25490eb65e580f3178d0ea664880f319190e9e9fa884d09d10cb61be9547074a0cb45c043a58826285a196d547074a03cc07b832c874b551c5c14399aafa0b7c37883fc8723048c169851c86fb114c1be438b81ee0872150c32d05410df61be864d0e1a04a4b1c43819b46021c2d58f4116510dfe2f080d72c8e02521bec7631daa107c450864d26423c9a1baced51d3e066c74841bd837a03342d280fa80171c641be800a86df10ec2c2421b889e086a1b5c42b04350da6216821a86cf10f410d4365888a086a1b1c44104350d6e21f821a86b3153c10d4357885e086a1aac55304350d4e2b885cc869f15c42e443398ae211e2005c59300150cce232800a865711b4005432788de002a0bcc17900150c8e238800a864311a4005431d8b6e002a184c5bf00150c162e0800a82f705ec00543038a1a002a169c599001508f62cb800a81ab0b4c06a41f783ee08f217bd53307dd04868a38120802b013400a423d847e08f2179c39315d90bae1c986a485d355444d542e7aa660c9a046c5f70dee0232172c1d30d4e19b43b18eba8593116418242bb8dd628d204cd2e506d901c61c9806700e20214249802b0132039c04842b58d220a3a14ed533069d0a6e342804884fb1a1400641738f523a0c0b9400d801a336212cc00d13d50956006831c84a30034551424f801a337a123c00d0d2d090e00689fa844f00349264225801a2eaa110c00d1351046e006811a843b00345934217801a43ca108c00d16b50816006864483ff003491841f3801a2aca0eec00d23bd075e006900883a700349d041c9801a4f9a0dec00d266d06e600688ec830f0034494416b801a15aa0b1c00d193505060068bce826f00346244135801a29f208bc00d15d104460068cca81ff003467440fb801a327a066c00d199d02fe0068c788177) (ReplayFast.packedGroup 6 0x342d080f7224201dc9b28aa5003e00bc607809502f205ec0b940778b42106c042817c809703dc2ff82832c2e34e4174860105e24d9402581310459008e0118073008601bc2ff8d39001a0db400f8163056a0c8c10e953517f101ce021800d0786046a038c2451d3901a63d78f390749010e034804300d2008a021c24f001a007c07b834d00860b92034c00d00d258bc1c54069801a007c11b899d00d2003400f824f06e20bdc3b1866d00863a42036c32b006d01a60068069022a01b41a7876280db01b41a7866c80db0884270824f001a007c0218eb480d3003400f82371339010e1ab8162806f048c1be401d81623d5a006c00d0236004400e823d022201b41aa800d004651f410e401d802201b4278800d026e0874011806f072e0e5414e80a3029604d418080bb0cba0bec1668c1e801b003401b821700d207e4021400d803a00dc006821702c6061c342804900e60854038832b042a004415c8d3922a61b240bb80fc80e703fc039811100220a3c34882b880e7167c038c25d0021007601b8217030e0034342804908020a0c00882f105da0ae4b0791eb003a1ea480d81cf012101a601b8011042d00de01b8071002100de01b806880e301a401b81f92b36010a034d61300e20124344811700d20042038c06d02c658c41ea406b8b46169c03f40458fda1eda021c11106aa01b2015cc910b565a22008c04500e200440218045005601ac183908905060e4c98e806f00e603d4076807b0bda51ac129824d23d501ce183908905060e4c98e92c700de1e740f685ed01d601ea035c04500560c1c844828307264c74037806b0032009c0bd8073011202a41e24073808a01bc015806b004e0c1c84480f500320b140bd8cad067e05bc1cd82830726020cb3080af08ce1a04260853d00e616842cf81c9037a15dc40a8873192602fc07d853f019901ce0e6872b0bd20d7c1d1406b85060e4c82480670c022e52021c085043900ae039806b27ea00440228059050601bc006839300ee47ac154804300ce18049b2802b21120bac073817b049e17cc131942905f604d405d82bb00d901de0398011008a3ddc065821c80e70114038d16104be583a035c0450506454c46b9625098a01c400ec2832c4a0c3418788d722a613141c9838900de01ac0398179003a0214240401d81120074b1a40738506589418788d722a613141c98389024253742ef832b055101ae1419625061e0e4c1c4808122a50166141806f07260164365830f0d0601cc1c4807700d60206052808129ba0c8c9b2407785061b2c33f961700e34584b07824b00e2177a039c28300b21b2c33f96170d064fd47cb806b22c2583c125807184c24822035c04b0131016614183930562419c52680a721ca0b5c154960f0d02012e2358070808b004c008c43700b201b4025830700d60c440118135044e050407f807723225894139827b011a01140b180110a7e0442008c0230092004442083d5227256b416d824e8023008c2cf816f026a0e4caa483110efa1ee4a05906d059606ec03982010116128c00880b3005e05e2022c141026a09fc1c99549060e026c2fb86a703a624bc12c81bf008a0b5204dd253051902368c8816f062209fc1c99549065e01241f88409083a00ac9b3923301b603d40bd808d0a2a093c35381d31002201c3718d931b860cec767877d03420e84868940b0386062a03bc06b0282089c09a802300da012c13f83932a920c1c1cd83b5076601dc1df81bb03fe06fc12c808b083a103c1ea816318d60a32045c4dd0b3e07a424e808303b202da03bc0ff06221f343e587b110063b3c16583171ea2080435983f10e42578c0e9404b8622012a035c31105ce028c025c04b00d9016606c808b0091012e07f818705f60e4c025804905060b9c0a59507054a050434882011e8602ea025c50f05f619bc113814101760fa40b1801f05f6089c0a080ff0176265c1cf86e71e82074c948404584b2010401b8045003e043c0ee811d04b20e4c025837900b202ac05885bd027e44d403594270d520ec2035cd91295e36840d382f280b301646c8805b03be368202cc1b501de0512025c037008a012c1da83b30726552426c8b232a2d012e01b83932a9232b4024827d21d644d2022c3c1006f016421b801f044e04d405d8045022e00dc0a08f410f621f343db877b0f5e1eec76785250472089410280ff250e05641cf86e7242a4a6c84a804b03860ef42d682c1052e442c0c64045871e0114394820b0235011601b8117040a10dc08d80590176007c1138f410f5e3ce4088806d01fe0114935818906a9016621b8311003e094437c88db022e10dc02c8187026a05040358259037e271411c406b860e04f41af8057214259842dd929c80b304d40a0811103fe07f2022c217023617e403f832b042a0c1418487c5200a269437a8044809701fc19585a31ddd011e17c86e71e91007e0a1801f00ee011c27e80d50b4240342808763001a2284342804926ca2bda023c0df04c6050c035801f01d20964023809b048d011e06f80470096050c074806b00ee007c02c84e10442109474f83490cd9011e0a18113003e0864074825900d6037c27e946d213a0c6c0238f1881d304ec07480df0276083c1768393225656dc06a406b8276050c1e0806a81bf044c11b8143003e037c19e825881bf050c00f80df0442))) (q (q (ReplayFast.packedGroup 6 0x371c1bb9187013e1e34ada8dc4815709a4004408580722e3203fc07f14a101c61bb800c80df01fc507405580fe24ca013c03903c5004e0208b1e801f01fc4ff400b807210c45df4009801a00e4004897500e2078c006800f00163a74004805512ea35040388013021e02141c8817b0231003e006800b1d3a00244ba8d4100e2004c04a80848017003470d800b001225d46a08071002601bc69d85cb1cf206440d981b71bf2375c07081750ed61dbc00787390006094c4258e68801700340048a6700720034004805512ea3504335807100263a7c450806f109a39e44b9800b1286262c74e84c71d1a3a8431584df23e218ea005c0b5004a009c0bd8303061e4dac5fa8433064e002a04dca67001902160068039021e01bc038896b001225d46a081e3023a386c6de897f07f2250c2d4924880e30174004c00d1dda00340388e8d05220d6c74f8e8504da39a4042866704b6099cad880031c863a5400480ab1782026c73c82d7059e3a847318a290c661eb2055c00d1d1a01c41488e9f0cce096c1338e4306b63a14ad88e95001202d405883e3000607ac1e980c704da39a401f832f0156386c0c980bb029a007c378912504ee1c4436685330f8a0e0c0ed40bb8182000c6eb8b11032a0b5c1898ea08157000c0f5805102be05946eb8b111b7a037416b803504123a843c79188801300e403880ab065e00240af90e31621002601c80ab065e12c41488e9f04da39a400182b300de386c06080091bae2c44295910b076e06c46fc4009807212c402886a9001239e2055c039001a0a4474f835b1d0a09b47348003056600fc0388bc10f263e94782809b1cf202ac70d81930182540c5e48dd70332056c3548e9d0de60c1c9d28245015f0e4413b40ab80de057c0b28dd71b7a14ac096409b87c60acc04d80c11c36057c0b28dd7058636f204dcf711f4a12c45e482c7032e375c0af8e1a810b0a4474f826d1b023624734805100e2099c721832d04b6000c15981eb134654dc8df918906d23a84353866f010a0b4416b8e631cf207bc1ce8798810b00e4197800305661abc85b884d1d3a39e458881a502be217c1dd8e1a80fb3bb40064071801a3bb4746803900e2386c03e82911d3e461c1368267065a2ed41fd407d801a01c4037810f242650b42ce8e8d023a04046de40719d1a0d6c0858e84802701bc009807080df0034087806f1c36053c0aa81571bae36f4072811f003e0044b218149285a02ac1a3406f801a00e4037814f00fa29bc0f381ab153a0d1203ec00d00de0cbc0a789750e0e46948c3825b04da390c6c48003157a39a2037c00d019e053c03e921312ea360ca31806f1bad01f601c814f03c501be0a98dbc806f02cc05480b5097e00da036c00d01ee33546a14033967e007c594803915f6003403e80af01360d34392822f22b2007c042812f16722cdc1ab80f30be600cc416929a806727f4348809b015e01bc01995b712d606fc05d85a30b5601b205dcda3001a4fdc57940b780722bea057c039001a01f404d87250b3a02bc05b94d71faa558c1d440b7807200342ce8725285a033c51740af801a026c1a08d42813701f400f8b3308622ca2048d5a1001901f60068a67001a00e403e810f19aa2be407b839880fb01f4087800d19aa03dc578868b15dd01f60068011003e02440878b330e4a01f42d1958f29be02bc0dd80f9016e0e0404d40b7801a00440b395a10e1a1b14228407d96d625ac03e800c815f003400885230e4a06a204dc00d00720044392958f06fe17aa048d5a70b46169c04a839102de03e4202407f80fe026c0488c7700722ea462f95a916cd024663b800d01220d04633868d15820034392820304f10246087809b00722ea40488b1e813700349fb800d18be01fc533843080ff003403f809b015e313c3cd8b5e815f01fc633800d013602bc1b08b66815f003493886672972028e087804a813701fc01c8ba90132026c99d8c76813700346338c5324e226ea04cc10f163d01fe087800d00fe317c629921306c201fc62f809b01322c7a04dc00d0e4a1a2c3468c2504062b1204cc039001a01fc62f8c53175256e4048c9bb26762d9a046c361001901fe63b810f18a600e45d481c50c1602345b38da30b46169c13c922100fe31ba046c039175207143058b1f04f248843468c6f158201ac04686b30dc631b4192800d077e1f343d88317290e435a046c03907ca2ea2025c03921ae012a045c06b1b4502265d88d9906c6358c6cf40858dc61b9464840838cd60032040c667001901ee50282fc80ef3b54069894a80e720dc1b740698d1a32e201bcf7f006d00e601c800c8097043c0f18985023a3682024c54b1651010e2a58c908047174c75240138026505c4f040138b56008a008c00d0e22004438285a10d863b941eb80131489008e2d389c28023008c2d08010804700342d083e080271684131904914390046824826704da2fc2006c0130022046c006834d042e0044009c2370086003400f838f00e6008c2d080f72242012c0248013006e4ebc77083b880270034034959d002501a60f88013001a08ac55b4049801a010c03980230b4203dc890804b021e0bec00f845b00924f7c19080f900265674100806906310126006804300e6008c2d080f72242012c024838f00ee01ec19980812b3a09f2040c00d03e23b24a7b801280f7) (ReplayFast.packedGroup 6 0x354363811b0042009401485d71c2e38846e5852b013900a61cd871303220e147628004804b387c49285d70305007600e90b68017009c2648021001a01f4012819302e206040cd85d71d2209b412d8e650006013c005837301923a3c0cc802902e63e5c749402980d20a7a005c00b0201009e04d80250292026c013825b000600a4029826704da003401081710336030c027817b02220cbc7328e4105662f047d295371b0a56c474584a903ea065c0cc81951cea3a3c6ea8343048a056c0574029804e05ec04d810f002e0692013c021004e061c00f817b0145009e875801f021e047c17f813d02ee00ec14c4021804e00a40138163004e05840908021007a020c1ad8449005e0022010c14f004e05cc01a803d0106099c12d80030042374c71f8e73066207ac11a803987aa01ba010c115019a1b1c0138173006a02d401e8083001a2afcaa78421155e167c26b85e70042131c81e8432806b009c01e808300223c2428e86c50122058a014c17b02c5009e013803d010600a406b928907b218fc017800d007a020c09080910d861b140ea81351dc6053c03e826702ca09b412d8bdf000600d41e98867092e101c09580fd09ba5374157819f0072362c73591a31346391201cc527096e32443198dc11cde37746c780dd017a088a01ac35b1b7238fc6e98e8701ba07ac01a8529034600541b58c90805f003401e80830242024436285cf1dc6053c6ea8e8f0a52068c133805302ca096c7208bdf1b76000c0f5803501ba50e400a876507ba203c213816b0a263a02014c03d0106002412d8003009e099c013816502be014c0068449033600bc08a813503aa02443628e811baa36ec7208bdf07a6037401a81eb00522abc21087c707ba11f42cf8e8b033a179c25487f106a6117a017c03d0106066c03e825b0006009c0b2815f029e00e47cb8bdb005e397c6ea83cf1b7500e601e80830336096c001826d004e05940af80cf029e00e401782bf005e37547498dbb1cca0cc40d084af0189009e03d8135004d01ee013807b022a033436380a5022a06acb0d81a70e320e1a052c0cf01d1023e0088027022a033c0b3407b807a020c006807d021e035c944863f022a033436286c70d8601ec28d851d10ce0564626814b035219d4219407b81ae06a401e8083251205ec03d813f171e0e7c037804107aa25c2042ce7f000501ee087811d21ae36da031d609286a13a425e80fc807b04b406a86c7007a033c0d6403d829204b401e8141007100f606a86c702361c4c0a4800d00fa0e141c38ec5034e00f4138808500c500f601e8b34801b0204006812d00ba054c051400d8102046c990807d001a035436387132b0e0614096808f070e436403d80bb2c12069c052407b8102035403e86c30c3e04ac03d40c5818a0c7a05dc081025a02ec06780ee817702040c2800d01aa1b1c08d8713011e0e1c86c932100fa561c361861f0316188405d80b5015202140be93f30cfa05b4073949a817702040c2800d01aa1b1c08d8713011e0e1c86c932100fa561c09680a501a613a2052c0d50d861884004825f033606140968373020210c40c08e7d0175023e040812d001a06cc03dc0090336060474840438086279a017c19b1ce900a60db82c904de0024012c44903363a02010c115016653bc047831c8037031c068802f0376006c088826f019a1c4c185807b04ce0d4499e401b8376034c00d826f0011006e0678029005e006c224819b0272389a00dc0250036029406780d3005200849b2813700ae053209bc1450e3253bc09b41bd87aa10e20ddc02f01a600a4164813980f62aba017c10f005e06f41c8402f805e0204990406794d604e4520402f83763fec05480d3002200a406384a1005e019c131825719ad019e00d80a90052034c00881bb1ff6031c250802f037e34dc36280cd0e26019a0dfc10f037b015c33a41bb81a6004406380d10592146c362826f019a1c4c878830b148906e6012802100361e74143867e836f01ecaa741b58b4a16ac666410b8216046203dc081042601ea01cc0392c3906ce01c83a6836300e41d6400d8f36003202cc03900b1064e0c9800c835b00e41ae41a980723b5a064c039019102b601c80ac834b0d1c006419180720af20c6c03921c9062e951800c831300e40fb418786f600320c2d4b70019060e01c897282fb00e4120417b9dfe00320bccd41001905de712800c819700e40654173807221320b7c9750019059e01c8a2e82c700e4a8441618072302a0acc0392c8d055eb1c800c82a73354006414d807226120a5c039163905269cb800c828b50b40064143a97200320a0c03927e904fe01c897a82774d3c0064137807242ea09ad213001904c68ac800c825f4474006412d8e1a0032090c0391df1046e772800c82331c1400641178e06003208ac7250019044e380800c82231bcc006410d8de20032085c6ef0019040601c8bb281ff00e45d440fb8072234207ac039173d03be01c81e481db00e45e340eb80720bd2074c03903bd039601c898681c300e45e640df80722f2a06dc03916850356385800c819b1c2400640bf80722a4a05dc039168102c601c8bbe815700e45e8409f9f3a3272039c00900e609bc6e340739b8a02ac6da800904ae098c04f8db11b5a0acc31780732c15027e006800904ae36c41318dad03d602ac6da82b304de)) (q (ReplayFast.packedGroup 6 0x13600a86930d22012e1cd80e111ae02fa022c0f700871a2c07a40158d1a000600080ed0102000434980e10d2200543d781b90f7617e484380fb05f24a5c0e8801d01ca010c080810d0509010e19786910a4a3cf409381330e3a18b43198de329aa3ada00ad2e90402020483440018d2618a4000801d0102010c9748f41002a080407c906913d2152c9de960d02ae1faa021c2f90f5e3ccc3dd804b1e590056974820120d227a464b93bd003e1faa000c39f00020be434c869b0dc601143188233008642540258f3310664ba47a08207009a46841de87cd0eea014429681a301c60a8ca128223002a1dac3af84f309f205d43ab8107129a01d482f4051a34214b499d93bd14ae007c525404d800201140258f332681012e371869b0d3200043188043212a0e7c17c87cf10e20efc1de921503320b7414a83150f5e1cd429680e302aa088a021c39f008501161cf82f91e5a010e3de87bf0f621f3c97d4007a3d6235c8358283031a1b2c52640018d26000407680e101b202fa000c2f90d361b8c1cf8043009a00040038093297a21b43df820d0f9e1e2ca7583bc80871a4c0228043021a0e7c17c86990d361b8c01c8f2d212a18c409280470b4600ec3e6885109da14da01dc3bf00760ef2022c2f90d261a6434d86e30089011e6d1803b234101161cf801d008e012c06c895511460112025c01d073e244402289e2808f00741cf89e9123e011601c8f3c8087325c56480d9191900f6080801d13924cec52d403b832a01e201cc73d0f7e21d43e78723077e01941de40378be60be41cf86e3008e0cd469f81990f821efc41787cf0c720ef40288078806b0074229808e800704a4001403384ae000a018c169000500be13780028057045c00140298226000a012c2690005008e13280028043098c001401d80e2000a00dc08d0005002e001868d0c1602340388a8d12f20a84ae5800b16f20164006c55716cd002e08a8202801332e40768a7317023234ad48cda800b004428e4003800605bc00480050a1e028a004c05d00050016001808301aa1b1408d871102f20014004800b18a6114c28d400b8006020c06a86c702361c4c04d816f02f20014004800d021e002c62f801b003a3a8c25f8c0e803b03fc63b8b67163e5434633401b8b5231da005c00301060354362811b0e2205bc0bc8005001203dc28d91110422063a001c0050012043c005813102f61c44b0484e122420074a1a81a50042000c1ab81bd08623a3cadb8ccd0b56006c09180628007008c010800b02f604c4388800500121384890810f003a0694b04943518a656dc00d823f09d2000c2608037013e468a011c50f06aa0074005817b28290086005817b003a01f464881bd003a01f4648800b02f604c4388800500121384890810f034a5824a1a95b7003613a42608037036a06e4752843107bd0076005817b003e0014004810f003a04f4025401d821a2e6c770853a801701f40128029001633041aa8c6c8017001400480250366008400e800b0052008c1cf8e15037a1384006810f0056317c58f8c6718a6174c050868d025e39ec1008ac10e26320c770402b803a002c0128029000a00240d98023073e06f4270800d00fa0d5465c890b190e025c0978a3f0d0a39cc3898cc7157e553c08482490cd20212011c0231999002e012802900162de2014c00500120094b0481b3003a007c00880f100522dc42188b78805300140049609286a00a41cf8ccd08623272014c0211c2a2db473d85d3190d009600e807d021e045406686c5004a338459c8b8305f200a4008851d010e3d52014c07d004a04d464883d518d9009608a807d026a0074006810f004a00a40158357163232345948c9d0d1630a42cf808728e2296a015c135004a0454006802b18a6323404b8e810d1a10841018ac880570f5403f402980722dc2012c115019a1b140028009026a04b400e8021001a004428d85eb12de00945c08b710d1a0d5c546835912f2533402b826704da0a9c1d58372804b004408a80cd0d8a147407c8135003a043c012835716524fbc64e4025821e0094013c033140d00960088115019a1b1428e80f90a360fc4096864d000a009200ec005001a01f408780df01b602dc0d8801d022a04d406681010d8a0d5c1ea80ff0022146c28e83f101f200967a0804504350076055807d01be001400496090162007400f8101286a0d5c505401d803a02c2011c35518ed00761aa80fe80170d545b340058016001409a81790042003400e8cb8801700140bc800b004200762eb81708017001409a800d0d1a2b5c342952f198e00140c2802704ce032a002c00b02de00140588027001601740b78005199a2de40878b3313ba4cec5354005804e002c04184c9000a0074012811b0e26008403e80311c4605cc7cb8029000618b40118e2080530624abb4025804e1324005805d29aa05bc0648005004238549ba8dd102aa277200ec00b02de017403e804319810016013800b02de008403e801d048a00140c8802b0bae3872002c39b0016020c06a86c702361c4c1c2802700fa3b1404184c9001a043c965805b0052001435382d1015a2a540758270803b0e6c005808301aa1b1c362811b0e261c44013807d003a03f4012838500533b14a408004804b009c005805d02de01f40218190803b009c005805d29aa01f40b7801d0106) (q (ReplayFast.packedGroup 5 0x9e0048021230e008c1b28d6b1bfe383c0d782930066381c7c082b303d608ec3a38ff91c1a38ac9018e30803f002401091870022008c0178e351c5e384c7018d6f06ce38a45388033014e382c53a86af1c71006670482b303d61e3441a40118012008c00b802f003e143c05480b3003a43f402f8a7128c6461c3138019005a43ec030814729ba0224270806703c201cc6fe8de51c6a054405c4009804e004400b851d000e00bc08c811100621b1c806815300524a9c8c780088053001c0bf4009803e00243468ac912aa152c56b4027802e004428d802f000e0464088817301ee007c064851d201a00c408792a7012a2f8436181532ba9008e00b80110a36147401a8f08802f00bc003813a8017519c003c0250042001c07b8153153e001c07b815323f9001e3888115003a461c03b8021004a1c4c00e9187055a005c00d802b059229c401f80a7028206ec764800b000e5124834828914c9002e38987110a0212847f2936a800f00ac00e8a710376005c01f8ec9021e1c4467140018036002c0008081000d002e011801b00021a4c5c3800b170203640ae400b8002002a011c0230002006c3498b87003a25e406c9027069610640208b668047000400d800780162e02000c10f000e000405b4007800e0004087801d12d6008c00f801280470004087801d12d6001c1ac8b28800f0004349810f1676001c00e808312d6008c00a806d163d005600a896a80470a2c0a18b33005230aa003c0010d26001c0878b3b150a008c06c8b368047008c00e896a8047008c59980291569008e011802700fd00a60e3808b0091008e0a180158a8a2ca2003c0010d261a44197810f1676008c0038a8480031a6434d86e305f200042f98015008619340148045073e00dc0278039212a0494023803b0b461f3442884ed0a5a14dc01e40458086005419786930d22038405f8023000d010e02280150d261a4402580450d221a4c0008015008618b4026886f05f21ef40288337020101460a18051003e03fc1fb80f501c202c40358f4c80a317cc19780510402038400380be80a3439c974404d8002011437182f90be621443d88f4101f2013428880fe809b007c08084f507210116021804f002a00042f982f90d321a6c371839f0072425409280470076168c3e6885109da14b401e810d0a6d010e00a800105f21a6434d80431e5a184401b4043802a000417c86930d22011402680ff07aa04040a180e10096010a026c001008a03cc00a85f305f21a4c3718691003e04041ab863910621cf40258334808b00042f982f90d261b8c02683350f7a214402280ff09de04040a180e1008702c469f806b0085) (ReplayFast.packedGroup 4 0x8780050106002c0208003000e006c00e800901ca25e44f189ed21ae0002005c00300fd00260018009003a004c4b5400981060012003c081000b007400d8003000a050c00389c913da0024087896b12f2435c1f440058006002c00389dd13760014b698b652c620d52005c00713da0024002801b12f2265c06c821f073e279c7c389e903960b648b38bb52b36461a004c00701c900061cf8f410f5e1ec476787bb0f9a4a6c90a9095077a0efc00084bb056e068c06081032d910016003810f12d60014004810513da039443f89e30d1a306c3de87cd10de006c4bc839f250e425494d921504620ef2004c93f000f043c001902d0012000c003810f1666155c0074009800e050c0a78003021e005404c400780160024003801b0a8a2dc2005c0070006006c5b34009800e0024001801b001900260a1800700362de2003c003000e03fc2a285570202050c05840079e821ebc3d887bb0f9a001c00485450aae33340a18c9c8013000c7a087b10f9a1ebc3dd8c77000f42541cf8988800b0154001c007005e042c01180030016005c861801d1da9000e00b800300620012001c0110012000c01280188007005c00180d31daa47742714019829a002401091870046007c0138e011c2238b46b680330031)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32110 : (runProg 6 (evenMask 217) (s32110,get4 s32110 0) p32110).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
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
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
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
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h56 h64 h68 h78 h84 h93 h99 h108 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s32110 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3707,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z864,(R Z4944 u78 78),Z864,Z864⟩,⟨Z1739,Z5691,Z1739,Z1739⟩,⟨(R u121 Z2547 121),Z7406,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z285,(R (R Z4039 u56 56) u120 120),Z285,Z285⟩,⟨Z1056,Z5198,Z1056,Z1056⟩,⟨Z1928,Z5794,Z1928,Z1928⟩,⟨(R (R Z2769 u118 118) u125 125),(R (R Z7741 u28 28) u99 99),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z453,(R (R Z4639 u56 56) u120 120),Z453,Z453⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5354,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u121 Z2117 121),Z6226,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3106⟩,⟨⟨Z654,Z4831,Z654,Z654⟩,⟨(R u93 Z1487 93),(R (R Z5496 u56 56) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2325,(R Z6982 u28 28),Z2325,Z2325⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3763,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z904 84),(R Z4989 u78 78),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1759,(R (R Z5714 u56 56) u120 120),Z1759,Z1759⟩,⟨(R Z2608 u118 118),(R Z7452 u28 28),(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨(R u7 Z317 7),Z4240,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1114,Z5254,Z1114,Z1114⟩,⟨(R Z1974 u118 118),Z5817,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R Z2850 u56 56),(R Z7762 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R Z491 u78 78),(R (R Z4711 u56 56) u120 120),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1328,Z5380,Z1328,Z1328⟩,⟨Z2187,(R Z6550 u28 28),Z2187,Z2187⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u7 Z722 7),Z4849,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1562,Z5606,Z1562,Z1562⟩,⟨(R u126 Z2391 126),(R Z7072 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3809,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z947 84),(R (R (R Z5009 u56 56) u78 78) u120 120),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1821,(R (R Z5744 u56 56) u120 120),Z1821,Z1821⟩,⟨(R Z2660 u99 99),(R (R Z7524 u28 28) u99 99),(R Z2660 u99 99),(R Z2660 u99 99)⟩⟩,⟨⟨(R u7 Z342 7),Z4336,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1148 7),(R (R Z5274 u56 56) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2013 71),(R (R Z5844 u56 56) u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2953 121),Z7852,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z535,(R Z4749 u78 78),Z535,Z535⟩,⟨Z1376,Z5436,Z1376,Z1376⟩,⟨(R u44 Z2244 44),(R Z6891 u28 28),(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3373⟩,⟨⟨Z771,Z4868,Z771,Z771⟩,⟨(R (R Z1630 u30 30) u64 64),Z5636,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2440,(R Z7136 u28 28),Z2440,Z2440⟩,Z3577⟩⟩,⟨⟨⟨Z194,Z3862,Z194,Z194⟩,⟨(R u84 Z1009 84),(R (R (R Z5033 u56 56) u78 78) u120 120),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1894,Z5772,Z1894,Z1894⟩,⟨(R u84 Z2701 84),(R Z7646 u28 28),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u1 Z398 1),Z4523,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5302 u127 127),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R Z2077 u120 120),(R (R (R Z5867 u56 56) u120 120) u127 127),(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R u57 Z3022 57)⟩,⟨⟨Z578,Z4790,Z578,Z578⟩,⟨(R u84 Z1429 84),Z5465,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u44 Z2260 44),Z6927,(R u44 Z2260 44),(R u44 Z2260 44)⟩,Z3425⟩,⟨⟨(R Z806 u78 78),(R Z4888 u127 127),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u1 Z1666 1),(R (R Z5669 u56 56) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2489,Z7262,Z2489,Z2489⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3725,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z882,(R Z4950 u78 78),Z882,Z882⟩,⟨Z1744,(R (R Z5695 u56 56) u120 120),Z1744,Z1744⟩,⟨Z2556,Z7418,Z2556,Z2556⟩⟩,⟨⟨(R Z295 u78 78),(R Z4099 u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1072,Z5212,Z1072,Z1072⟩,⟨(R u54 Z1940 54),Z5800,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z7746 u28 28),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨Z464,(R (R Z4663 u56 56) u120 120),Z464,Z464⟩,⟨(R u121 Z1276 121),Z5361,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2125 121),Z6394,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R Z3120 u108 108)⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4836,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R u93 Z1497 93) u125 125),(R (R Z5506 u56 56) u120 120),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2336,(R Z6996 u28 28),Z2336,Z2336⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3780,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z908,(R Z4993 u78 78),Z908,Z908⟩,⟨Z1764,(R (R Z5722 u56 56) u120 120),Z1764,Z1764⟩,⟨Z2613,Z7466,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z322 71),(R Z4251 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1126 u118 118),Z5260,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1981 7),(R (R Z5825 u56 56) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2873 u120 120) u127 127),(R Z7779 u99 99),(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨Z514,(R (R Z4724 u56 56) u120 120),Z514,Z514⟩,⟨Z1338,(R (R Z5387 u56 56) u120 120),Z1338,Z1338⟩,⟨(R u44 Z2196 44),(R Z6646 u99 99),(R u44 Z2196 44),(R u44 Z2196 44)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u71 Z736 71),Z4855,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u93 Z1580 93),(R (R Z5614 u56 56) u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2407,Z7080,Z2407,Z2407⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3824,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z969 u67 67),(R Z5014 u78 78),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u44 Z1829 44),(R (R Z5750 u56 56) u120 120),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R Z2664 u99 99),(R Z7568 u28 28),(R Z2664 u99 99),(R Z2664 u99 99)⟩⟩,⟨⟨(R u71 Z362 71),Z4421,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1163 71),(R (R Z5282 u56 56) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2030,Z5848,Z2030,Z2030⟩,(R u121 Z2961 121)⟩,⟨⟨(R Z543 u67 67),Z4773,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1390,Z5447,Z1390,Z1390⟩,⟨(R u44 Z2248 44),Z6895,(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3380⟩,⟨⟨Z779,(R (R Z4873 u56 56) u120 120),Z779,Z779⟩,⟨Z1640,Z5641,Z1640,Z1640⟩,⟨(R Z2451 u127 127),(R Z7178 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3875,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 (R u68 Z1013 68) 84),(R Z5038 u78 78),(R u84 (R u68 Z1013 68) 84),(R u84 (R u68 Z1013 68) 84)⟩,⟨Z1902,Z5777,Z1902,Z1902⟩,⟨(R u84 Z2708 84),(R Z7692 u28 28),(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4543 u56 56) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1209 84),(R (R Z5310 u56 56) u120 120),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2081 u120 120),(R (R (R Z5872 u56 56) u120 120) u127 127),(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u68 Z586 68),Z4794,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1433,Z5471,Z1433,Z1433⟩,⟨(R u44 Z2264 44),Z6938,(R u44 Z2264 44),(R u44 Z2264 44)⟩,Z3443⟩,⟨⟨(R Z810 u78 78),(R (R Z4898 u56 56) u120 120),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R u65 Z1695 65),Z5673,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2502 u108 108),Z7299,(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3733,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z892 84),(R (R (R Z4963 u56 56) u78 78) u120 120),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1751,Z5703,Z1751,Z1751⟩,⟨(R u54 Z2573 54),Z7439,(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨(R u7 Z302 7),Z4195,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1082,Z5240,Z1082,Z1082⟩,⟨Z1955,(R (R Z5808 u56 56) u120 120),Z1955,Z1955⟩,⟨Z2825,(R (R Z7752 u28 28) u99 99),Z2825,Z2825⟩⟩,⟨⟨Z480,(R (R Z4681 u56 56) u120 120),Z480,Z480⟩,⟨Z1288,Z5367,Z1288,Z1288⟩,⟨(R u44 Z2140 44),Z6446,(R u44 Z2140 44),(R u44 Z2140 44)⟩,(R u126 Z3202 126)⟩,⟨⟨Z705,Z4840,Z705,Z705⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5589,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R Z2345 u125 125),(R Z7043 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3792,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z917,(R (R (R Z4999 u56 56) u78 78) u120 120),Z917,Z917⟩,⟨Z1787,Z5732,Z1787,Z1787⟩,⟨Z2626,(R Z7473 u99 99),Z2626,Z2626⟩⟩,⟨⟨(R u71 Z330 71),Z4283,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1132 7),(R (R Z5265 u56 56) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1990 7),(R (R Z5835 u56 56) u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2877 u127 127),(R Z7801 u99 99),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z519,(R Z4739 u78 78),Z519,Z519⟩,⟨Z1358,Z5397,Z1358,Z1358⟩,⟨Z2234,Z6710,Z2234,Z2234⟩,Z3319⟩,⟨⟨(R u71 Z745 71),Z4859,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1585,Z5621,Z1585,Z1585⟩,⟨Z2423,Z7102,Z2423,Z2423⟩,Z3564⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3835,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1001 84),(R (R (R Z5018 u56 56) u78 78) u120 120),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1856,Z5756,Z1856,Z1856⟩,⟨Z2669,(R Z7589 u28 28),Z2669,Z2669⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R (R Z4460 u56 56) u120 120),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R u71 Z1171 71),Z5290,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2054 u56 56),(R (R Z5854 u56 56) u120 120),(R Z2054 u56 56),(R Z2054 u56 56)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z547,Z4778,Z547,Z547⟩,⟨Z1421,Z5452,Z1421,Z1421⟩,⟨(R u44 Z2252 44),Z6900,(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3386⟩,⟨⟨Z784,Z4877,Z784,Z784⟩,⟨Z1653,(R (R (R Z5651 u56 56) u120 120) u127 127),Z1653,Z1653⟩,⟨(R u44 Z2459 44),(R Z7248 u28 28),(R u44 Z2459 44),(R u44 Z2459 44)⟩,Z3618⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3883,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1018 84),(R Z5043 u78 78),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1914,Z5784,Z1914,Z1914⟩,⟨(R u54 Z2722 54),Z7721,(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨(R u65 Z428 65),Z4567,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1222,Z5321,Z1222,Z1222⟩,⟨(R u57 Z2089 57),Z6126,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z3047 121)⟩,⟨⟨(R Z620 u29 29),Z4804,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u84 Z1437 84),(R (R Z5478 u56 56) u120 120),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2295,Z6947,Z2295,Z2295⟩,Z3449⟩,⟨⟨(R u65 Z843 65),(R Z4925 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1712,Z5678,Z1712,Z1712⟩,⟨Z2507,Z7314,Z2507,Z2507⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3750,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z899,(R Z4982 u78 78),Z899,Z899⟩,⟨Z1755,(R Z5707 u127 127),Z1755,Z1755⟩,⟨Z2589,(R Z7447 u28 28),Z2589,Z2589⟩⟩,⟨⟨(R u7 Z309 7),Z4219,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u54 Z1095 54),Z5249,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z1965,(R Z5813 u127 127),Z1965,Z1965⟩,⟨Z2842,(R Z7757 u28 28),Z2842,Z2842⟩⟩,⟨⟨(R Z487 u78 78),(R Z4692 u127 127),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5375,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2180,Z6526,Z2180,Z2180⟩,(R u126 Z3209 126)⟩,⟨⟨(R u7 Z714 7),Z4845,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 Z1544 126),Z5601,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 Z2380 126),(R Z7061 u99 99),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3517⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3803,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z942 u20 20),(R Z5005 u78 78),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1791,Z5739,Z1791,Z1791⟩,⟨Z2637,Z7488,Z2637,Z2637⟩⟩,⟨⟨Z334,(R (R Z4304 u56 56) u120 120),Z334,Z334⟩,⟨(R u7 Z1141 7),Z5270,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1996 7),(R (R Z5840 u56 56) u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7831 u99 99),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z525,(R Z4744 u78 78),Z525,Z525⟩,⟨(R Z1365 u28 28),(R (R Z5409 u56 56) u120 120),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2239 u99 99) u108 108),Z6887,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,Z3326⟩,⟨⟨(R u71 Z751 71),Z4863,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1606,Z5632,Z1606,Z1606⟩,⟨Z2431,(R Z7129 u28 28),Z2431,Z2431⟩,Z3570⟩⟩,⟨⟨⟨(R u68 Z185 68),Z3858,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R u84 Z1005 84),(R Z5025 u78 78),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R (R Z1865 u99 99) u108 108),(R (R Z5765 u56 56) u120 120),(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R (R Z2691 u20 20) u56 56),(R Z7594 u28 28),(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4503 u56 56) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1182,Z5296,Z1182,Z1182⟩,⟨Z2061,(R (R Z5860 u56 56) u120 120),Z2061,Z2061⟩,Z3018⟩,⟨⟨Z573,(R Z4783 u127 127),Z573,Z573⟩,⟨(R u84 Z1425 84),Z5458,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u44 Z2256 44),(R Z6922 u28 28),(R u44 Z2256 44),(R u44 Z2256 44)⟩,Z3415⟩,⟨⟨Z801,Z4884,Z801,Z801⟩,⟨Z1657,(R (R Z5660 u56 56) u120 120),Z1657,Z1657⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7254 u28 28),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3633⟩⟩,⟨⟨⟨Z268,Z3997,Z268,Z268⟩,⟨(R Z1049 u29 29),(R (R (R Z5051 u56 56) u78 78) u120 120),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1922,(R Z5788 u127 127),Z1922,Z1922⟩,⟨Z2761,(R Z7736 u28 28),Z2761,Z2761⟩⟩,⟨⟨Z440,(R (R Z4611 u56 56) u120 120),Z440,Z440⟩,⟨(R u57 Z1239 57),Z5346,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2100 57),Z6162,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u93 Z641 93),(R (R Z4810 u56 56) u120 120),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1443,(R (R Z5491 u56 56) u120 120),Z1443,Z1443⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6961 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3455⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4934 u56 56) u78 78) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1733,(R Z5686 u127 127),Z1733,Z1733⟩,⟨(R u121 Z2538 121),(R Z7357 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3708,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z869,(R Z4946 u78 78),Z869,Z869⟩,⟨Z1740,(R Z5692 u127 127),Z1740,Z1740⟩,⟨(R u121 Z2548 121),Z7409,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z289,(R Z4047 u127 127),Z289,Z289⟩,⟨(R u93 Z1058 93),Z5199,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z1931,Z5796,Z1931,Z1931⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7742 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z456,(R (R Z4640 u56 56) u120 120),Z456,Z456⟩,⟨(R u121 Z1270 121),Z5356,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2119 121),Z6318,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3115⟩,⟨⟨Z657,Z4832,Z657,Z657⟩,⟨(R u93 Z1490 93),(R (R Z5500 u56 56) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2330,(R Z6993 u28 28),Z2330,Z2330⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3764,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z905 84),(R (R Z4990 u78 78) u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1760,Z5715,Z1760,Z1760⟩,⟨Z2610,Z7456,Z2610,Z2610⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4241 u56 56) u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1116,(R (R Z5255 u56 56) u120 120),Z1116,Z1116⟩,⟨(R Z1975 u118 118),Z5818,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2863,(R Z7766 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R Z492 u78 78),(R (R Z4712 u56 56) u120 120),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1331,(R Z5381 u127 127),Z1331,Z1331⟩,⟨(R Z2188 u108 108),(R Z6562 u28 28),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u7 Z723 7),Z4850,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1571,Z5608,Z1571,Z1571⟩,⟨Z2401,Z7074,Z2401,Z2401⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3818,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z950 84),(R Z5010 u78 78),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u44 Z1823 44),(R (R Z5747 u56 56) u120 120),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2661,(R Z7526 u28 28),Z2661,Z2661⟩⟩,⟨⟨(R u7 Z343 7),Z4339,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1149 7),Z5275,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2018 71),Z5845,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2955 121)⟩,⟨⟨Z538,(R (R Z4750 u78 78) u127 127),Z538,Z538⟩,⟨Z1379,(R (R Z5440 u56 56) u120 120),Z1379,Z1379⟩,⟨(R u44 Z2245 44),Z6892,(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3375⟩,⟨⟨Z772,Z4869,Z772,Z772⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5637 u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2448 u127 127),Z7144,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3579⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3864,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 (R u68 Z1010 68) 84),(R Z5034 u78 78),(R u84 (R u68 Z1010 68) 84),(R u84 (R u68 Z1010 68) 84)⟩,⟨Z1898,(R Z5773 u127 127),Z1898,Z1898⟩,⟨(R u84 Z2702 84),(R Z7647 u28 28),(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨(R u1 Z402 1),Z4531,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1206 u56 56),(R (R Z5304 u56 56) u120 120),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2078,(R Z5868 u127 127),Z2078,Z2078⟩,(R u57 Z3029 57)⟩,⟨⟨(R u68 Z580 68),Z4791,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1430,Z5466,Z1430,Z1430⟩,⟨(R u44 Z2261 44),Z6930,(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3427⟩,⟨⟨(R Z807 u78 78),(R (R Z4891 u56 56) u120 120),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R u1 Z1672 1),Z5670,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2490,(R Z7276 u99 99),Z2490,Z2490⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3727,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z884,(R (R Z4951 u78 78) u127 127),Z884,Z884⟩,⟨Z1746,Z5696,Z1746,Z1746⟩,⟨Z2560,Z7421,Z2560,Z2560⟩⟩,⟨⟨Z296,(R (R (R Z4111 u56 56) u78 78) u120 120),Z296,Z296⟩,⟨Z1076,Z5215,Z1076,Z1076⟩,⟨(R u54 Z1943 54),(R Z5801 u127 127),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u62 (R u54 Z2789 54) 62),(R (R Z7748 u28 28) u99 99),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨Z469,(R (R Z4664 u56 56) u120 120),Z469,Z469⟩,⟨(R u121 Z1277 121),Z5364,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2126 121),(R Z6410 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R Z3121 u108 108)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4837 u127 127),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R u93 Z1498 93) u125 125),(R (R (R Z5507 u56 56) u120 120) u127 127),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2339,(R Z6998 u28 28),Z2339,Z2339⟩,Z3491⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3784,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z909,(R Z4995 u78 78),Z909,Z909⟩,⟨Z1768,Z5723,Z1768,Z1768⟩,⟨Z2619,(R Z7468 u99 99),Z2619,Z2619⟩⟩,⟨⟨(R u71 Z324 71),Z4255,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1127 u118 118),Z5261,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1984 7),(R (R Z5829 u56 56) u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2874 u120 120),Z7785,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z515,(R (R (R Z4727 u56 56) u120 120) u127 127),Z515,Z515⟩,⟨Z1339,Z5388,Z1339,Z1339⟩,⟨(R u44 Z2198 44),(R Z6650 u99 99),(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R u71 Z739 71),(R (R Z4856 u56 56) u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u93 Z1581 93),Z5615,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2413,Z7081,Z2413,Z2413⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3825,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z997 84),(R Z5015 u78 78),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u44 Z1832 44),(R (R (R Z5751 u56 56) u120 120) u127 127),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R Z2665 u99 99),(R Z7578 u28 28),(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R u71 Z363 71),Z4427,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1165 71),Z5283,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2041,(R (R Z5850 u56 56) u120 120),Z2041,Z2041⟩,(R u121 Z2962 121)⟩,⟨⟨(R Z544 u67 67),Z4774,(R Z544 u67 67),(R Z544 u67 67)⟩,⟨Z1391,Z5448,Z1391,Z1391⟩,⟨(R u44 Z2249 44),Z6896,(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3382⟩,⟨⟨Z780,Z4874,Z780,Z780⟩,⟨Z1641,(R (R Z5644 u56 56) u120 120),Z1641,Z1641⟩,⟨(R Z2452 u127 127),(R Z7192 u28 28),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3614⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3880,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1014 84),(R (R (R Z5039 u56 56) u78 78) u120 120),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1903,(R Z5778 u127 127),Z1903,Z1903⟩,⟨(R u84 Z2712 84),(R Z7694 u28 28),(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4544 u56 56) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1213 84),(R (R (R Z5311 u56 56) u120 120) u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2082 u120 120),(R Z6062 u28 28),(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u68 Z589 68),(R (R Z4796 u56 56) u120 120),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u84 Z1434 84),(R Z5472 u127 127),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u44 Z2265 44),(R Z6939 u99 99),(R u44 Z2265 44),(R u44 Z2265 44)⟩,Z3445⟩,⟨⟨(R u1 Z814 1),(R (R Z4901 u56 56) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1703 65),Z5674,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2503 u108 108),(R Z7300 u99 99),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3735,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z894 84),(R Z4979 u78 78),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1752,(R Z5704 u127 127),Z1752,Z1752⟩,⟨Z2576,Z7442,Z2576,Z2576⟩⟩,⟨⟨(R u7 Z303 7),Z4207,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1088,(R (R Z5244 u56 56) u120 120),Z1088,Z1088⟩,⟨Z1957,Z5809,Z1957,Z1957⟩,⟨Z2836,(R (R Z7753 u28 28) u99 99),Z2836,Z2836⟩⟩,⟨⟨Z481,(R (R Z4683 u56 56) u120 120),Z481,Z481⟩,⟨Z1296,(R (R Z5370 u56 56) u120 120),Z1296,Z1296⟩,⟨(R u44 Z2151 44),(R Z6454 u28 28),(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u7 Z707 7),Z4842,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5591,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R Z2346 u125 125),Z7052,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3795,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z932,(R Z5000 u78 78),Z932,Z932⟩,⟨Z1788,Z5734,Z1788,Z1788⟩,⟨Z2632,Z7477,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z331 71),Z4291,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1135 7),Z5266,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1992 7),(R (R (R Z5836 u56 56) u120 120) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2941 57),Z7810,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z520,(R Z4741 u78 78),Z520,Z520⟩,⟨(R Z1362 u28 28),(R (R Z5400 u56 56) u120 120),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R Z2236 u99 99) u108 108),Z6884,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,Z3321⟩,⟨⟨(R u71 Z746 71),Z4860,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u93 Z1590 93),(R (R Z5622 u56 56) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2425,Z7112,Z2425,Z2425⟩,Z3566⟩⟩,⟨⟨⟨(R u84 (R u68 Z181 68) 84),Z3837,(R u84 (R u68 Z181 68) 84),(R u84 (R u68 Z181 68) 84)⟩,⟨(R u84 (R u68 Z1002 68) 84),(R (R Z5020 u78 78) u127 127),(R u84 (R u68 Z1002 68) 84),(R u84 (R u68 Z1002 68) 84)⟩,⟨(R u68 Z1857 68),(R (R Z5758 u56 56) u120 120),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2674,(R (R Z7590 u28 28) u99 99),Z2674,Z2674⟩⟩,⟨⟨(R u71 (R u68 Z367 68) 71),(R Z4467 u127 127),(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨(R u71 Z1172 71),Z5292,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2055 u56 56),(R (R Z5857 u56 56) u120 120),(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u44 Z550 44),Z4779,(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R u84 Z1422 84),(R Z5453 u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u44 Z2253 44),Z6918,(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3388⟩,⟨⟨Z790,(R (R Z4880 u56 56) u120 120),Z790,Z790⟩,⟨Z1654,Z5654,Z1654,Z1654⟩,⟨(R u44 Z2461 44),(R Z7249 u28 28),(R u44 Z2461 44),(R u44 Z2461 44)⟩,Z3619⟩⟩,⟨⟨⟨Z247,Z3885,Z247,Z247⟩,⟨Z1023,(R (R (R Z5044 u56 56) u78 78) u120 120),Z1023,Z1023⟩,⟨Z1919,(R Z5785 u127 127),Z1919,Z1919⟩,⟨Z2735,(R Z7733 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4577 u56 56) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1225 84),(R (R Z5324 u56 56) u120 120),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u57 Z2091 57),(R Z6130 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u121 Z3048 121)⟩,⟨⟨Z621,Z4806,Z621,Z621⟩,⟨(R u84 Z1438 84),(R (R Z5485 u56 56) u120 120),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2310,Z6950,Z2310,Z2310⟩,Z3451⟩,⟨⟨(R u65 Z845 65),(R Z4926 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1723,(R Z5679 u127 127),Z1723,Z1723⟩,⟨(R u57 Z2509 57),(R Z7322 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3752,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z901 84),(R Z4985 u78 78),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1756,Z5708,Z1756,Z1756⟩,⟨Z2596,(R Z7448 u28 28),Z2596,Z2596⟩⟩,⟨⟨(R u7 Z310 7),Z4223,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1103,Z5251,Z1103,Z1103⟩,⟨Z1968,(R (R Z5814 u56 56) u120 120),Z1968,Z1968⟩,⟨Z2843,(R Z7758 u28 28),Z2843,Z2843⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4699 u56 56) u120 120),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1317,Z5376,Z1317,Z1317⟩,⟨(R Z2183 u108 108),(R Z6538 u28 28),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩,⟨⟨(R u7 Z716 7),(R (R Z4846 u56 56) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1553,Z5602,Z1553,Z1553⟩,⟨(R u126 Z2382 126),Z7062,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3519⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3805,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z943,(R Z5006 u78 78),Z943,Z943⟩,⟨Z1818,(R (R Z5740 u56 56) u120 120),Z1818,Z1818⟩,⟨Z2640,(R Z7491 u28 28),Z2640,Z2640⟩⟩,⟨⟨(R u7 Z336 7),(R Z4311 u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1143 7),Z5271,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1997 7),Z5841,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2949 121),(R Z7832 u99 99),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z526,(R Z4745 u78 78),Z526,Z526⟩,⟨(R Z1366 u28 28),(R (R Z5412 u56 56) u120 120),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2240 u99 99) u108 108),Z6888,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,Z3333⟩,⟨⟨Z758,(R (R Z4865 u56 56) u120 120),Z758,Z758⟩,⟨Z1614,Z5633,Z1614,Z1614⟩,⟨Z2432,(R (R Z7130 u28 28) u99 99),Z2432,Z2432⟩,Z3572⟩⟩,⟨⟨⟨(R u84 (R u68 Z186 68) 84),Z3859,(R u84 (R u68 Z186 68) 84),(R u84 (R u68 Z186 68) 84)⟩,⟨(R u84 (R u68 Z1006 68) 84),(R (R (R Z5026 u56 56) u78 78) u120 120),(R u84 (R u68 Z1006 68) 84),(R u84 (R u68 Z1006 68) 84)⟩,⟨Z1871,Z5768,Z1871,Z1871⟩,⟨Z2694,(R Z7595 u28 28),Z2694,Z2694⟩⟩,⟨⟨Z387,(R (R Z4504 u56 56) u120 120),Z387,Z387⟩,⟨Z1184,Z5299,Z1184,Z1184⟩,⟨Z2067,(R (R (R Z5861 u56 56) u120 120) u127 127),Z2067,Z2067⟩,(R u57 Z3019 57)⟩,⟨⟨(R u68 Z574 68),Z4787,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1426,Z5460,Z1426,Z1426⟩,⟨(R u44 Z2257 44),Z6924,(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3420⟩,⟨⟨Z803,Z4885,Z803,Z803⟩,⟨Z1658,Z5663,Z1658,Z1658⟩,⟨Z2482,(R Z7255 u28 28),Z2482,Z2482⟩,Z3635⟩⟩,⟨⟨⟨Z269,Z4007,Z269,Z269⟩,⟨(R u93 Z1051 93),(R Z5052 u78 78),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1923,Z5790,Z1923,Z1923⟩,⟨Z2764,(R Z7738 u28 28),Z2764,Z2764⟩⟩,⟨⟨Z446,(R Z4619 u127 127),Z446,Z446⟩,⟨(R u57 Z1244 57),(R (R Z5349 u56 56) u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2102 57),Z6166,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R Z3069 u127 127)⟩,⟨⟨(R u93 Z644 93),Z4826,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u93 Z1476 93),Z5492,(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6965,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3456⟩,⟨⟨(R u65 Z854 65),(R Z4935 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1734,Z5688,Z1734,Z1734⟩,⟨(R u121 Z2541 121),(R Z7359 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3713,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z873,(R Z4947 u78 78),Z873,Z873⟩,⟨Z1741,Z5693,Z1741,Z1741⟩,⟨(R u121 Z2550 121),(R Z7413 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z292,(R Z4076 u78 78),Z292,Z292⟩,⟨(R u93 Z1064 93),(R (R Z5205 u56 56) u120 120),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u54 Z1934 54),Z5797,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z7743 u28 28),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨Z459,(R Z4647 u127 127),Z459,Z459⟩,⟨(R u121 Z1271 121),Z5357,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2121 121),Z6342,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R Z3118 u108 108)⟩,⟨⟨Z663,Z4833,Z663,Z663⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z5502 u127 127),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2332,(R (R Z6994 u28 28) u99 99),Z2332,Z2332⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3775,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z906 84),(R Z4991 u78 78),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1761,(R Z5716 u127 127),Z1761,Z1761⟩,⟨(R Z2611 u118 118),Z7458,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4243 u56 56) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1124 u118 118),Z5256,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z1976 u118 118),(R (R Z5820 u56 56) u120 120),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2864,(R Z7767 u28 28),Z2864,Z2864⟩⟩,⟨⟨Z493,(R Z4720 u127 127),Z493,Z493⟩,⟨Z1336,Z5383,Z1336,Z1336⟩,⟨Z2189,Z6594,Z2189,Z2189⟩,(R u126 Z3302 126)⟩,⟨⟨(R u7 Z725 7),Z4852,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1574 u29 29),Z5611,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2402,(R Z7075 u99 99),Z2402,Z2402⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3821,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z952 84),(R Z5012 u78 78),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1824,Z5748,Z1824,Z1824⟩,⟨(R Z2662 u99 99),(R Z7528 u28 28),(R Z2662 u99 99),(R Z2662 u99 99)⟩⟩,⟨⟨(R u7 Z344 7),Z4347,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1158 71),(R Z5276 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2019 71),(R Z5846 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2956 121)⟩,⟨⟨(R Z540 u67 67),Z4771,(R Z540 u67 67),(R Z540 u67 67)⟩,⟨Z1388,Z5443,Z1388,Z1388⟩,⟨(R u44 Z2246 44),Z6893,(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3376⟩,⟨⟨Z774,Z4870,Z774,Z774⟩,⟨Z1634,Z5639,Z1634,Z1634⟩,⟨Z2449,(R Z7153 u99 99),Z2449,Z2449⟩,Z3609⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3866,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1011 84),(R Z5036 u78 78),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1899,Z5775,Z1899,Z1899⟩,⟨Z2706,(R (R Z7690 u28 28) u99 99),Z2706,Z2706⟩⟩,⟨⟨(R u65 Z415 65),Z4532,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R Z5307 u56 56) u120 120),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R Z2079 u120 120),(R (R Z5869 u56 56) u120 120),(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u68 Z583 68),Z4792,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u84 Z1431 84),Z5469,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u44 Z2262 44),Z6931,(R u44 Z2262 44),(R u44 Z2262 44)⟩,Z3430⟩,⟨⟨(R Z808 u78 78),(R Z4893 u127 127),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R u65 Z1692 65),(R Z5671 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2495,Z7285,Z2495,Z2495⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3729,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z887 u20 20),(R Z4953 u78 78),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1749,(R (R Z5699 u56 56) u120 120),Z1749,Z1749⟩,⟨(R u54 Z2561 54),(R Z7427 u99 99),(R u54 Z2561 54),(R u54 Z2561 54)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4119 u78 78) u127 127),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1077,(R (R Z5219 u56 56) u120 120),Z1077,Z1077⟩,⟨Z1951,(R (R Z5804 u56 56) u120 120),Z1951,Z1951⟩,⟨(R u62 (R u54 Z2790 54) 62),(R (R Z7749 u28 28) u99 99),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨Z470,Z4668,Z470,Z470⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5365,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u121 Z2128 121),(R Z6422 u99 99),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R Z3123 u108 108)⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4838,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5587,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2342 u125 125),(R Z6999 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3498⟩⟩,⟨⟨⟨Z35,Z3787,Z35,Z35⟩,⟨Z910,(R Z4996 u78 78),Z910,Z910⟩,⟨Z1771,Z5726,Z1771,Z1771⟩,⟨Z2620,(R Z7469 u99 99),Z2620,Z2620⟩⟩,⟨⟨(R u71 Z325 71),Z4271,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1128 u118 118),Z5262,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1986 7),(R Z5831 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2875 u120 120) u127 127),Z7788,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨Z517,(R Z4734 u78 78),Z517,Z517⟩,⟨Z1340,Z5391,Z1340,Z1340⟩,⟨Z2202,Z6666,Z2202,Z2202⟩,Z3317⟩,⟨⟨(R u71 Z740 71),Z4857,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u93 Z1582 93),Z5618,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2415,Z7090,Z2415,Z2415⟩,Z3551⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3830,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 (R u68 Z999 68) 84),(R Z5016 u78 78),(R u84 (R u68 Z999 68) 84),(R u84 (R u68 Z999 68) 84)⟩,⟨(R u44 Z1835 44),Z5754,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2666,Z7587,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z364 71),Z4447,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1167 71),Z5286,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2052,(R (R (R Z5851 u56 56) u120 120) u127 127),Z2052,Z2052⟩,(R u121 Z2963 121)⟩,⟨⟨(R Z545 u67 67),Z4775,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1392,Z5450,Z1392,Z1392⟩,⟨(R u44 Z2250 44),Z6898,(R u44 Z2250 44),(R u44 Z2250 44)⟩,Z3384⟩,⟨⟨Z782,(R Z4875 u127 127),Z782,Z782⟩,⟨Z1646,(R (R Z5647 u56 56) u120 120),Z1646,Z1646⟩,⟨(R Z2453 u127 127),(R Z7217 u28 28),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3615⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3881,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 (R u68 Z1015 68) 84),(R Z5040 u78 78),(R u84 (R u68 Z1015 68) 84),(R u84 (R u68 Z1015 68) 84)⟩,⟨Z1905,(R (R Z5780 u56 56) u120 120),Z1905,Z1905⟩,⟨(R Z2713 u120 120),(R Z7695 u28 28),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u65 Z424 65),Z4548,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1219 84),(R Z5312 u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2083,Z6114,Z2083,Z2083⟩,(R u57 Z3034 57)⟩,⟨⟨(R Z595 u108 108),(R Z4798 u127 127),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u84 Z1435 84),Z5475,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u44 Z2266 44),Z6941,(R u44 Z2266 44),(R u44 Z2266 44)⟩,Z3446⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4902 u56 56) u120 120) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1704 65),Z5676,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2505 u108 108),Z7302,(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3739,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z895,(R Z4980 u78 78),Z895,Z895⟩,⟨Z1753,(R (R Z5705 u56 56) u120 120),Z1753,Z1753⟩,⟨(R u54 Z2579 54),(R Z7444 u28 28),(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨(R u7 Z305 7),Z4211,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u54 Z1089 54),Z5247,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1959,(R Z5810 u127 127),Z1959,Z1959⟩,⟨Z2839,(R Z7754 u28 28),Z2839,Z2839⟩⟩,⟨⟨Z482,(R (R Z4684 u56 56) u120 120),Z482,Z482⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5373,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6486,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u7 Z710 7),Z4843,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1539 126),Z5594,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2347 u125 125),(R Z7058 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3799,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z938 u20 20),(R Z5003 u78 78),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1789,(R (R Z5735 u56 56) u120 120),Z1789,Z1789⟩,⟨Z2634,Z7481,Z2634,Z2634⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4301 u56 56) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1137 7),(R Z5267 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1993 7),(R Z5837 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2946 57),(R Z7825 u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z522,(R Z4742 u78 78),Z522,Z522⟩,⟨(R Z1363 u28 28),Z5401,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2237 u99 99) u108 108),Z6885,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,Z3323⟩,⟨⟨(R u71 Z748 71),Z4861,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u93 Z1591 93),Z5623,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2428,Z7123,Z2428,Z2428⟩,Z3568⟩⟩,⟨⟨⟨(R u84 (R u68 Z183 68) 84),Z3840,(R u84 (R u68 Z183 68) 84),(R u84 (R u68 Z183 68) 84)⟩,⟨(R u84 Z1003 84),(R Z5022 u78 78),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u68 Z1860 68),Z5759,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2680,(R Z7591 u28 28),Z2680,Z2680⟩⟩,⟨⟨(R u71 Z368 71),Z4488,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1174 71),Z5294,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2057,Z5858,Z2057,Z2057⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u44 Z553 44),(R (R Z4781 u56 56) u120 120),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1423,Z5454,Z1423,Z1423⟩,⟨(R u44 Z2254 44),Z6919,(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3390⟩,⟨⟨Z791,(R Z4882 u127 127),Z791,Z791⟩,⟨Z1655,Z5656,Z1655,Z1655⟩,⟨Z2463,(R (R Z7250 u28 28) u99 99),Z2463,Z2463⟩,Z3620⟩⟩,⟨⟨⟨Z261,Z3886,Z261,Z261⟩,⟨(R Z1044 u29 29),(R Z5045 u78 78),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1920,(R (R Z5786 u56 56) u120 120),Z1920,Z1920⟩,⟨(R Z2745 u61 61),(R (R Z7734 u28 28) u99 99),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4579 u56 56) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1232 u120 120),Z5341,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u57 Z2095 57),Z6138,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z3058 121)⟩,⟨⟨(R Z625 u29 29),Z4807,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1439,Z5489,Z1439,Z1439⟩,⟨(R (R Z2316 u46 46) u61 61),Z6953,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3452⟩,⟨⟨(R u65 Z847 65),(R Z4927 u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1726,Z5680,Z1726,Z1726⟩,⟨(R u57 Z2518 57),Z7337,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z902 84),(R Z4986 u78 78),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1757,Z5710,Z1757,Z1757⟩,⟨Z2602,(R Z7450 u28 28),Z2602,Z2602⟩⟩,⟨⟨(R u7 Z315 7),Z4231,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1105,Z5252,Z1105,Z1105⟩,⟨(R Z1971 u118 118),(R (R (R Z5815 u56 56) u120 120) u127 127),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R Z2848 u56 56),(R Z7760 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R Z489 u78 78),(R (R Z4700 u56 56) u120 120),(R Z489 u78 78),(R Z489 u78 78)⟩,⟨Z1322,Z5377,Z1322,Z1322⟩,⟨(R Z2185 u108 108),(R (R Z6542 u28 28) u99 99),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3231⟩,⟨⟨(R u7 Z719 7),Z4847,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1559,Z5604,Z1559,Z1559⟩,⟨(R u126 Z2386 126),Z7063,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3521⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3806,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u84 Z944 84),(R Z5007 u78 78),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1819,Z5741,Z1819,Z1819⟩,⟨Z2643,Z7506,Z2643,Z2643⟩⟩,⟨⟨(R u7 Z337 7),Z4327,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1145 7),Z5272,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2007 71),(R Z5842 u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2951 121),Z7835,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z529,(R Z4746 u78 78),Z529,Z529⟩,⟨Z1370,(R (R Z5415 u56 56) u120 120),Z1370,Z1370⟩,⟨(R Z2241 u99 99),Z6889,(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3339⟩,⟨⟨Z761,Z4866,Z761,Z761⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5634,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2434,(R Z7132 u28 28),Z2434,Z2434⟩,Z3574⟩⟩,⟨⟨⟨(R u84 (R u68 Z187 68) 84),Z3860,(R u84 (R u68 Z187 68) 84),(R u84 (R u68 Z187 68) 84)⟩,⟨(R u84 Z1007 84),(R Z5027 u78 78),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1879,Z5770,Z1879,Z1879⟩,⟨Z2695,(R Z7596 u28 28),Z2695,Z2695⟩⟩,⟨⟨(R u1 Z389 1),(R Z4511 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1196,(R (R Z5300 u56 56) u120 120),Z1196,Z1196⟩,⟨Z2071,(R (R Z5863 u56 56) u120 120),Z2071,Z2071⟩,(R u57 Z3020 57)⟩,⟨⟨Z575,Z4788,Z575,Z575⟩,⟨Z1427,(R (R Z5461 u56 56) u120 120),Z1427,Z1427⟩,⟨(R u44 Z2258 44),(R Z6925 u99 99),(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3422⟩,⟨⟨Z804,(R (R Z4886 u56 56) u120 120),Z804,Z804⟩,⟨Z1659,Z5665,Z1659,Z1659⟩,⟨Z2484,(R Z7256 u28 28),Z2484,Z2484⟩,Z3641⟩⟩,⟨⟨⟨Z270,Z4027,Z270,Z270⟩,⟨Z1053,(R (R (R Z5054 u56 56) u78 78) u120 120),Z1053,Z1053⟩,⟨Z1924,Z5791,Z1924,Z1924⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7739 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z450,Z4627,Z450,Z450⟩,⟨(R u57 Z1245 57),Z5352,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2112 121),(R Z6194 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3071⟩,⟨⟨(R Z647 u78 78),Z4828,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u93 Z1481 93),(R Z5493 u127 127),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R Z2321 u61 61),(R Z6972 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3458⟩,⟨⟨(R u65 Z856 65),(R Z4940 u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1735,Z5689,Z1735,Z1735⟩,⟨(R u121 Z2542 121),Z7390,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3715,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z881,(R (R (R Z4949 u56 56) u78 78) u120 120),Z881,Z881⟩,⟨Z1743,Z5694,Z1743,Z1743⟩,⟨(R u121 Z2551 121),(R Z7416 u99 99),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4079 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u93 Z1067 93),Z5206,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z1937,(R (R Z5799 u56 56) u120 120),Z1937,Z1937⟩,⟨(R u62 (R u54 Z2780 54) 62),(R Z7745 u28 28),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨Z462,Z4651,Z462,Z462⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R Z5360 u56 56) u120 120),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u121 Z2123 121),(R Z6362 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3119⟩,⟨⟨(R Z673 u30 30),(R (R Z4835 u56 56) u120 120),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R (R u93 Z1496 93) u125 125),(R (R Z5503 u56 56) u120 120),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2334,(R Z6995 u28 28),Z2334,Z2334⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3776,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z907,(R Z4992 u78 78),Z907,Z907⟩,⟨Z1762,Z5718,Z1762,Z1762⟩,⟨(R Z2612 u118 118),(R Z7461 u99 99),(R Z2612 u118 118),(R Z2612 u118 118)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4244 u56 56) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1125 u118 118),Z5258,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1977,Z5821,Z1977,Z1977⟩,⟨(R (R Z2872 u120 120) u127 127),(R Z7768 u28 28),(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨Z503,(R (R Z4723 u56 56) u120 120),Z503,Z503⟩,⟨Z1337,Z5384,Z1337,Z1337⟩,⟨(R u44 Z2194 44),Z6622,(R u44 Z2194 44),(R u44 Z2194 44)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u71 Z733 71),Z4853,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1579 u29 29),Z5613,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2404,Z7077,Z2404,Z2404⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3823,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z958,(R Z5013 u78 78),Z958,Z958⟩,⟨(R u44 Z1826 44),(R Z5749 u127 127),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R Z2663 u99 99),(R Z7529 u28 28),(R Z2663 u99 99),(R Z2663 u99 99)⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R (R Z4359 u56 56) u120 120),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R u71 Z1161 71),Z5278,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2023 71),(R (R Z5847 u56 56) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z2957 121)⟩,⟨⟨(R Z541 u67 67),Z4772,(R Z541 u67 67),(R Z541 u67 67)⟩,⟨Z1389,Z5444,Z1389,Z1389⟩,⟨(R u44 Z2247 44),(R Z6894 u99 99),(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3378⟩,⟨⟨Z777,Z4871,Z777,Z777⟩,⟨Z1638,(R (R Z5640 u56 56) u120 120),Z1638,Z1638⟩,⟨(R Z2450 u127 127),Z7165,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3612⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3868,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 (R u68 Z1012 68) 84),(R Z5037 u78 78),(R u84 (R u68 Z1012 68) 84),(R u84 (R u68 Z1012 68) 84)⟩,⟨Z1900,(R (R Z5776 u56 56) u120 120),Z1900,Z1900⟩,⟨(R u84 Z2707 84),(R Z7691 u28 28),(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u65 Z418 65),Z4540,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1208 u20 20) u56 56),Z5308,(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R Z2080 u120 120),(R (R (R Z5870 u56 56) u120 120) u127 127),(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u57 Z3031 57)⟩,⟨⟨Z584,Z4793,Z584,Z584⟩,⟨Z1432,(R (R Z5470 u56 56) u120 120),Z1432,Z1432⟩,⟨(R u44 Z2263 44),(R Z6936 u28 28),(R u44 Z2263 44),(R u44 Z2263 44)⟩,Z3441⟩,⟨⟨Z809,(R (R Z4895 u56 56) u120 120),Z809,Z809⟩,⟨(R u65 Z1694 65),Z5672,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2501 u108 108),(R Z7297 u28 28),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3732,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z891 84),(R Z4956 u78 78),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1750,(R (R Z5702 u56 56) u120 120),Z1750,Z1750⟩,⟨(R u54 Z2567 54),(R Z7437 u99 99),(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨(R Z298 u78 78),Z4191,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1079,Z5237,Z1079,Z1079⟩,⟨Z1954,(R Z5806 u127 127),Z1954,Z1954⟩,⟨(R u62 (R u54 Z2792 54) 62),(R (R Z7751 u28 28) u99 99),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨Z476,(R Z4671 u127 127),Z476,Z476⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5366,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2136,Z6442,Z2136,Z2136⟩,(R u126 Z3200 126)⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4839,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5588,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R Z2344 u125 125),(R Z7000 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3789,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z915,(R Z4998 u78 78),Z915,Z915⟩,⟨Z1773,(R (R Z5729 u56 56) u120 120),Z1773,Z1773⟩,⟨Z2623,(R Z7472 u99 99),Z2623,Z2623⟩⟩,⟨⟨(R u71 Z326 71),Z4275,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1129,Z5264,Z1129,Z1129⟩,⟨(R u7 Z1987 7),(R (R Z5832 u56 56) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7798 u99 99),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z518,(R Z4735 u78 78),Z518,Z518⟩,⟨Z1341,(R (R Z5394 u56 56) u120 120),Z1341,Z1341⟩,⟨Z2207,Z6682,Z2207,Z2207⟩,Z3318⟩,⟨⟨(R u71 Z742 71),(R Z4858 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1584,Z5619,Z1584,Z1584⟩,⟨Z2417,(R Z7097 u28 28),Z2417,Z2417⟩,Z3563⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3833,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1000 84),(R Z5017 u78 78),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R Z1841 u4 4),Z5755,(R Z1841 u4 4),(R Z1841 u4 4)⟩,⟨Z2668,(R Z7588 u28 28),Z2668,Z2668⟩⟩,⟨⟨(R u71 (R u68 Z365 68) 71),(R (R Z4459 u56 56) u120 120),(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨(R u71 Z1169 71),(R (R Z5289 u56 56) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2053 u56 56),(R Z5852 u127 127),(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z546,Z4777,Z546,Z546⟩,⟨Z1393,(R (R Z5451 u56 56) u120 120),Z1393,Z1393⟩,⟨(R u44 Z2251 44),Z6899,(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3385⟩,⟨⟨Z783,Z4876,Z783,Z783⟩,⟨Z1652,(R (R Z5650 u56 56) u120 120),Z1652,Z1652⟩,⟨Z2454,Z7232,Z2454,Z2454⟩,Z3616⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3882,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 (R u68 Z1016 68) 84),(R (R Z5041 u78 78) u127 127),(R u84 (R u68 Z1016 68) 84),(R u84 (R u68 Z1016 68) 84)⟩,⟨Z1911,(R (R Z5783 u56 56) u120 120),Z1911,Z1911⟩,⟨Z2719,(R Z7696 u28 28),Z2719,Z2719⟩⟩,⟨⟨(R u65 Z427 65),(R Z4551 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1220 84),Z5316,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u57 Z2086 57),Z6118,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z3046 121)⟩,⟨⟨Z599,Z4802,Z599,Z599⟩,⟨Z1436,Z5477,Z1436,Z1436⟩,⟨(R u44 Z2267 44),Z6944,(R u44 Z2267 44),(R u44 Z2267 44)⟩,Z3447⟩,⟨⟨(R u1 Z823 1),(R Z4924 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1706 u99 99),(R (R Z5677 u56 56) u120 120),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R Z2506 u108 108),Z7305,(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3741,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z897,(R Z4981 u78 78),Z897,Z897⟩,⟨Z1754,(R (R (R Z5706 u56 56) u120 120) u127 127),Z1754,Z1754⟩,⟨(R Z2584 u58 58),(R (R Z7446 u28 28) u99 99),(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u7 Z308 7),Z4212,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u54 Z1092 54),Z5248,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z1963,(R (R Z5811 u56 56) u120 120),Z1963,Z1963⟩,⟨Z2840,(R Z7756 u28 28),Z2840,Z2840⟩⟩,⟨⟨Z486,(R Z4691 u127 127),Z486,Z486⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5374,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2171,(R Z6494 u28 28),Z2171,Z2171⟩,(R u126 Z3206 126)⟩,⟨⟨(R u7 Z713 7),Z4844,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 Z1541 126),(R (R Z5595 u56 56) u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2377 126),Z7060,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3800,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z940 u20 20),(R Z5004 u78 78),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1790,Z5736,Z1790,Z1790⟩,⟨Z2635,Z7486,Z2635,Z2635⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z4303 u56 56) u120 120),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u7 Z1139 7),Z5268,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1995 7),Z5839,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2947 57),(R Z7830 u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z523,(R Z4743 u78 78),Z523,Z523⟩,⟨(R Z1364 u28 28),(R (R Z5405 u56 56) u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2238 u108 108),Z6886,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3325⟩,⟨⟨(R u71 Z749 71),Z4862,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1604 u127 127),(R (R Z5629 u56 56) u120 120),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2429,(R Z7128 u28 28),Z2429,Z2429⟩,Z3569⟩⟩,⟨⟨⟨(R u84 (R u68 Z184 68) 84),Z3854,(R u84 (R u68 Z184 68) 84),(R u84 (R u68 Z184 68) 84)⟩,⟨(R u84 (R u68 Z1004 68) 84),(R Z5023 u78 78),(R u84 (R u68 Z1004 68) 84),(R u84 (R u68 Z1004 68) 84)⟩,⟨(R u68 Z1863 68),(R Z5760 u127 127),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R (R Z2689 u20 20) u56 56),(R Z7592 u28 28),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4501 u56 56) u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1175 71),(R (R Z5295 u56 56) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2058,(R Z5859 u127 127),Z2058,Z2058⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u44 Z559 44),Z4782,(R u44 Z559 44),(R u44 Z559 44)⟩,⟨Z1424,Z5457,Z1424,Z1424⟩,⟨(R u44 Z2255 44),Z6920,(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3413⟩,⟨⟨Z794,Z4883,Z794,Z794⟩,⟨Z1656,Z5659,Z1656,Z1656⟩,⟨(R u44 Z2472 44),(R Z7252 u28 28),(R u44 Z2472 44),(R u44 Z2472 44)⟩,Z3632⟩⟩,⟨⟨⟨Z267,(R Z3898 u78 78),Z267,Z267⟩,⟨Z1046,(R (R (R Z5048 u56 56) u78 78) u120 120),Z1046,Z1046⟩,⟨Z1921,(R (R (R Z5787 u56 56) u120 120) u127 127),Z1921,Z1921⟩,⟨Z2758,(R Z7735 u28 28),Z2758,Z2758⟩⟩,⟨⟨Z436,(R Z4587 u127 127),Z436,Z436⟩,⟨Z1235,Z5342,Z1235,Z1235⟩,⟨(R u57 Z2097 57),(R Z6142 u99 99),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u93 Z637 93),Z4809,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u84 Z1440 84),Z5490,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6958,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3454⟩,⟨⟨(R u65 Z849 65),(R Z4930 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1729,(R (R Z5684 u56 56) u120 120),Z1729,Z1729⟩,⟨(R u121 Z2535 121),(R Z7356 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3757,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z903 84),(R (R (R Z4988 u56 56) u78 78) u120 120),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1758,Z5711,Z1758,Z1758⟩,⟨(R Z2607 u118 118),(R Z7451 u28 28),(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨(R u7 Z316 7),Z4232,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1108,Z5253,Z1108,Z1108⟩,⟨(R Z1973 u118 118),(R Z5816 u127 127),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R Z2849 u56 56),(R Z7761 u28 28),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨Z490,(R (R Z4709 u56 56) u120 120),Z490,Z490⟩,⟨Z1326,(R (R Z5379 u56 56) u120 120),Z1326,Z1326⟩,⟨(R Z2186 u108 108),(R Z6546 u28 28),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u7 Z720 7),(R Z4848 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1560,(R (R Z5605 u56 56) u120 120),Z1560,Z1560⟩,⟨(R u126 Z2388 126),Z7066,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3524⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3808,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u84 Z945 84),(R Z5008 u78 78),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u44 Z1820 44),(R Z5742 u127 127),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2644,(R Z7523 u28 28),Z2644,Z2644⟩⟩,⟨⟨(R u7 Z338 7),Z4331,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1146 7),Z5273,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2012 71),Z5843,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2952 121),Z7846,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z532,(R (R (R Z4748 u56 56) u78 78) u120 120),Z532,Z532⟩,⟨Z1373,(R (R (R Z5416 u56 56) u120 120) u127 127),Z1373,Z1373⟩,⟨(R u44 Z2243 44),Z6890,(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3372⟩,⟨⟨Z770,(R Z4867 u127 127),Z770,Z770⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5635 u56 56) u120 120),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2438,(R Z7135 u28 28),Z2438,Z2438⟩,Z3575⟩⟩,⟨⟨⟨(R u68 (R Z189 u67 67) 68),Z3861,(R u68 (R Z189 u67 67) 68),(R u68 (R Z189 u67 67) 68)⟩,⟨(R u84 (R u68 Z1008 68) 84),(R Z5030 u78 78),(R u84 (R u68 Z1008 68) 84),(R u84 (R u68 Z1008 68) 84)⟩,⟨Z1893,(R (R Z5771 u56 56) u120 120),Z1893,Z1893⟩,⟨(R u84 Z2696 84),(R (R Z7645 u28 28) u99 99),(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u1 Z392 1),Z4515,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1203 u20 20),Z5301,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2074,(R (R Z5866 u56 56) u120 120),Z2074,Z2074⟩,(R u57 Z3021 57)⟩,⟨⟨(R u68 Z577 68),Z4789,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u84 Z1428 84),Z5464,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u44 Z2259 44),Z6926,(R u44 Z2259 44),(R u44 Z2259 44)⟩,Z3424⟩,⟨⟨(R Z805 u78 78),Z4887,(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R u1 Z1663 1),Z5666,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2488,(R Z7258 u99 99),Z2488,Z2488⟩,Z3642⟩⟩,⟨⟨⟨Z271,(R (R Z4037 u56 56) u120 120),Z271,Z271⟩,⟨(R u93 Z1054 93),(R (R (R (R Z5055 u56 56) u78 78) u120 120) u127 127),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1925,(R (R Z5793 u56 56) u120 120),Z1925,Z1925⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7740 u28 28),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z452,Z4628,Z452,Z452⟩,⟨(R u121 Z1265 121),Z5353,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2115 121),Z6202,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨Z653,Z4829,Z653,Z653⟩,⟨(R u93 Z1485 93),Z5495,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2323,Z6980,Z2323,Z2323⟩,Z3469⟩,⟨⟨Z859,(R Z4942 u78 78),Z859,Z859⟩,⟨Z1736,(R (R Z5690 u56 56) u120 120),Z1736,Z1736⟩,⟨(R u121 Z2544 121),(R Z7404 u99 99),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3696⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32110 ok32110)
