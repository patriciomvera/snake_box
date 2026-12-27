import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s16366 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 963875880487796800) (lf 155653) (lf 155653)) (lf 11879620745) (lf 66526426767385) (lf 702645113813434392)) (node (node (lf 1187979) (lf 91268592222216) (lf 1187979) (lf 1187979)) (lf 99517749035156) (lf 7181492323) (lf 15436177510)) (node (node (lf 100615582834835) (lf 122056528871456) (lf 100615582834835) (lf 100615582834835)) (lf 13490495683) (lf 16712130775) (lf 85765799641116)) (node (node (lf 2214846487) (lf 118760544075846) (lf 2214846487) (lf 2214846487)) (lf 5302214727) (lf 3359031) (lf 12080070708))) (node (node (node (lf 1597603) (lf 126458199326806) (lf 1597603) (lf 1597603)) (lf 26941055131661) (lf 1794139) (lf 360459)) (node (node (lf 2214731789) (lf 118756383326216) (lf 2214731789) (lf 2214731789)) (lf 1107989974220161174) (lf 1108016365720846534) (lf 1035951068926492768)) (node (node (lf 48930482233367) (lf 104465013653546) (lf 48930482233367) (lf 48930482233367)) (lf 127008023109831) (lf 210014640652382) (lf 119857237147676)) (node (lf 35736342732825) (lf 12396644407632502259728) (lf 3211591) (lf 864791188308705334))) (node (node (node (lf 11074183301) (lf 868452) (lf 11074183301) (lf 11074183301)) (lf 11745452199) (lf 6510338135) (lf 100064618692662)) (node (node (lf 1204243) (lf 91269397528596) (lf 1204243) (lf 1204243)) (lf 106115691372703) (lf 16040902830) (lf 7084369463003828371480)) (node (node (lf 119307817394313) (lf 108864402407486) (lf 119307817394313) (lf 119307817394313)) (lf 48933703852041) (lf 3178765) (lf 105557411708972)) (node (lf 7084274890716363292816) (lf 14698569923) (lf 3391851) (lf 12214730806))) (node (node (node (lf 13490069641) (lf 1008926170815397978) (lf 13490069641) (lf 13490069641)) (lf 3959857203) (lf 6510338129) (lf 1116998269764829248)) (node (node (lf 29139004497941) (lf 122055857782806) (lf 29139004497941) (lf 29139004497941)) (lf 106115624206496) (lf 2023603) (lf 10201464856)) (node (node (lf 1286173) (lf 1769560) (lf 1286173) (lf 1286173)) (lf 120410416439491) (lf 3227943) (lf 16643981356)) (node (lf 12148056227) (lf 9076798002144061571270) (lf 3424633) (lf 917562)))) (node (node (node (node (lf 1106053) (lf 123158724870216) (lf 1106053) (lf 1106053)) (lf 11141415048) (lf 136903762043081) (lf 10200743947)) (node (node (lf 1695889) (lf 108860778528776) (lf 1695889) (lf 1695889)) (lf 11437260579116744491030) (lf 55531981545509) (lf 1138800)) (node (node (lf 118209782145171) (lf 93469494558756) (lf 118209782145171) (lf 118209782145171)) (lf 56630687899719) (lf 16577650871) (lf 85769020866588)) (node (node (lf 6375858207) (lf 130855440597066) (lf 6375858207) (lf 6375858207)) (lf 14027448523) (lf 3391803) (lf 109963242962996))) (node (node (node (lf 2483101701) (lf 123159932829786) (lf 2483101701) (lf 2483101701)) (lf 1351104630041640972) (lf 6107586587) (lf 12080701492)) (node (node (lf 3288604689) (lf 96766418878476) (lf 3288604689) (lf 3288604689)) (lf 1414164371814629418) (lf 1108016365720617126) (lf 1117019160485757030)) (node (node (lf 48930482233353) (lf 107763548586026) (lf 48930482233353) (lf 48930482233353)) (lf 8486466157489772093574) (lf 3227907) (lf 10469851164)) (node (lf 106113677910173) (lf 15101206729) (lf 3490135) (lf 100062672142390))) (node (node (node (lf 188423) (lf 15435956326) (lf 188423) (lf 188423)) (lf 16040583343) (lf 123710025195735) (lf 1105978)) (node (node (lf 1812127763) (lf 118757188632596) (lf 1812127763) (lf 1812127763)) (lf 105565935485086) (lf 62129856716849) (lf 10201022488)) (node (node (lf 972865490711134344) (lf 130854635290686) (lf 972865490711134344) (lf 972865490711134344)) (lf 119310502125705) (lf 3293455) (lf 7516667948)) (node (lf 2617548835) (lf 52232775721043) (lf 3285391) (lf 1008906379606097974))) (node (node (node (lf 221195) (lf 1117012562409193562) (lf 221195) (lf 221195)) (lf 12148170915) (lf 123710025179297) (lf 109960491778120)) (node (node (lf 99516339658901) (lf 118757322850326) (lf 99516339658901) (lf 99516339658901)) (lf 5033746499) (lf 135255098540210) (lf 963853889852588056)) (node (node (lf 1946378261) (lf 1949806) (lf 1946378261) (lf 1946378261)) (lf 14027415693) (lf 3309867) (lf 119853881704492)) (node (lf 10846928735012479320070) (lf 9076798002144061472918) (lf 3539321) (lf 1035947767908483130)))) (node (node (node (node (lf 1597573) (lf 136352864600136) (lf 1597573) (lf 1597573)) (lf 58827831894059) (lf 123709622395033) (lf 83572212662296)) (node (node (lf 1302663) (lf 122054918258696) (lf 1302663) (lf 1302663)) (lf 11437512784544503480342) (lf 195719848296484) (lf 16644137080)) (node (node (lf 7896026202252887867526) (lf 1359910) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 113812943986883) (lf 25233924214) (lf 98966515908636)) (node (node (lf 14966595743) (lf 130856380121176) (lf 14966595743) (lf 14966595743)) (lf 13893198023) (lf 3244351) (lf 12080414772))) (node (node (node (lf 4630683653) (lf 14630649946) (lf 4630683653) (lf 4630683653)) (lf 3154468903) (lf 122060489244826) (lf 864791193073483830)) (node (node (lf 10805715085) (lf 108861046964236) (lf 10805715085) (lf 10805715085)) (lf 35738356244535) (lf 1630363545429098538) (lf 10200907800)) (node (node (lf 84122774184073) (lf 130853293113386) (lf 84122774184073) (lf 84122774184073)) (lf 48933166964805) (lf 3449251) (lf 12080021548)) (node (lf 123708011454623) (lf 1008921229322158224) (lf 3391845) (lf 864791191127326774))) (node (node (node (lf 1237127) (lf 16643981424) (lf 1237127) (lf 1237127)) (lf 62126769446929) (lf 122610245099727) (lf 9060614202)) (node (node (lf 12013707411) (lf 130851816718356) (lf 12013707411) (lf 12013707411)) (lf 35738356162593) (lf 202317723467824) (lf 109961363914776)) (node (node (lf 85232590831888008332066826) (lf 1605700) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 936859236700815496) (lf 3424537) (lf 13422362668)) (node (lf 11476983971) (lf 119311441748167) (lf 3457393) (lf 105560230330426))) (node (node (node (lf 1269899) (lf 1117019159478976612) (lf 1269899) (lf 1269899)) (lf 1482805) (lf 1013431976446263456) (lf 14362435670)) (node (node (lf 702645114753925252) (lf 107762474844186) (lf 702645114753925252) (lf 702645114753925252)) (lf 15235326147) (lf 8121147479) (lf 1008889886931681304)) (node (node (lf 88521223397517) (lf 108864805060676) (lf 88521223397517) (lf 88521223397517)) (lf 1712325) (lf 3522861) (lf 136347495727148)) (node (lf 15503515811) (lf 66526963769431) (lf 3359103) (lf 117660629778496)))) (node (node (node (node (lf 1204363) (lf 109958679838792) (lf 1204363) (lf 1204363)) (lf 95668988559498) (lf 1008925627905540248) (lf 1116976279532273688)) (node (node (lf 1695903) (lf 107761266884616) (lf 1695903) (lf 1695903)) (lf 135802505322663) (lf 13208400242012121219110) (lf 1035947770123173978)) (node (node (lf 18143619768341) (lf 114360350015526) (lf 18143619768341) (lf 18143619768341)) (lf 127007486189767) (lf 2040054) (lf 105563585773596)) (node (lf 12819095703) (lf 16040845519) (lf 3473729) (lf 136351522422836))) (node (node (node (lf 11074084997) (lf 15033253984) (lf 11074084997) (lf 11074084997)) (lf 7449600047) (lf 745501) (lf 12214951990)) (node (node (lf 14026940553) (lf 84672327663636) (lf 14026940553) (lf 14026940553)) (lf 4228341815) (lf 7584211051) (lf 810731499703140376)) (node (node (lf 119307280507017) (lf 108863462883376) (lf 119307280507017) (lf 119307280507017)) (lf 48933166964745) (lf 3383707) (lf 100059450884140)) (node (lf 123708011454621) (lf 12470404365078690807826) (lf 3408231) (lf 123157516910646))) (node (node (node (lf 9739988966106397196292) (lf 1008923971792142422) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 12953460881) (lf 1008928926708908190) (lf 12885426187)) (node (node (lf 14161207443) (lf 107762206408726) (lf 14161207443) (lf 14161207443)) (lf 106115691323553) (lf 679987) (lf 123155503644696)) (node (node (lf 711654513434574986) (lf 1654858) (lf 711654513434574986) (lf 711654513434574986)) (lf 1663051) (lf 3211553) (lf 819244)) (node (lf 1351717) (lf 122610110881943) (lf 3424627) (lf 15033172026))) (node (node (node (lf 9887580933094851559428) (lf 81372987424776) (lf 9887580933094851559428) (lf 9887580933094851559428)) (lf 99517816152213) (lf 1859683) (lf 1106020)) (node (node (lf 810733705035423876) (lf 104464342564896) (lf 810733705035423876) (lf 810733705035423876)) (lf 14161633475) (lf 974903) (lf 9150620972045170425880)) (node (node (lf 86321998758028) (lf 122058944790596) (lf 86321998758028) (lf 86321998758028)) (lf 1695823) (lf 3391797) (lf 7517061164)) (node (lf 8486322024707295297670) (lf 66526426882073) (lf 3473791) (lf 126456722931776))))) (node (node (node (node (node (lf 286725) (lf 981890278594658368) (lf 286725) (lf 286725)) (lf 96768164659336) (lf 123709622509769) (lf 83571943768088)) (node (node (lf 1187975) (lf 93467615510536) (lf 1187975) (lf 1187975)) (lf 12148048020) (lf 15504007363) (lf 868363)) (node (node (lf 100615985504407) (lf 1310752) (lf 100615985504407) (lf 100615985504407)) (lf 13490495621) (lf 16712130743) (lf 864776894657429532)) (node (node (lf 6375612447) (lf 122059079008326) (lf 6375612447) (lf 6375612447)) (lf 7449731147) (lf 3424567) (lf 98963563167796))) (node (node (node (lf 7158066364012550996100) (lf 14362165334) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 24741897609229) (lf 6376087627) (lf 1138732)) (node (node (lf 3288473613) (lf 130851011411976) (lf 3288473613) (lf 3288473613)) (lf 1107986125593821334) (lf 1108016365720846502) (lf 123154631360608)) (node (node (lf 48929945346057) (lf 1392682) (lf 48929945346057) (lf 48929945346057)) (lf 7896134315035445444742) (lf 210014640652350) (lf 123155772080156)) (node (lf 87046200935750735069642768) (lf 14027448521) (lf 3293511) (lf 12214288438))) (node (node (node (lf 13221666949) (lf 917604) (lf 13221666949) (lf 13221666949)) (lf 12819226795) (lf 6376087639) (lf 100064618741814)) (node (node (lf 1543675923) (lf 93468420816916) (lf 1543675923) (lf 1543675923)) (lf 864796144030826654) (lf 131407076245678) (lf 100065759117336)) (node (node (lf 720660063086346376) (lf 114361960628286) (lf 720660063086346376) (lf 720660063086346376)) (lf 110514274869385) (lf 3195149) (lf 475180)) (node (lf 8264866511433774596240) (lf 14698569875) (lf 3441003) (lf 136351656640566))) (node (node (node (lf 13490135177) (lf 9150593986731289870426) (lf 13490135177) (lf 13490135177)) (lf 3959873587) (lf 6510338081) (lf 13422878792)) (node (node (lf 29138736029701) (lf 1228822) (lf 29138736029701) (lf 29138736029701)) (lf 12953452704) (lf 1859795) (lf 136349643374616)) (node (node (lf 18143888236565) (lf 130856380121176) (lf 18143888236565) (lf 18143888236565)) (lf 981897982089117834) (lf 3309863) (lf 117654858416172)) (node (lf 12148056197) (lf 8191327264458147414166) (lf 3449251) (lf 16643981370)))) (node (node (node (node (lf 1138821) (lf 13422592072) (lf 1138821) (lf 1138821)) (lf 11812520072) (lf 119311441666201) (lf 10201686040)) (node (node (lf 1302667) (lf 111059801817096) (lf 1302667) (lf 1302667)) (lf 11437512784544503578662) (lf 195719848542276) (lf 16643981319)) (node (node (lf 118209782210711) (lf 96768029491236) (lf 118209782210711) (lf 118209782210711)) (lf 98530627489893313900199942) (lf 1117028512710705334) (lf 85769423519772)) (node (node (lf 10805829787) (lf 118761215164496) (lf 10805829787) (lf 10805829787)) (lf 14027448519) (lf 3440955) (lf 117659824472116))) (node (node (node (lf 4630585349) (lf 14630551642) (lf 4630585349) (lf 4630585349)) (lf 1351106279510409228) (lf 6107521051) (lf 12080021515)) (node (node (lf 5436088337) (lf 108861046964236) (lf 5436088337) (lf 5436088337)) (lf 1414164371814629402) (lf 9076870067985174806694) (lf 136348770959466)) (node (node (lf 10330573015638421454868) (lf 108863060230186) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 8486466157489704943750) (lf 3260675) (lf 10469900316)) (node (lf 123705863954589) (lf 14027399313) (lf 3318163) (lf 105565330604086))) (node (node (node (lf 319495) (lf 136354877866086) (lf 319495) (lf 319495)) (lf 1450033) (lf 123710025195727) (lf 475147)) (node (node (lf 5570224147) (lf 1212436) (lf 5570224147) (lf 5570224147)) (lf 864796144030826654) (lf 202317723713616) (lf 963853888912834584)) (node (node (lf 972865490711117960) (lf 108864805060676) (lf 972865490711117960) (lf 972865490711117960)) (lf 114912455598217) (lf 3162391) (lf 12885426220)) (node (lf 2885984291) (lf 52232775721031) (lf 3375473) (lf 12885426234))) (node (node (node (lf 352267) (lf 1117012562409242714) (lf 352267) (lf 352267)) (lf 12148170899) (lf 123710025113761) (lf 109960491827272)) (node (node (lf 99516071190661) (lf 8781650060673777647638) (lf 99516071190661) (lf 99516071190661)) (lf 13356277955) (lf 2023543) (lf 963853890255241240)) (node (node (lf 18143888187405) (lf 108864402407486) (lf 18143888187405) (lf 18143888187405)) (lf 1663173) (lf 3375405) (lf 119854284357676)) (node (lf 10847144907794593103878) (lf 9076798001593970114710) (lf 3187075) (lf 1117012562409111610)))) (node (node (node (node (lf 1204359) (lf 109958277136456) (lf 1204359) (lf 1204359)) (lf 90067113590792198824411146) (lf 136904298930329) (lf 1035911486239457304)) (node (node (lf 1433735) (lf 1114120) (lf 1433735) (lf 1433735)) (lf 105015642841255) (lf 1892455) (lf 981902375571374166)) (node (node (lf 7896026205551489900678) (lf 130853024677926) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 118210990497987) (lf 206716307161176) (lf 819740897981153308)) (node (node (lf 10671579287) (lf 130856782774366) (lf 10671579287) (lf 10671579287)) (lf 14966972619) (lf 3375425) (lf 126455917625396))) (node (node (node (lf 4630814725) (lf 136354072559706) (lf 4630814725) (lf 4630814725)) (lf 7449468971) (lf 122060489179290) (lf 900819990092513334)) (node (node (lf 11879456909) (lf 130851279847436) (lf 11879456909) (lf 11879456909)) (lf 4362592315) (lf 1630361895557480490) (lf 963853888912719896)) (node (node (lf 119307280507029) (lf 122057602613296) (lf 119307280507029) (lf 119307280507029)) (lf 40136939708425) (lf 3482023) (lf 981883680853491756)) (node (lf 106113677893785) (lf 1728595) (lf 3424613) (lf 109963377180726))) (node (node (node (lf 1368199) (lf 981902373625217110) (lf 1368199) (lf 1368199)) (lf 11215908654132681342992) (lf 122610245099679) (lf 136348502523962)) (node (node (lf 14161191059) (lf 87970996813846) (lf 14161191059) (lf 14161191059)) (lf 175926223028272) (lf 974947) (lf 7896107267041817853976)) (node (node (lf 120407194837147) (lf 114362497499206) (lf 120407194837147) (lf 120407194837147)) (lf 972888033719779464) (lf 3490073) (lf 14362001452)) (node (lf 12013887651) (lf 119311441748119) (lf 3482023) (lf 13422362682))) (node (node (node (lf 1400971) (lf 1117019159479009382) (lf 1400971) (lf 1400971)) (lf 169328347856932) (lf 123709958062240) (lf 14630838362)) (node (node (lf 810733705035423890) (lf 114359544709146) (lf 810733705035423890) (lf 810733705035423890)) (lf 13624729795) (lf 8121147447) (lf 83569998069784)) (node (node (lf 88521223348365) (lf 111063828348996) (lf 88521223348365) (lf 88521223348365)) (lf 1712269) (lf 3178801) (lf 126450951569452)) (node (lf 12282355879) (lf 53332287348761) (lf 3383707) (lf 119859653066816)))) (node (node (node (node (lf 1597579) (lf 119861129461846) (lf 1597579) (lf 1597579)) (lf 11678343306) (lf 1117015867454570648) (lf 10470088732)) (node (node (lf 1695919) (lf 108860778528776) (lf 1695919) (lf 1695919)) (lf 135802505322647) (lf 131407143526599) (lf 119856096428122)) (node (node (lf 13745439023113) (lf 122056931524646) (lf 13745439023113) (lf 13745439023113)) (lf 127008023060679) (lf 16712122584) (lf 109961632350236)) (node (lf 14966579351) (lf 8781650092566125297862) (lf 3522881) (lf 981883681524891700))) (node (node (node (lf 13221568645) (lf 15033303136) (lf 13221568645) (lf 13221568645)) (lf 11879702699) (lf 794653) (lf 963870384875814966)) (node (node (lf 11879587985) (lf 87970862596116) (lf 11879587985) (lf 11879587985)) (lf 4228309039) (lf 7584211047) (lf 98966247473176)) (node (node (lf 88520954912905) (lf 118759067680816) (lf 88520954912905) (lf 88520954912905)) (lf 48933703852101) (lf 3178761) (lf 864791188308672556)) (node (lf 123705863905425) (lf 14698602707) (lf 3424615) (lf 12214632502))) (node (node (node (lf 9740205138888510980100) (lf 9150593984532266614870) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 105564995960976) (lf 1008928926440472734) (lf 963875882433953856)) (node (node (lf 12013756563) (lf 108861718052886) (lf 12013756563) (lf 12013756563)) (lf 12953567408) (lf 1666396739890462770) (lf 10201366552)) (node (node (lf 8043492070650799079562) (lf 1704016) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 13893198019) (lf 3244321) (lf 15435874348)) (node (lf 55528894275619) (lf 135804250415303) (lf 3252619) (lf 819258))) (node (node (node (lf 10537279629) (lf 82472499068936) (lf 10537279629) (lf 10537279629)) (lf 12148162724) (lf 6913040483) (lf 819211)) (node (node (lf 47832447000599) (lf 107762877497376) (lf 47832447000599) (lf 47832447000599)) (lf 15235375299) (lf 7986798647) (lf 83570400772120)) (node (node (lf 87971467526284) (lf 130855037943876) (lf 87971467526284) (lf 87971467526284)) (lf 5436465227) (lf 3424565) (lf 136347495825452)) (node (lf 11879637157) (lf 66526963769417) (lf 3506559) (lf 12885770304))))) (node (node (node (node (node (lf 286739) (lf 105560230625344) (lf 286739) (lf 286739)) (lf 11812520100) (lf 136904298930391) (lf 819738704125280280)) (node (node (lf 1302673) (lf 104462731952136) (lf 1302673) (lf 1302673)) (lf 1499191) (lf 15504007331) (lf 1138794)) (node (node (lf 118208171548823) (lf 130852622024736) (lf 118208171548823) (lf 118208171548823)) (lf 109964384813188) (lf 16577781975) (lf 10469343260)) (node (node (lf 2080595991) (lf 130855172161606) (lf 2080595991) (lf 2080595991)) (lf 7449731143) (lf 3522871) (lf 105565196386356))) (node (node (node (lf 872488965) (lf 14362214486) (lf 872488965) (lf 872488965)) (lf 26941055082509) (lf 6376087579) (lf 7113900043)) (node (node (lf 2214731785) (lf 90169349013516) (lf 2214731785) (lf 2214731785)) (lf 1107989974220062870) (lf 1071983720075411622) (lf 136348502524004)) (node (node (lf 18143619751945) (lf 130853293113386) (lf 18143619751945) (lf 18143619751945)) (lf 8486430125394151096454) (lf 210014640521278) (lf 10469802012)) (node (lf 87046201075363972919787536) (lf 15101206735) (lf 3244369) (lf 100062269489206))) (node (node (node (lf 13221798021) (lf 16643981412) (lf 13221798021) (lf 13221798021)) (lf 16040452267) (lf 6376054863) (lf 1116992772206690358)) (node (node (lf 1812111379) (lf 104463537258516) (lf 1812111379) (lf 1812111379)) (lf 105565935550638) (lf 16040706222) (lf 7896026202248525037592)) (node (node (lf 972865490711134356) (lf 122058542137406) (lf 972865490711134356) (lf 972865490711134356)) (lf 119311039013063) (lf 3162383) (lf 119852807700524)) (node (lf 8265006124671624773776) (lf 981902380672499858) (lf 3457387) (lf 8486466144289054965814))) (node (node (node (lf 7379382255801213173892) (lf 119853881786458) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 3691405347) (lf 53332690018337) (lf 963880280480464968)) (node (node (lf 99516071190675) (lf 130851950936086) (lf 99516071190675) (lf 99516071190675)) (lf 4765294659) (lf 1859763) (lf 8043744270026546003992)) (node (node (lf 2214830107) (lf 1818718) (lf 2214830107) (lf 2214830107)) (lf 14027415749) (lf 3195179) (lf 1117010363385823276)) (node (lf 98967120789636) (lf 9076798002144061571222) (lf 3473785) (lf 1008923970718318650)))) (node (node (node (node (lf 1204357) (lf 13422641224) (lf 1204357) (lf 1204357)) (lf 11812503688) (lf 136903762043033) (lf 963853892201398296)) (node (node (lf 1433739) (lf 114358336749576) (lf 1433739) (lf 1433739)) (lf 11437512784544503578646) (lf 195719848542244) (lf 16644104312)) (node (node (lf 6715326495144419672198) (lf 1343524) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 98531217785703672605851654) (lf 2039929) (lf 6715425576528734748700)) (node (node (lf 10805829783) (lf 122059750096976) (lf 10805829783) (lf 10805829783)) (lf 14966989007) (lf 3473723) (lf 119858847760436))) (node (node (node (lf 1409392645) (lf 126458467762266) (lf 1409392645) (lf 1409392645)) (lf 3288719403) (lf 52232909840411) (lf 12080734260)) (node (node (lf 5436219409) (lf 1146892) (lf 5436219409) (lf 5436219409)) (lf 1414162721943142426) (lf 61030076604459) (lf 136348502524016)) (node (node (lf 10330573015638421454856) (lf 114360618450986) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 1646665) (lf 3293443) (lf 136349911810076)) (node (lf 106113677910169) (lf 15101206673) (lf 3514795) (lf 864791190724673590))) (node (node (node (lf 581639) (lf 917610) (lf 581639) (lf 581639)) (lf 62126769446957) (lf 123710025162959) (lf 1138746)) (node (node (lf 10134659219) (lf 108861583835156) (lf 10134659219) (lf 10134659219)) (lf 105015575691422) (lf 202317723713584) (lf 105563317338136)) (node (node (lf 1269787) (lf 114362363281476) (lf 1269787) (lf 1269787)) (lf 119310502109321) (lf 3227927) (lf 981890277923356716)) (node (lf 2886000675) (lf 52232641372183) (lf 3408241) (lf 105559827677242))) (node (node (node (lf 614411) (lf 1035951067114553440) (lf 614411) (lf 614411)) (lf 12282388643) (lf 123709622460577) (lf 14362402902)) (node (node (lf 99516339626117) (lf 87971265249306) (lf 99516339626117) (lf 99516339626117)) (lf 13624713411) (lf 991351) (lf 963853890657894424)) (node (node (lf 2214830093) (lf 114361960628286) (lf 2214830093) (lf 2214830093)) (lf 13624713357) (lf 3391789) (lf 1117012562409111596)) (node (lf 10847144912193109417990) (lf 1777753) (lf 3219847) (lf 7114358842)))) (node (node (node (node (lf 1335431) (lf 1035937872572366920) (lf 1335431) (lf 1335431)) (lf 90068884478223274941366282) (lf 136903761928345) (lf 83572212711448)) (node (node (lf 1695879) (lf 130851011411976) (lf 1695879) (lf 1695879)) (lf 105015642841239) (lf 61029808136231) (lf 1035945571099918422)) (node (node (lf 7896026205551422750854) (lf 107763280150566) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 127007083520195) (lf 25233924184) (lf 100066027552796)) (node (lf 12819095707) (lf 14966972615) (lf 3408193) (lf 12080463924))) (node (node (node (lf 9463472261) (lf 15033204832) (lf 9463472261) (lf 9463472261)) (lf 4228243495) (lf 120410617757850) (lf 12214919222)) (node (node (lf 10805715081) (lf 82473304375316) (lf 10805715081) (lf 10805715081)) (lf 35738356211743) (lf 1957999) (lf 83569997611032)) (node (node (lf 88520954929289) (lf 1441840) (lf 88520954929289) (lf 88520954929289)) (lf 48933703852103) (lf 3514795) (lf 1035926877187244076)) (node (lf 106113677893777) (lf 6107619411) (lf 3539301) (lf 117659958689846))) (node (node (node (lf 1630343) (lf 981902374027870294) (lf 1630343) (lf 1630343)) (lf 11216124826914795126800) (lf 1008928926708973774) (lf 12885426183)) (node (node (lf 10403111059) (lf 91269531746326) (lf 10403111059) (lf 10403111059)) (lf 175926223028256) (lf 974899) (lf 117657945423896)) (node (node (lf 120407060603027) (lf 122059079008326) (lf 120407060603027) (lf 120407060603027)) (lf 972891882211819656) (lf 3195163) (lf 14630469676)) (node (lf 15235113123) (lf 122610110881991) (lf 3359091) (lf 14362001466))) (node (node (node (lf 1663115) (lf 1117019159479058534) (lf 1663115) (lf 1663115)) (lf 169328347856916) (lf 123709957996704) (lf 15033491552)) (node (node (lf 810731505810817156) (lf 130852219371546) (lf 810731505810817156) (lf 810731505810817156)) (lf 14161600707) (lf 974951) (lf 1116976278525476888)) (node (node (lf 87971467575444) (lf 114362363281476) (lf 87971467575444) (lf 87971467575444)) (lf 1613965) (lf 3211569) (lf 126451354222636)) (node (lf 15503581351) (lf 66526426882121) (lf 3408255) (lf 123158187999296)))) (node (node (node (node (lf 1335443) (lf 123159664394326) (lf 1335443) (lf 1335443)) (lf 11476942986) (lf 1117012018962432152) (lf 10470121500)) (node (node (lf 7600842271574581133446) (lf 111059801817096) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 855784546461073558) (lf 127008828350631) (lf 119855828041818)) (node (node (lf 48929945346069) (lf 130853024677926) (lf 48929945346069) (lf 48929945346069)) (lf 118211393151171) (lf 16712122584) (lf 7896107269240841109532)) (node (lf 14966841503) (lf 1712209) (lf 3547567) (lf 981883682330198068))) (node (node (node (lf 10000375941) (lf 136354475212896) (lf 10000375941) (lf 10000375941)) (lf 12819243183) (lf 1826911) (lf 100064618643510)) (node (node (lf 14027071633) (lf 87970862596116) (lf 14027071633) (lf 14027071633)) (lf 96111964126363120197550110) (lf 7449960551) (lf 9150395792063801491480)) (node (node (lf 119307817394325) (lf 130853695766576) (lf 119307817394325) (lf 119307817394325)) (lf 44535120437257) (lf 3227913) (lf 12214255660)) (node (lf 123708011454617) (lf 14430134467) (lf 3457383) (lf 126456051843126))) (node (node (node (lf 9740205143287027277830) (lf 117654858530902) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 1466419) (lf 1004422578034032798) (lf 1035933476472012864)) (node (node (lf 14161240211) (lf 114359276273686) (lf 14161240211) (lf 14161240211)) (lf 12953567392) (lf 2023651) (lf 126454038577176)) (node (node (lf 981871590655615114) (lf 130855843250256) (lf 981871590655615114) (lf 981871590655615114)) (lf 14698537163) (lf 3162407) (lf 868396)) (node (lf 55528894341157) (lf 119311441649815) (lf 3375481) (lf 15435874362))) (node (node (node (lf 702640716170477700) (lf 84671522357256) (lf 702640716170477700) (lf 702640716170477700)) (lf 12148162708) (lf 7181475939) (lf 1138788)) (node (node (lf 84022336846697872777953286) (lf 108862389141536) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 8338874188302428700867) (lf 7986667575) (lf 1116976278525575192)) (node (node (lf 1302559) (lf 111063962566726) (lf 1302559) (lf 1302559)) (lf 5436465223) (lf 3473717) (lf 100067638165556)) (node (lf 11208532105) (lf 53332287234073) (lf 3539327) (lf 12885819456))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 117661166649416) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 96768164659336) (lf 123709622509721) (lf 10201653272)) (node (node (lf 1433745) (lf 107761266884616) (lf 1433745) (lf 1433745)) (lf 34638307581975) (lf 126459072495778) (lf 1106032)) (node (node (lf 118209782161559) (lf 130852622024736) (lf 118209782161559) (lf 118209782161559)) (lf 1630279) (lf 16577781943) (lf 963856087935975452)) (node (node (lf 4228112411) (lf 114362765934666) (lf 4228112411) (lf 4228112411)) (lf 7449862223) (lf 3359035) (lf 8043645206227906461748))) (node (node (node (lf 1409359877) (lf 136353804124246) (lf 1409359877) (lf 1409359877)) (lf 1351106279510458404) (lf 6107586635) (lf 136348770959404)) (node (node (lf 5435957257) (lf 93467883945996) (lf 5435957257) (lf 5435957257)) (lf 34638576050203) (lf 1108012517094375590) (lf 136348770959460)) (node (node (lf 48929945329673) (lf 104465013653546) (lf 48929945329673) (lf 48929945329673)) (lf 8486466154191170060422) (lf 210014103650366) (lf 126454307012636)) (node (lf 88521357631641) (lf 123709085573321) (lf 3277139) (lf 1035927976698921014))) (node (node (node (lf 73735) (lf 15435907174) (lf 73735) (lf 73735)) (lf 12819226791) (lf 6376054815) (lf 105562176487482)) (node (node (lf 5570207763) (lf 114359142055956) (lf 5570207763) (lf 5570207763)) (lf 105565935550622) (lf 131407076245678) (lf 864774695634288664)) (node (node (lf 972861642219094152) (lf 1556542) (lf 972861642219094152) (lf 972861642219094152)) (lf 114912455614601) (lf 3244303) (lf 7114014764)) (node (lf 8265006124671624741008) (lf 1761367) (lf 3539307) (lf 9150548930943806783542))) (node (node (node (lf 106507) (lf 119854284439642) (lf 106507) (lf 106507)) (lf 12282405043) (lf 123710025179345) (lf 109960491728968)) (node (node (lf 99516339626131) (lf 104463671476246) (lf 99516339626131) (lf 99516339626131)) (lf 5570601027) (lf 1728691) (lf 8265105198911463276568)) (node (node (lf 15944730714125) (lf 130856782774366) (lf 15944730714125) (lf 15944730714125)) (lf 1712331) (lf 3244331) (lf 119853479051308)) (node (lf 1368103) (lf 9076770979996205891734) (lf 3506553) (lf 119853479051322)))) (node (node (node (node (lf 1335429) (lf 13422690376) (lf 1335429) (lf 1335429)) (lf 58827831877675) (lf 136904298930377) (lf 83571944226840)) (node (node (lf 1695883) (lf 118756383326216) (lf 1695883) (lf 1695883)) (lf 11437512780695877238806) (lf 1603336999258325028) (lf 16643981323)) (node (node (lf 7895918115861830975622) (lf 122056931524646) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 98531217821735768159698950) (lf 206716307161176) (lf 810733698726395932)) (node (node (lf 12819112095) (lf 130855843250256) (lf 12819112095) (lf 12819112095)) (lf 16040730831) (lf 3522875) (lf 123157382692916))) (node (node (node (lf 2483200005) (lf 14630600794) (lf 2483200005) (lf 2483200005)) (lf 3288719399) (lf 122060489244874) (lf 100064618299446)) (node (node (lf 9731940489) (lf 130851279847436) (lf 9731940489) (lf 9731940489)) (lf 1564735) (lf 1630363545429098570) (lf 702645107706527768)) (node (node (lf 88520954929301) (lf 118758665027626) (lf 88520954929301) (lf 88520954929301)) (lf 44535120453701) (lf 3318163) (lf 98959939239980)) (node (lf 123705863954585) (lf 123709085524113) (lf 3375461) (lf 8486367065097252634678))) (node (node (node (lf 1122439) (lf 16643981418) (lf 1122439) (lf 1122439)) (lf 62125695672337) (lf 123710025162911) (lf 117656804573242)) (node (node (lf 10403094675) (lf 122055723565076) (lf 10403094675) (lf 10403094675)) (lf 1581121) (lf 1657386792661942320) (lf 864774698452910104)) (node (node (lf 85231410240267290920763402) (lf 122058944790596) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 972891882211819716) (lf 3293463) (lf 105560230330412)) (node (lf 11476967587) (lf 103367511432038939215151126) (lf 3441009) (lf 1035933474257109050))) (node (node (node (lf 1155211) (lf 123152819372128) (lf 1155211) (lf 1155211)) (lf 12282388627) (lf 123709958062288) (lf 14362001419)) (node (node (lf 6641530511650192507012) (lf 130852219371546) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 14161584323) (lf 8121147495) (lf 8265123213309972791320)) (node (node (lf 88521223397525) (lf 118760007204926) (lf 88521223397525) (lf 88521223397525)) (lf 1663117) (lf 3457325) (lf 7114358828)) (node (lf 12282290339) (lf 53332287348809) (lf 3416479) (lf 109964048269376)))) (node (node (node (node (lf 1597575) (lf 1035937872975020104) (lf 1597575) (lf 1597575)) (lf 95668988559498) (lf 1117015867454570696) (lf 83571944325144)) (node (node (lf 1433759) (lf 104462731952136) (lf 1433759) (lf 1433759)) (lf 105015642742935) (lf 13208400242012121219142) (lf 1117010364392734806)) (node (node (lf 1253401) (lf 108862791794726) (lf 1253401) (lf 1253401)) (lf 118211393167559) (lf 16712122584) (lf 10469457948)) (node (lf 14966579355) (lf 16040714439) (lf 3440961) (lf 12080513076))) (node (node (node (lf 10000343173) (lf 126458870415456) (lf 10000343173) (lf 10000343173)) (lf 7449468967) (lf 794715) (lf 12214255627)) (node (node (lf 11879456905) (lf 82473304375316) (lf 11879456905) (lf 11879456905)) (lf 4362592311) (lf 62129856929895) (lf 1116976278525018136)) (node (node (lf 119307817394327) (lf 130853695766576) (lf 119307817394327) (lf 119307817394327)) (lf 44535120453641) (lf 3547567) (lf 98963563118636)) (node (lf 123705863938193) (lf 5839151171) (lf 3359079) (lf 119858981978166))) (node (node (node (lf 40133852274697) (lf 9150566962934502342742) (lf 40133852274697) (lf 40133852274697)) (lf 12953460911) (lf 1008928926708973726) (lf 12886007872)) (node (node (lf 12013723795) (lf 104463671476246) (lf 12013723795) (lf 12013723795)) (lf 175926222913568) (lf 811059) (lf 119856968712216)) (node (node (lf 120407194820755) (lf 1622086) (lf 120407194820755) (lf 120407194820755)) (lf 972891882211803272) (lf 3244315) (lf 15033172012)) (node (lf 8338730055520019054755) (lf 135804653084887) (lf 3391859) (lf 14630469690))) (node (node (node (lf 1155085) (lf 136347495825514) (lf 1155085) (lf 1155085)) (lf 1387137825643986964) (lf 123709555343520) (lf 15033524320)) (node (node (lf 810733704834072708) (lf 91270202834976) (lf 810733704834072708) (lf 810733704834072708)) (lf 15235342531) (lf 974935) (lf 1035911484293300248)) (node (node (lf 87971467575436) (lf 118760409858116) (lf 87971467575436) (lf 87971467575436)) (lf 114362766885004) (lf 3375413) (lf 1117019159478976556)) (node (lf 15503646887) (lf 48934106505241) (lf 3441023) (lf 12885721152)))) (node (node (node (node (lf 1597587) (lf 14362116182) (lf 1597587) (lf 1597587)) (lf 26941055131685) (lf 1117015867454455960) (lf 3892674567)) (node (node (lf 1187857) (lf 114358336749576) (lf 1187857) (lf 1187857)) (lf 1107989974220161190) (lf 135805726941383) (lf 123154631262304)) (node (node (lf 18143619768329) (lf 96768432144426) (lf 18143619768329) (lf 18143619768329)) (lf 127008023044291) (lf 2040024) (lf 117658213859356)) (node (lf 1318945) (lf 62128917192777) (lf 3162439) (lf 9150566944242804670516))) (node (node (node (lf 11074117765) (lf 15435874404) (lf 11074117765) (lf 11074117765)) (lf 16040468655) (lf 6510338139) (lf 1035927978913873974)) (node (node (lf 14027202705) (lf 90169885884436) (lf 14027202705) (lf 14027202705)) (lf 106115691372719) (lf 16040902862) (lf 819738698957897752)) (node (node (lf 119307280490633) (lf 107764890763326) (lf 119307280490633) (lf 119307280490633)) (lf 48933166948361) (lf 3293449) (lf 100062672109612)) (node (lf 123708011454609) (lf 14430134419) (lf 3359083) (lf 12214681654))) (node (node (node (lf 13490004101) (lf 1008926170412744794) (lf 13490004101) (lf 13490004101)) (lf 3691421747) (lf 1843297) (lf 105562176831552)) (node (node (lf 1220629) (lf 118757322850326) (lf 1220629) (lf 1220629)) (lf 106115624206496) (lf 2023635) (lf 10201415704)) (node (node (lf 981871590588432522) (lf 122060286967896) (lf 981871590588432522) (lf 981871590588432522)) (lf 14698504387) (lf 3211559) (lf 917548)) (node (lf 55528894275589) (lf 135804250415255) (lf 3408249) (lf 868410))) (node (node (node (lf 81605370723245044590002182) (lf 87970057289736) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 99517749035156) (lf 6778806339) (lf 15436144742)) (node (node (lf 84023517438318590189256710) (lf 118757993938976) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1613893) (lf 16712130791) (lf 819740897712635932)) (node (node (lf 2214846491) (lf 114362497499206) (lf 2214846491) (lf 2214846491)) (lf 6376005711) (lf 3522869) (lf 819754095744565300)) (node (lf 11879637129) (lf 66526963769369) (lf 1105931) (lf 136352327729216))))))
set_option maxRecDepth 524288 in
private def p16366 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x130a29dc5ad0b85130e23e84b280b714ec02d423f847e0e3c2614a2588a228361dd842e93f3064c06a815893eb104423840db81b605620b7c3bb089210ba0aec0cf031605bc0ac40dd82b2057406e842e893f067422d449b803e0344069832b0936127c27449f3831e07024f8c2f705ea13a24dbc38b064926ce1a283289363033409880f09353099c13d499788d6071a42fc19b02190e3611e819d071917ce0ce85f28ab303c407c80d104f5150e172830a8347033408a4079834601e42a1855890a70a9418245f3849226ca297c52f074117be50681a28bc7098415445db84e615e42ca82d28bab021c04282c88ba7039c0f080228a7b14f402d45c98492131a2e2c2e7091509561168255042916fe12482c88b77007406b827d03c90bc629e805885df166c16a42a585e20bbc274429d853a1384152404d8b4601322aec04b0ab90af602582bc87c70f8c1f2459f80aa167a000c18100010c3611889f080b7011c02d4059808e01620f4c04b03d10856035821482a301a40a8404d809a0c32185c04d06150c3e026830e83db012c0f640ff809203fa07ec04901f901e603380788aa7178c2a945b38bc616ea2c1c5e30b0515462f185508b3b178c2d9456d8bde15b2294c5db0a51166e2ce859a8b1f16742c7457f8b3a15fa2b8c59d0ae116f62e985c48b6f174c2de44db8be6136a2d3c5f30b7d14b62f985b6877317241dc44db8baa136a1dcc5a70771001e29680068a5714ac00345298a52001a29fc04b0a7d090e0398242842f02e410b45fb817a26a20fcc05303f108660398218843701cc10d41d180e6074210ec07304390c9602a8324821b0144086411380a2044a08ac05102290196027806480fb01bc03e411180a20442087c051021d056e038815a82b301c40ac432780aa0c9a194c05506510c8e02a83228bd70bcc4db403b807626c22ebc053132d15d60c68051025e27e22b7c5d30add15962ba85648b23064423481c2865701541954561877610d202ec2350096061c02e89f50ac2176c2c8455d93ea083c2ae4563800e17ec2b145b985d60c120f5c04b03d5053e025814e8b57104423b459f817e0e2c04e438d817e0e3404e455784ae02722a7c46907cd14ee2cf853a854f125c15385b88a9728940d2454590be1104429453f846227d214bc29705990d8e03a836280ff01fc2a285eb0a76016a297c53d0b490af629781ea854f17bc2eb84da80bb0a9c15e4005808e0172000c11f014a08bc0004003808e27ca000c047000216ac2b181e9000a000c2a54001808e14fc2a78000829f03240c2806b054e0a1c0a78a2b0a9a155a2b4c5ab0ad128b6028819b07b2043a515c0c901f928a611e82c8842701ac1094a2785660b4a2c4c5ef0b1128962a6855a807f01bc059803e944706f423b4a218b5a165a50fc795143b1b7c07087288bf716ac29645e189da14422d6c5e30bc115262a4807e8b5316a42d685fa93b3098413a458785a627642c34a1b83f60a7a50cc9df04e5285e27b84410a4928561308272942711ec4d2417382e60b8a508c26305720aaa0b9c0b102e517c62f985f113c91d963b684430ec927ee05789fa941f176c2b04a0d8ab614f62ed853c941717cc2c34a09817a11b40e34a0781320b324f0c9df0a2109562b2857504a926ee01b89ba8bdb278428845438bda150a502c99f0b5d00fe01f807c93e301ac02581cd13e20854501c55f140317b42b249ff83720b8a4fec04b13e1150603f80790a8a17ac2a049fb80de00d403e477589721dd22a3c54700fd168e2b185ab0b4527c60e681ea8003016400080fc8aeb17b42ba438980ea0e2404e454d8bb615320b9c06f02e627c24f9c05900fe27cc29d455d8aba094a2aac5ed0aa9167e2f5859e82bb01c40ae49f9819a04322a5c0fd00b2152c2f5853a93ef06e423a45c18bde1702297c56300fe14bc2a4415f80e2057a4fac1cd03d1057e06a815e8ae7094c03f857313e717ac2a249f1807a01f24f7c08513db021c16645d18bf21334299c5330ba1268627685390a451616038815e858f13b44d042c5858e025c16245378a6e16124e8c9d10b0d27ae4eb85398a7217c24f4c1070545279e277850e93cb13b429249cb9396161a4f1c2610a26278613a89df8bbe15e62f785788a631784298859705a514e629c85dd0a252776133827c93b713b428949d98a72164a4ebc4f90a49275616a828d0b2616062f985808af715ec16a85310b2d274e2f889d18be615da4e7c25f04e9273603183548bb303ec14645538bb2136a29ac5350aa5272e2f985dc939314c42c1828c938f178c2bd49c5803a007c243407b836a01ec0bb49c38a42132c2e5c5f10be6172a4e0c073039e090e1218218937f01d41c882f306c515762ae85eb0ae526f60448099038526ee02780b5027601924dcc08f012a008a1f1c50507c601541c88324936f01541c88322936b140422a49b3873202721e2c0d3078904d605a818d026a070a4d8c0b5009e05041a68064935f04f420f49ad819a03c24d5c40f0a3d26a623589a7871a0ec222bc23f098d0fa61f484df07c5115622b809908a9085e1c58347076107460e88216934b144424689a38bbe16c62f785b0874f0e9c1d7809c9343144429185dd133f17cc2f8499d89e20fe4289499b89e6144a4ccc26305620aa24cbc1d1048207e24cac24d044d) (q (ReplayFast.packedGroup 6 0x21c2588c507090a13a2059c03d016601f242dc443087e216a587c4390f192c363db84370f7120a63aa84370ead1c8e414843708721c8a414c82908761c82298c5310a21176e0ee82b70bb5296e52d8a7a961720cc21b883c961320ac21b88348a4312f427a8520954f097c553452d8a5a1772583c1dd160b11ec27789a4960710ec41e4b0188761e3a50cca1913352bfe25281ff06a12bf60ee8afb84be09ca57cc4df08612b9615b8ae485f70bec2434af78a0a1282177c2ef0bf9286612f8a1895eb14142554a5585622952579c19505912bc600f801101e90eae1d5809c95df0ef40114aed89f20adc2914aeb873a11d24e8c9d10bc5277e4ec89df0bc12ba657085ad8b5a17da573c4bb134102f605e83b095cb15ec4e74ae3875211d2570c4f50976148256fc84d0976211a40bc4b9097a205a56ec1ad05b921b625c84bd10d92b6e25c84bd10912b661f883fb100d2b5e1df84e895ab288428841a383460522569ca2b13a228522f8c5f10a252aa6554881895a312e44d04acf8b7a17e429145ad8b5a1782532c4bb14c92b3654a866293d70fc436a4981897229b2057c0a7015d174e27c89ea8b77078c2e94547819a16ea24bc4f5092d126e0258546872f0e5c24d433986722602097c18d025d0a5e0cc829695970adc4eb424181d227720e8c24103a12b26034806b145528be0ee82288b8f01b40ee8a2f0b8d2b1e20583e8958b13942534ac389a2295c28a41a38226068c0a54ac192b225a42568922955312ec25c8814866b2aa419a41e9839208d40f449b1806e26c229cc485004513062768538897f12fc04d84c0948711ec52284bb14850fce1f983f910792afe33a83f10cd907ae24a81ea957b10c41b145398a7214822a4c2130ad2152202cc181014a009c02c4abb849a0b5a551c971067a25fa2adc181014a0162178c2f10ab52a7602a804f11362264197889e952b2a7454a45ef865e226202cc11f0bde016254eca9d00aa2a8a55cc1c903d12ade1078998892f12ec24b4ab589760adc5324a9d86e22a744ad4ab389ce13841f54ab189e2144a554cab1155126064b8833f13010ce6199833912ed2ac619c833713152abe0e682bc93fb08c44fe4aad8be2178219ac889111e0cd4446433191360cc444c4aab802e00241824aa992fe0d044c04aa78a1e136c2ee4aa580a6013c10444a989c613741f344a58952137425248fb91b2047c47d4aa392a22a86199895692a7254c4a6c33312992a7602a8a9d12ad2a7e2768520953b0cdc54a4a9b8af209ca54cc47b09152a5e0488083022e071c4c14a95809e224a4c1c051009e260a549c337067a252a2edc25f0bb52a463118a44951b0254048805500a2116c5468458951f0254048850108b510362068a8f12c9270e27a84bb13852a3e04a809100aa014422d84590a022a361dd83e694ef223c090887a930722dc4c1887900a2013c4c9c11910f5260e02888b7009e21fa45bc8b71176046c4694695812a020c1d8440d8d2a103408b84191237140428c4695881a024404a840908b6014448d8a8b14f218fc53b869492370254049805500a6124c263891b130612544c9440d8c0e024404a840d08b62a3428c84ff0cda2a3c184867e951f10543314a8d80aa2552545c5030a312a2615b89d7150f0b4c2cd85fc93ab0764103c24b040d22de08f8125116d169602a8051009e236c444811f11f914f6029805104ce0a8a1d0c185030e27520f5c23703d502be1d0853d0b4900d601a80af00c90a5e1238296950b0ef417d84e8825f04bc0874a8386ba2892540c5a70aed29fe3c8872501c21b6a53ec50909d109de26b827694f711f42454a3b8a120f822e1c4b908fa170c257492188fa16bc2d384ae8d0b018c0a3464d856e0b522e7c2db049613322cec59d0b9d18e623e848d0c4728ec2da40738c9a18e40398622801701d4037801b00160c141bb4073857201cc107868480e702340458073059a248253cc4ff0a3129de07d88e094eb06f41714a7384be038413a4a7180de01c40bc462d80de01c43164a6f811e022c03a807114ce116c2194a6d85720b1a535c47d091918b60dc81768c3b083c258460b8c3a182c070862c89fb13f42ec4a698b7a163229bc4f30a6d27264e485f68a6f0a3428985370bd1299e03a80710ac10756037807102ed074e0e981d509d11526035822d0a910c3e1c182e9092a0c3a2a3c2350312151a532c4f50a45298e0c7809c817702ec0c8809c94c30e5c19441cf8476073c10c4a5f807201922f8c5f10bb9297625c824d127912462488a5b93461442148c0510521123e23e848e8a7714ec2584a59899a295e29985e494ab06dc4cd4a538a02294a148c05507d10a2614484d50521294e202851694a308840e68212949f01140114141816a050403245658906141c2744253845a094c2b28212949b064c06a811487ab0f541ca8328864b0e4419249c7938e165a4f5c2b913d5292e11e82cc94930b8c1c68476948f17442914a4588f61232521c4990a5a16ba520c0e904f928fe1dd843081f3033c0ac40f381f200340794a3d8972148a192c2f30649170e245859d0b8528ee2bf82729473097c15b828c946f099c13f4a358b16271c4ec4a338a12041c1504a3183720b720d5c1ab08e906de51082d4835706dc0d5809c945f15c41144a2b84c20ab2036c06d00d6) (ReplayFast.packedGroup 6 0x81e314863509d618c428985df0af22bec0ec85e90b36014c0278647040e0b4a323c2b10c9118c607b865686d703dc1b586930c6217c415c86468d270dac27585130bba267c2f88acb056618ba1b5c0f70a12196c2f881c98566193a026c3850392013207bc0f7154629b433a836b00aa014c26084b5094a130421b869909761a7207bc0f706d619d41f8869315470dac07b8abf15560534536862906d613ac5eb8aa3055e14942fa8589153a19225ebc6350be22be615c86489557025407b809108b62be2551c05300a20a7230dc43b0c351a4e21b8692953b09841554a6d81ee19b44a6c4410ce91a5624a84c08ce7014414388e086d71a3407b84df081a2a3c21f8673085e0dac02a804f06ce0d42339c67500aa199434a8aab153a2a8c549894c887f19d4220843f0d251836220860c8ccb11043324651888218ea07bc6510ce6014402780f70292181a07bc051009e004c0048607036603dc0a346738cea19cc3288051009e004c004811707fe03d444746738a021a32328c5010d1a142431a84eb07da19d428985df0b12141433f8a6d0ce60f5c51f814d14221942536c4bb14da192229ec5090a792f562668bd394ae14425e8c1d904112f3e029805109ca137415144db84c2136a5e6c26305620a2a5b0c5070a79290e12582da8b47015402984a48ac70f1c55f868c8abb067416641e98392158c0f443a189ea290a097c0cd025d0c3e2818b60842305fc1d041ed842215720f5c495061e168c0f6404d892a01340f54bcb8636102c1aa4bc989060c8a5e3c03700c92f16135827c836f06dc288427584ea2e82464c80d07f620e2447c8c9111e046c46f4bc3812e0264262407180e201d421a4bc187de25825dfc3391141244e08082a284db09b44894bbd837205ea35fc2b30d7d2eee0ce82c8944b10bc21a8a25032e02725dcc507094d2e9e5d387c290c7062c2c2485b808603d241ec85b107a218a59dc3bd05f9264e2848b3a8c3b120430e456584ce1592113c20f044d11262248a3e924724344568223124522de45b887f132621e2540ca8109612e5610f82d295af141456b4739856e0acc39c423b82aa2e5210dc23b043529f61dd8a7c976f08ec10c4bb5841e0aa25d9c2af058d2ec60c9810e975f064c06a810c975b0b745d5c1950b0924ce49987d881ff030c07f4ba985460a7c0cc810e974f1ee41fd87b28af715ec1394b63810a2d8a5d2c4e509ba12a4520827d07c2066c073810c95b32b6421a4a3989f228e25d1c58502e92e8615982d4973f054c21849d1841e27425cec5a709612e5e175885692670fec3e940d98546036427449138a122b5a480c0e70045215e134826b004509b6136885691df014c0498b9687a70f7c1e984e890af09bc01148098da20ffc404414f91de24944898949029e2392000c90f112224cc4708001120120f6220885687fb1b8c1fe883c971b2e343ff43bf8a120efc13784e8834f05ec0bc81a70b0927a628489e88ddf03a414146e789ce0a7a372c6e50dde110c3734b9b8f960ae43d540d181a2034c27447c789da1f1a4e8ca15056627425ccc2b314c92e5e028809105920a725cac3c308612e4e15b89a097230e541aa4b8f87f21b825c6c7f107f21b325c5c2b7058d2e263a884010d612e1e40684010dbd2e1620086d497071d4c1fc86b09703208c1fc86de96ff1d4c1fa875096fb20341fa882296f71fbc1fa87f096f3208c36f83f710192dde41386e307ee204242fc3e710be0f82526ca4d02e92dd60ec820296e70bac1934b7188fa12ba5a9c40316a52dbe5ac827a96db0adc1694a59897229644ed45db849a176a5b5c2b716d52d16031841106ad08ae5a2822a96d712e4543c24d150d1f1e27b84f90f8d2da615b8b6785de2bb25b2c4ff081e145a5b1c08908b92d86209851a8b570ea42d54b5f87520d521d6c3ad074a02725aec3f1103d2c4628284e90a73120c29c41f1890a07c254fc063041116a65888022879f16a41e745ad8b5a2a7a2f8c4ed0be12d6e1f887528c47188c2474b5983c2078c0114b578a0e07dc2418315094d2d560ec827a8aa7097c27c855296a70c6c1a74b47877a15924cacb4713292d4605682528a9308b42a44aa789e62a9a4d1c50f134629aa5a7c4b9159d2d360a6817496972814535451d8812147242ac43f088221524e9cacb13a62bea372c43f08821b92567cacf169311f42584b4794d62d162b885b48757077431c4275938e09d21d1c3a307552d0e1f283e7072a11625a0c17502ee2cfe01e80f487fb0ff44084b3d81b2044259dc3bd09d12ce625c8b20966f146428f850108312cd612684cc966712e41268b2083e307c42534b318a0e0c6c2534b2f8972132a596c24d0a6114ee29d8510964f12e41634ad98726116a3c6c78f086e1e321f7cb2715b20fba595c43710611b4e59386d30dc62ca61f98826828b06cc0ba8a4d02892c9e40e883d07ea2022339c4370ce50fbe41383ef10212c9624084b709612c8e25384a103ea1312369c3ff07e20fec36941d58102022c0e381d4816305d40bc80b1038d2a7e25c8a9e950f2a1c2914b2194b2178258fc4bb09952c760fe84a4963712e425784d30a452c6641c843b0e512c5e41c8437105d2c561ce834e953707744d2c4ed0bc226942ef84d7153515b62b685de962704341f54ae581c2068457248718902))) (q (q (ReplayFast.packedGroup 6 0x201c5bb41ad835a0b825f1c39d09a12f8615884fc97bf09640da82e297bb053421a487f832221fa27ec26309f929265248a30969b037c5a64b6989762da2548c4130a3d24de591838f15ed21de5108ba08ba3093425d85d115c121d60ee8a90844324944578221126d21ce4398875097a21da439c4b9097621ca547ca8f11092f6e3288b8581d6277206ec0dd086512162298b9e8433121410c441588f62b8420a84968ae712ec2b94807900e0fd45c248078da20fe44034bd980860c1247bc3e7019a217a440c8f711aa047c4404bd784062f4e12381f8979703ec46b451b84f6138428d4b2189762c825d9c43b0e0909de0ee8276939307742d8857913921232558c3f115612ec612c82e2973b0e642624b9780aa2e5a5bfc9f106452ca6007801d01e12c0e07680e70a712bbe02188528e4f1c9c36e80e10f2508d625c8b48839308d4023405b80b60722557c20f164929a60698aee94671134238838b07d1286e2588a69055116a613385650b5127d642b84e8845708ac24642778b6215e413b848c93d726a402089dc9213099c51948dd863622a60fb84a4914f120c18f84a0914b099c4f4488f84ce26a4446ca1b05b506ee0dd89f4903b1cac070879687e70fcc59483ff1039218648488a9114a087c453411b91ba231c08d888c8db3215443041278db21b8a091c88f024622d4093887a8247048c08e88788db327ac36c487f937a116a150c4df09ce0a822b9c47b0ae51e9e11887a6825304a443f4a63896e132a29bc2b904c603ec1fc8536949f083c3e74a4d949a050a51acb030e59247e27284dd053d15ae25b84810ad5242e1248a628d8f045c07988b68d7f1afc15b82b90d8d2426484891f0446242a484c2250442242247fc2eb0645234e00880648a870cbc2a14047814e011a08ac1990229202602780b701391f361528a4e8f4f01ac5574255899209523d2ca351539153e2a783ea87fb0ff4404840107f61b623a0c27b13ba0104078473b87fe20d2332c6650f5a0ae43e64665856e0acc3d243db8cca0adc3d343d187b60f4427447398e721cec15c874084ab02b412a487f91fe21fc09188d296972e6c15982b70f452b2e276852287cb173c3b0410b821614241f248878d621c1407087308d8323ec44341af835e11c235fc6bf0d8102e605c8bc68f4f0acc3d345ef866e17ba562c08d0102096c105467783ee082a338c67107e219da4e5c99b13962662555c0ad0a512a8e27084e5094115ae113820f173a15aa547c8f9023e235a544c11b118909d6130827494ef13845624a6d811a022c1644a438e2e10ec3ec4a17803e0f040acc43502b210ba502c7f508761c624f0c43b0e49275e3eb84390e2d27561ae844b085d02d605a8a5e93a713cc4f08afa9393135c1394995837211ca4b7c1af033a11ca0dbc4f3036d25ae41b83ff0db91af635e81dd0de925560d9814a855b098410782ac929b2d2c51e48ed9222238c14389468a77120425b853a919f083c4ca48b181a2008a136c26d00450f3e27b83cf0a491f3e15c826305511ebe25c84b08dcf14a45a4469d87320bc234cc0cf01a610c234ac35f05f91a4e26f86e68ce714140f88631004519963e782b90f5d091612282188cc30e2c194458793320ac42c3462796fe189a32fc16b02ce23b22aacbd309a10bc612484c4825329dc094811f11bd05462aa8150804b0094178460183a608622a6c8cf079a23320adc42102b50aae13182aa832f1cdc4ec874882b3065c0ac419b8336044a2a5c9830c0114a60e5821f04a503f60c0854b01f9035606a8bb0876f00dc07a439182260444042800d00c90a3e1c882f306550126024804b051d03fe2a68529076e03fa32ec0cd0221196e0cc81128a3b041c0a44045808a0792280c5010a39194642b802301ca09f2323c063179518c6241831f094d183627384e107c9173e35883ff0ead16765c187608ae7132c2ce848a8ac70b1c2818b208a4312ec522840d0b620abc2e685ce8a070abc52144c192d624e44588243044224aa232c2c105c110fe15781e7053d10562db85f8870307dc10242bb83120aec1c0440d94ca28145224381815a0dfc2b9436b89722ecc16f824b16410c2e24a895685d313e44e489d680ff062c0ac4047808e01fa0e4c38105d20c2a07bc66d06d607241f68675156217744cf80950122116c07b83ed0cea0254048845b156217744cf805500a601442208a170982255448782af096a1a5414e84a50c7d03de029844101ee285a1b5c66d0cea1a34220840c83930254048845b0cea19b4220840d0ac6257a07bc673121d00061b58501081a10fc26f8a8f0862053433a85030ca2000423280f70a1a07243248a110b1216545d0436b80021a3407b8abf0cae00041f68509052210f431a862900a6013c54489d513a50006000836b081a1a321b5c0f70002072433a809301221a3428185010596194415b8a950cca25bc28080f70cea024404180130012105407a81c7130618320e4c6750cc2103428084410cb5000607b86570cea000423184eb0a2617a42cd82d506d6148431a8509039114864a6800086d713ac28985e90b36081e32382d4800303dc27580950122144c2ee899f06d60f1c103850708b6000432e85210cbd000614284eb0a2617a42cd805300a2013c31882d505a6067c12580008c63014c02882af0539) (ReplayFast.packedGroup 6 0x9b217cc00105f10e260008a4885cb000453441ab800206aa16bc0010a710b560008b108597000458142c3800227d2148c0010b5109c6000838884bb00043e642458002242a115c0010aad081e00086728393000432841c7800228920b6c00110ad04a600083ac824700041d140f580022d6205dc001017503be00085ba81c700042f9409d80020e3204ac0010139024e00083a680470004011409184c611f41078a1a810729ac25485b480ab10f44fb405392f225cc21688f080a3173459a404f80022dba00bc86302f5005600080ed1201004e066810e8013138428c4001959a2a4c028804f0002014c00483ed0252181a004c05301c60b74071801501060dc400489f7087a0abc04985a3154a07642f882068013013c02a8acd05aa020c0048001002e0dc41aa801301ea024420d853d1495024e04a80930989014e16a8acd154a09741f680e300a6014416c829d03b2025404984c50b4603ba00bc017010600541ba817a802f2b3407182d500aa014c02882d9053a005c141827d03b229dc12e83ed01df03bc4c984ed0c7a268c32040ef8c8a194c15c820681070144471804f1126020c566804f00aa0d441ce835307da047c0b680ef00a6014447682d50246038a0b6c2d501c6014c028829d02470b6448140ef85aa092c3228ac30c85020e566801705aa00041258055009e186430b808309e60d441a9839d07da134452b850e8107000430c8605179e14f40e340158002181c00a80010026002407780f101060144027827d0246260c2c8824481df03bc000860681df0024009800101de0054028804f0246186c33a840315990056029816d0029071e0e4805300a20a74157800100aa2ee4148416d85aa038c0008051038e27740b686190d2e19144c180fb05b22be4473416d85aa038c0e3828300a6015413e8a770122036c0ec89dd0c7605b416c894715f218f4509863e82db0b54000824b1306152c301860f0c2611ec115865f02d9081e35686a5081a1aa20e3c00100260024078404d85ca0132000c68d0002005c0e382070595097602a804f06aa0dc41a9401780a600560278009002a079410440018002005c0e3825d0595005e00081c7002e101c165401787da000416b82d5049601540278017082e0b0c5ec82710bca14cc33186870bde134229ac1bd05b90b5e4d48b610cf10006566841100010b56029804f04150b2e30d86748587038c028804f037a050a15ac43d13290a4630c861715ce184a138c63b0a1d091602a80511565071e0718051009e06cc0e3420781c6014402781bd029107263178606838b12dc59a419187520d42095c2b1172a266207bc4ef096e2f52000c00100aa014407b840b151a2b1a071c0e30c0e195c0c882910cea071430d866d09e22afc028804f0256050c06f80e90c52278c324412b8cea19b455885e90b36067c09586290482081c31a412b8cea19b455885e90b362afc029804f04e20b5c000824b025618d45ba8a18838b0a44566809101060154028840b158e072449a81c501d20912148cacd04bb10445668055009e2d7a0e4c051009e102c0a441c781d2050a095c05300a2013c14e82a3055e09745e8857a8237153445a40e38256045c566832d0cae024402a805300a2013c0098009032218a407a85ff024622dc54b819f1412100c08d866d133a177c2f485790b360b54157829d0c6a273c07d82b501c6236c43d88d506fa0722095c657012602440298051009e04ac09488810b4a0fb40c881c7059618d20e3c05300a20a745b082af13ce19fa0c8c6330d1904ae319868d0586037c0cf865710ee064431784f30a26179c29a812b01f6295432741918122020c08b81c7159a01540278403052206441aa487791de18d2317c3f90cd90b0e0488083022e071c0cf8acd0c66195c0498051009e048c4ee83ed08060b0c5478a9510ee18ba54ac6570122024c161804f152a0adc4944a9580a20adc46b4a8f80a21a5c329864505662f2a4f3c49513410b2e16582b7151d19e633f89e70bbe16c40ec8a450cf118ce5458a93012602441658a95132618ca549c9ab0a0203da4c9c05300a223b231dc4f109e618ea4a9c5ef12a6227a49ac04f00a2051a2f7ca930bde226a3f9cb5b0ead06be20381ae8ae3105c5e044a98ae2089a168c2d112690fce28483e70952139c136c99304d9049e1f98126876b0ed43f942f980ea0be45ed43c387860f040114565887220c217cc2f90ac92a2628885df0b822f5410f84b08a7713bc29d41cd839a08c410a4255839a0952494ca89110921be436886e9163021404c83b08ef725ec49484ad12e51dde027803711610c2e4b4830b12211dc63b8877b081a1dda5d0c6c30f6a0fe43e140bf817e0ec2177c2ef14c92dde1598a208217113c0854a2185aa28842f04a1788721fca35ccb77142e1ae25bbc0e10f0120ce21c883282db05b445e4b018dc61cb4070879885570ac41554a5196021c421f1c3bb07c518e6130863890ef21dc4ed4a178e2e038436443e3885e0eec51f89f907c5058e0b18ba0932f065406d424580022a3208ac2b31539035e06b811483a7139427084e703a6074412284a2914f08bc52843af86be285a0c8c191132d06ee1d781ba8a870df42a146318a0a229a0c9c5050c61057e0c9815e944b0eec51240d984de03620f5c23703d5151e0068546900f)) (q (ReplayFast.packedGroup 6 0x18c0748a4109c213945388687062a0c045518b23071e0d42058c50d016207545d082cb0e722b4439f42cb89da14345d0850f0bd2166c16587a908231ec41268a26859713b42868ba10a1e177c2e082cb0f4215ec3d642cb849a29620eac1d50e722e0c56887630e8e14dc35a41d589da07545c0850f0bd2166c2a587d10d9e14dc40040a98fbe02a43fd41d589da075428785dd133e1f340e9860285031f3433a41d58a1a2dac5c640b181621efc0aac73d16661eaa058c00501620b140aa87fb056e251a0aac15513021d0a0aac4f307522d4c17f815514b61fda0aac4f316d502c6282831b03e2087416280b106f62d2c49340b183aa141418d81f1090a1ab42288b230d2a139416580b10502055407a437b90522c5c10787d7086e1f62002c073000a03ac210831500e603ac210837b08220e9e1d7872286f701cc075842100c608961808352815f141449b8646800b1434002865f015e13b45d087bb0f7e268c0ec82830ab2017c106824b14b1074e279850f0bca14cc2ef85c1134611f456884b914b21ebc15c85a4800b001411280af03a6158c25c86de83a713cc1bd850f0bba16041d381d3070f1f7c1c3882283a713cc4d181d904f60a0c0e985590cba00f4471892301f61d4a1d3c4f30a1e17742c087c50fda21741c3c2b909f90dee5c084b90ac502be20180ae844b13cc28680c90ba61c8c28785df0b620594112836d88362582112c31b044714143d9416588f213945aa848c815f01cc05740c980e60fb409380af863614140f886a4800b0cb4064845f015e045c03183a9168a13b417f82c5000a251c1ac836d0cca1ce445685c30922089411187fb0f7e161c3ef40059126256c4ac80a7000a0dec29740af88be0cb424983a9091613b428885df0bd216242cd8737015e1b0c3d5873d157609340d082d305661c4a057c4ed0a2217a42cd85dd133e0b140b286530ff60bfc28885e50a66177c2e085b1058a29ac23e81d900660e1c1ac837713f60e9c10e855706f602bc4418897095a2a2439c4653856e2bb45b684c912d9059628885e90b3617742c085df0b12296c3fd865302ca1f7a329c54b1705122e1d4831b16a60bfc24587bb0f7e13b452d448b89e614442ee899f0916180c52d87fa891713cc28885e90b3617742c085e50a66177c2d885050d5e296c245847915ee129c25a81e70ca51abe33287d305a5155e2658987095a24b21dac3b50fe1059627981650aae272a329cbcd166a1d1a301c6650c0510860b687b88193124c32f8723140a290c27984210562098c28881b70bbe17742c4858113320aac0648bcc82cb194c15582b114aa059438384fd0d5d218e0dc8bbd019e05da42bc1f510132f0c5ce8b12900b06cc526469589060c5418083c10d291f4e12687588d4b1a5c13d827d03c61a923e7c1b90d0e28c44ff83a908ea0c54180869d15fd1f3625c8b928f8b12e44d082b90fb51ee60e4801d009d16ae2d5884c8f672a0c59147a7897a2e4a3c1c19d149516ae3af8a4f0fc1068e0de8535034606640a440eb83c603ac141455f837a16aa0c2cb8f104905463dc83ff0d85052e0de814a819327f4146818502ca03240a8855e8e770e3c2624347868e2c7239bc7db0f7621043ac8ab70fed13c627784f08db71cec36d4195932e065407cc0f904f91a1e34681e303c21a1a356c485077608ec58946a9833a0faa352c2e511ed1a5e273826b10bd1a3613d828301da05b2343c01502da09f233fc19d03320fa2289c5130cf3177c2c486758e961f2c52787fa874f09a41d344f189e213cc3e246738f2a1cdc52787828cdb2f0c1664663856e28f232fc7b908761c520abc723071a055c21a465787ea207a329c20f1395194620086da8c9f04f416e464981a203c2322c83b07fe1b8204ec2dd08e6027423b41038582040c14e428f851e0dda321c6990e4519064e280d08c27184c40f463f90420fe436e463d886e20b21dfc9c5077d18ee41584390e4912161dd84848c6b06a416e46338c520a8a317cb5d106902c600a80b08c53099c08780cd04f9128e25284a3072a2f2230dc6bb07f21e2a30cc83b08761caa30bc9f106a506fe0df825905c1184e1fc86da8523141c0fb826f170a0a420ddcb63037509be13789128c1f28544e38a268c0f048c1a8460585662682301ca3d100917fe13389dd0bce033415140d981b22ea22f9c1f7166117be0f781e10411179e07a89a88ba7278441a45bb837a0daa2d4c4ed071227fc51883ed04960abc28785f10bca10f42998be313ed15561de82d485bf06fc5d842b5837213b415a8477055e0e7416f824b0aa9169655584ca8387063c4f681c28b4712e42c8c20f159d15ee1078234843f296410f823485bf06e416f438789722dc2145c811030713b43e987b3101e0ae40c1858f0bfa28f440641838f9e2034107875081530ae413184ed1726266c52a85df0bba17a42e981830b1216042cd83870f9e0a2c51380a90f4d155e5b68bcd049a0c321c4c1b90c5a0e244ca42b5856a2ab22a6c2c5128d152e1268b6c8a7b083c5a445398b5e169c5a441c1831a044a0bcc0890132070200bc01702f10fce2c28176878706641f543ad816e01921b9c205101208220d5c08b012e02640ca818f03560dcc0bb43a796520a02115c25904550e8e1d9835917b9000600083f2871b00041e1426d8002) (ReplayFast.packedGroup 6 0x97c2f689d3005e012454d81db0c4a1d1c15882ab13322f34298828d042208b410a830d0ace11ec06584da81f31fec010c23309e614442ee899f0042177a06dc0db01f100862c48663004106de41283f5101d04863c583f10f1d047632b880a818f0ae45684007818e1efc06386df000e0ffc20080c707da1fec4068839056e2ab421e81b7033e07a2063c155018e08cc27985110bbe16243588ab70d91031e27982330a2217744cf85df0b12047457684bd000a031a08ec007024213cc28885dd0b02177c2bc811c846713cc33c8510823b04743c0412189e614442ee858104c60ac41468121036d04764e7811d1471084e1af843483a7107c42f4007800e1efc003815582aa1f02003c1d3000e13cc28785dd133e084c002884d156a211a095c75d108e1f7c0958a44842713cc003850f0bd2166c2ef85890af21e5412f82730ff61d7409587de83a7001c3fd41c5903a1b820c6c74b0ffa1fe455787ca80db12fc4b14007800e0014036899b0bbe16243d380c78eb62adc3ee406d89e6144a019c4e10d2e0c4c0b6400789e6063428785df0af21624019873709e6143c2ee85810bbe17042c485790b620f1c53d8a6b000e1cc455b8780800f2bf400340338fee1d2c57e8784800f00cc036847d09e6097c4e781db154e012417380c7000e14ac2b483b9084e10a45b884c3055608cc109418d831a1efc0c681c5000a074c3fd41e9875211c20e9c4f10a1e17742c086df10462f843ef41c5831a1e541408840831b074c0f4800509e2143c2f28533031a1ef43e081c50e7907a60c6877d0f762a6c39e418d831a074c4cd85e50a6607a40028825104207143a941e9831a1e2c40f8a9b0ea506360e9818d11c603ec3e686e0831b044c32d818d012e02144a3890304b60b420e9c7ab0ffa074c3fb41af85221dba07fc44f035d035e14a80d68197032c07f404b809607a2164c2670e810b0e2718ba4853f18fc425429182561fb2140c5150bba160454d874f0d6a1cfc3b18be10e8d093e32e8bc50221088e36483f90fa905362b2872a828b049c4b040af900e02a620e896080ef0c0418182c2800b001403b80a90a0e099c0fb824113d20a7c15180af13ba0afc099812f0c32288c239855f0e76128a057c0a9029a01de002850d0152141c13381f7053e0a8c0cc807713520afc3148547015e1d04111841f0d120512111c3890c5a06e451682ca80ef02a4133850703ee0a7c15181990c5202bc03b40a9800a13b428885df0b1200862d587c0800b0014010850704ce07dc14f82a3055e02a412089e9029a26a44ee89f903c204bc099821f05f22b442f88959087a108c21984730a89087e286821f07dd0536133850703ee0a7c1518199029a28dc51481310405053628381f704ce0a7c53682670a0e07dc14f82a3033209bc5c2829101ea0b5c17a85bf095502a601082670a0e07dc14f82a303320abc00289a913d618a42a3814d13422b442f884b50152088c03a869b08462562111c9eb03ee141c2ff82d7063e12aa0a6c9a903b2099c28381f7053e0a8c0cc862909da0abc1f68145029a100430a894d0c2105164d481e113d627741728144829b19a44a68666828b27ac133850703ee0a7c2ff82d7063e28ec34e8af480ef099c28381f7053e0a8c0cc8a290baa0b2403b808d012102a653383bb05a90246133850703ee0a8c0848b4701e901de51b8bc70405008600284930a1a0a2c0108077029a13b4048850f0bca14cc054850d082e0db407481448123024410fc5bb16f9053611183f5043e1ed2054ca75037a14d41258a4b09a2067457540778042001424984ed0a1a0a2c0a6850f0bba1604054838700ee1efa054c4ed029a143c2f4859b049e0a040a6824f01510e1e568850314b105361fa84010d961b1435986e90dd6098c15c820f097211f450d4077870e1b7a010c021029a01da127c9db0bbe17042768ad10972296433287391692093c4d1824d041e14a20a6c14d09da087c3dd87a30e7a1efc3d582b30b45053620380730299087e276821f0ff61d7456a854a843f13b425c821f17161f2c3a58b9b0b21087e33282c6829b03ac53a85350842292c18f867e80ef0084002850d0516124c03b822313b6177c2d885c1029a1efc39e87bb043e29aa0a6c9db0bbe16242d482cf071e074c3ef8729142210e40a68449105d0e3e2b184b91081088e4ed85e90b36088c0aa82818f52104439f422393b6177c0548589050101de2008b890ca22e1c36186c9041e13cc15c8b4e80430014286828b004202441b68a4101d21bbc272826b14e2076407a8077063e088a1b6c72300e603ac178c3af0841024628683fb12662e9c46484b9057220d4048875680431414002850d083e0bc4039868700420c7c35242f1800a14341fe865f09e6143c2ee899f0e46107c52183af07c610f415c89e4859704a423a42298e3e10e440d41a787620dda064c1e300860a0a058c7b708721c5203bc37b034e2c34414807709e608a42b6850e800b0014283826703ee2d5c15180af0162018c5c2826f0bde008c56289dd0266157c33889608163099c28381f7053e0a8c0cc8628815f099c28381f7053e2d5c46e82f1011e17fa002c005016201cc3e78687015e03240eac06301d22012064c50d01920db2057c3150906007c28280af15ee0ef45918bc307322c4a058c0050162)))) (q (q (q (ReplayFast.packedGroup 6 0x2c01f80090166101c0a540b3801200fc13e82df04ae02a413580f501660b640fd8193039e03fc0948367047e066445b8ac10dbd03fe23a844f149502ce27084e70a6a0b740d8809506620c742a7400b81520104039803f001202cc0058305003e0dc452580ff01e1002e054807301660b6401f80090016101c04e400b807e002403980a901660b6402080f1003e09e4108825703f6076452981cf05160a441b381291786002c4db800505ed002e25281c904e2002a059c257007e0b7c020800914a614d416e85750362025422680f1003e0c1414580b3061a0fa2059c59f026d02a601f8009016601cc13d84e109ce0a0c17180a90aea02fe05f854e816700fc004825701660b640ca84070292041416b41958166095c141827b04d22edc27284e10c92004401f8009032a1124529833f000a08b4124836305ef2b0442740b384ae0a0c059827b007e0b7c03984e109ce002416e85750362153c04a83210b3e06be19280c906ed00fe004891b007d069e17b82e2807f06bc01f80090a12099c4f589dd1352078442983bf059224244528107058206540fd834100df01bc03a8081011e069a1a0c50904da0b9417d8435168626bc17141c9897e2b020d7c03f1352002404881f700322294164403f807e06bc0e441a5871606920e4c20d03c20b2a0d7c073070e002418f81af050609f413580f4835f00241c3803f017f0834020827903c206bc24e820a807f0e1c1738073017e0a0c13e803f04d603241bb82f301e902fe1c38073017e0c9412b80b30682078c2dc83771162167a05fc38700120c8405f838700121414145838f04f62bbc0f081e30392035a1c7c00905160e1c18f80c902da03ac10f438780e60e3c13d827d00820e1c1cdc41f07fa25821c7c00904d6138427381d301d60e1e1d3842086db0e6c04a4341841a095c19f418f831e082c12382cc84e309c444942f794960b720e4c41f07a20bdc0e4433f84f6082413481f8867708b44de82dc867315d44d783e8819303245cb43318aea2f14086418383060c1210fc41f01ad068e0d18bbe835f2b5c2aa802281af0c3c06b833f0676227a06bc899068225d2004c0d7001206bc10f41e9816a07a2004c0d7001215c41c489ff04021bbc20e42d793520b3206bc3311516002416b80d708320cd651889ff047a0b340d5c19d03550cc616b800901ae107216bc51f001203a41c482d681d303a44aa430f92ee262c19e88a081af06cc07480d6861b11b44a9430386c20252175c5eb06ed05ce01f817285af1b4c4b042d593220a1e40b8aa885031b944b2413b82760b82138caa111f508ce403896083d326ec14140438086192206bc0d705b902a613d8269050100964a288e1050e243a004c009004a07a45bc80a9043f146459b84e105be297c13d41e9804a00240d781e914ea087c42741af8a3e146409f84e104f90096004802516f202a4004851914f2138413d81d9015d009600481e9004a14d40d789a904f60824134823317a506be0f4802503b2002442681af0467001442741e980122c62057c1af1099002e37d81e90ded0026004850d001602ba0c1c2eb066904ee11688b113da0ec2005c0090016060c13d89a9050609a409d8005043e0b845e98204843f060c14189a9027e143412b896107de14d44b782cc830714341008a750ae1002e004800b04f626a41348005041a082412b81f880170024286800b037a15c2005c0090016258410f81b6801707840f180090a1a105c53a8535007e035c4e0827900160b541b884750d3a2b02005c50d082e14d406b80e514ea095c16f80050016060c28584bf05ae254c1b382330ef60ccc09e400b8a1a105c29a82c1097e002c1388ac08017002c1bb81c905f30d6c04a4009859e0022176c26704210b9e1c580be85af27c44dc8b7e85ab0bb41824249849219b2168c92114d5035e13e80d702850b2e105829597a60b6a148c78308e90a065eb82da83870b8c0e182da8467227444184ad1145068e19c8330827b26144be84ad125504de4ad8893067a254206dc991127613244c5406d90aa04f2004c00900da0fb428f880680db036c20e806d026e053e1338507111e0b040fb8632826f093c46f86e3104e03ec3e140db81b629e425f84b912d1036e54588250dc2093c3e080fb14f212fc56d88e48013002406d80250a6a29d4157824b104e12e427b8a46826712fc4b4411790661cb206dc851004b29d418784130a3608040d14009946a147c5458a79097e009425f8133022e002456e864f05ba0b6c1418137039e07ec06d872b0972053a004c4bf02660024116872b034a12e44b3895d073e110438e41a5817e02f4171413394f204ca09ec85908861b62099c4bf0876009643681170a32138413d827d027a04fc09982e3120a2254472803f014a06044578025034908b604d8a0680130854327800904f908560ce849f01360b32108c27b04fa01044d641e98a421bca0d7c8470a422102036c87300d9058e4d482010a39055600f80f0825714b42884115961e1c4207cca170e31032e27684b91511012636683ff0fe900be08a816313b1001e00387bf000e0552010c70d15361bfa003c0211082008407c800709e614442f4859b0bbe16242d880050255001e0038117004203e43ca89d309e614442f4859b0bbe16240d784f30a22177c2c485dd0b02) (ReplayFast.packedGroup 6 0xa8a01fc6a10d3e14843514039807e002c03981e10172005401c81e300da02441c680bd01b501b601f824f0016035c01c81d905b60abc11685c900da0324584840d0c790326064883480db11540368b2b0f921bc4437885901f623aa064c40d106d00fe05c803f001600e403981e1002a0d7c2b080bd82ba0b8a01fc0c90a3e2c2c00480c90172002c03981e1002a0c4c16180d703b202f401f40c9801203242048b0a819300241f6800b00e6078405c801513b6177c2d880c909ba03ba07fc34d041503be1f6803f862600fc1808b3a807f276c2ef85c106b200fa064c00b03c2078c03982e504f2032427440d7801601cc05c80ef00121a5406b40db95b210c206bc009017229e400581e303c201cc07380ef062a036c093841b08aa001406b40db85ca081c28288570c61035e41e895e817f0d3c1cb80da817b1b6c582896a817300e40e140b78ba6268c58c406f90e6088202dc31300dd00e602d80390a3e0512048c3c102a6084a01cc05b00e6002c01c80ef04b2095c20d851909be024405b81a7012a05741b08434816f06a45cf819d05b9027e04a831100dd024600580090072016c20d824f00e603bc12c82570402024404a831100de0022048c519136a06a4027828080b701cc005803901de096412b820100120c4c043805b0449021e2428303038d016e0058073007203bc0f181e105ca00241898257040209e402d809900df0c04303405b87da002c004850103f6064c189825904ae0804125807303b2025422b81a900b6013c03783eb09d62c2c4ed85df0b622c244d18a450ded01be1f6831307ae13a4152847906a20e7403789db1615016e1f68313078e0cb41ef83d3054a2a1423c8351073a01bc4ed8873120e25ec4518989130a0294015805a80df177c2f285b10a6612342688842809f224c481811f11c500e6037804f0072021c53c833b0655021e032806f809e01cc12c825700120c5c04a806f010d013e0058073007203d40f081e304ae0804004804f06a60d541b281570245013e027808710fe085416e404f809e0f5c043c00b00e600e432180f4809f002c12b81fb00e600e407a854701a6013c0f189c50c9101be2298722809f14142528b9d07d500e600581e302a9002e01c828304f613842728269135201cc00587770012139c0378205009e1a540fc8bd3012e026c170845b02ba10c2027c039040a074413d84e10a32013c037c00904f613844d4807300720a0c272826900161ddc1358313040a0a5427084e703ea2024551403984f6138428c803900cb106c0a2404f824e106c1bd892e8073002401c827b00160a0c27084e504d226a4039877704ae07fc02f826b09ce0c4c019834d05fa0d6c1b981a9090a0dbc5d68176807f2c241bd84c3162d00e6141800b0012017c2ac400b841a002413d89a900e609ac12b800b0d1a0cfc12b84e10a32139c18a8aa31012106c112403789c2146420d400b84f6138428c89a904ae0cfc0028a34801300e4005800905be00dc53a8407037a08040ff82570712058c141827b136201cc3068a33089e0dca01bca5f00ca00dc1414039801600241e382cf00720a144d489dd13d6099c28481d9040207f44dd82e1114a0a8c157803500ca02e408481e10102022404f804f04ba090c04885c913e22a1401f806f027a24ac48b89851272130412a406f80de150c19785a1050e035c5008931123a24f445981ed114d01be48a897303d625ea01fc98f1232261c0f5897e807300e4005803f03661bbc10082e2807f01cc3438011001607a40328087010a096416682e08073002c01f81fd040200e403989fb001202dc13e84e709c209ac0b6819300de02f405f8217035d02fe11680ff07d6067405f40ff820a04e41f080bf875e116205ec2e1035a04d40a083e716860c940ac406f8016080401c81e900dd02de005803f040226ec171406f85c227bc032403f80e609ec0058283006e05b413484e109ce26ec004803f040a0b845e98247052e0b3418f86a8807f01cc13d800b050600dc0b684e109ce27ec00480b703fe01940c9813f026218341f389a7035d002e004800b007e01bc51882bf058202f2037c03f0012142413389eb10a601bc01f89eb04ce0024284800b10a626a41208687012227c454580be81af204c40a840d103103260b28b08817f12fc1fe841f03460b5201fc00b007e28c40d5800b007e27fc518823d001202f631682df012a113409489f6807f002c05f827d01da290401f80091236107c14580c9027602f42fd838b067103260c180d6817f00fc00580bf03660b8a05fc26b09c2139c03980091236074c14580c9034a087a020c4e509c2139c59d83eb06be116201fc03f00162904004891b073500fe039803f008102a649488d6807f09e413584e10016002412b82590a3200fc0d98143020a02545418ba28083002c13d84e1001201cc377828301ce146401fc4e109ce0a2c1fe841f03a60b9c064830e8017002c004850904ce00fc02080a9054629d4059c1f7077e0b22054ca7505d90106004800b0a12010416c888e8083002c01f80090082101c28e40418a12099c4d4821103f60a8a005c0a9007e0024039800b14ea0b8c0d88331008209f427384e104d609a42a7800901ea0c7c1654041807e002c03980a9008229d417181b1066200240f082e50596141405f400b80e6)) (q (ReplayFast.packedGroup 6 0x96c00b8b7b0c4e2df452e81b6802f005c00d808b011e1174039803704821c8c1f683a908dd006e005803700e6090400b863b0e4613b41f6801903b2006c5bd8b7d036e253415989d680372e1412081bb003601f41d48301051e0d3a00dcb85084100664d48036802f00dc5c2824100e60fb4005806f002e07640388019003601d40478a6d0ce21a0419581590d26079c0fe8085023a0c141d081a30cd502161d489cc80e3005c01b806f09da09040398071075e03d2038c1d907da03940808685028e04745be81fd053a0abc4a681b6802f00dc5c282410016099c51b80e5002e0214040808d14da01c412d82a11362083200bc1ef040a005c10d8a29123e075a042c3af004501ee13380e500f609fa021c50d04462e342ce8185053e2e6425d804280f7040413781fd028d01ce002807280ef275c07c806d029a0acc2768b2c80e713b4005850f0bbe170403b850f00e600fc30287e080ef06343fd40738bba267c2f28533007e2cd43a18b990eb501be0058909114a07cc5dd8af3147d01b638284390ea9017e31e883680b72cac41d40438b962cd200ac31308060052020c2c51696251a01fcadb15bd00e639d8350802b0ea400a403780162d2c005854c80671bf437c840d0de900961ea8474802f025c042825a802b0c041a7400b801600542af8008802b002c00b8241151628d401980250016005c4d481d91516090407584ed016e005417840338016005c1208722804b002c00b800913ba03944d481e104ce09040318509081622940fb80910036121c53e8722802f002c004807301d61084031801701d20ebc0058009002e018c0748722802f002c0758073084200242058025002e0eba012c00b0012102c391801783aa002200ac6710d21002e00582df001200544ee828304fa01cc0ec81e309c2005c0b683350a3201f401b8301075e0ea41bb835905e60d6c1a7802507da0abc0218873109e00cc2de85f90f8e148a01bc4e509c20c542508a77049202ca012c2df05b60b7412b81b10129005600582df001200dc0f08025007228c44ff862d002a0b0415f8201013d00e60048025151600dc13c81e103b2002c16f8173043a0b24108801901a6010415782c1057e025404989d500b611dc23782d9173a11341ca88a9007200fc021405b804a0b2400c800b05be00dc13c821100820afc160809501a627540048093055e2a2c0f0821d02e6078c0ec83ed0806053c4e280430ee2192414c805b06ee03fc427824b10a2212c2b589d680b721cc25f82c90032002415f82c101260e4c23a82d90441010e276863b134602ba020c2db03f60a72012c00b066a002c01b81e100e6002401289ab04020b6c17182af03fa05cc0ec82df048608b41228041069a0d2c1a184a508de10f401c82db055e2ab2020c00b006e009410082db045a00244d581e301e2033c00f817300822714068850b08920d8c1d483768083002c01b802504020b6c17182df00e608b4122800913560abc0fe81e301e2034c067801f02e60d1c2528b53069200140208435157a10f442880bf174216743e385250bea16244278a4f0fc501064df8376804b009416d818f05c500fe14f81850a42184a01cc06f0ee1009600580730012095c012803904ae1e0c16e846b172202ea01cc09d0362024c2374025806e078c00580250012100c00489ab0a1619040784025806e078c00580f104f2084401282d9149606740058ae300110096004840300e626ac0fd82570496076416f82dd036211a423680950d320c641a882ff000a213c31d80b113ae123c01285b509521d9201bc00b001209ec4d484e109ca0cd4324805f041a002413d84e5001626a403984e1066a192402f8043006e00e416c809c8073095c03982dd0362024c1ab40379352002c004827b09ca138419a864900be010c01b82d914960674005800903220d1423a40379352002c039800904f6139427083350c92017c12b804305be0b7423681b1012a00dc18c833e806f0d44004403396e221c42574017880600ca005c039001609f42708519028a00e4005803704f9002e01c827d04d6002c4ee807303c605b427084e7001200cc1898017045a016c01f8a4b021a03fc020403f89c2139c0ce83c2802f002400581e103c600e44ee827d00e605b41358033007e138418984e509ce005c04b809b021a01dc020401780da07e405c82590402021c03d801681730c4c17080ff035206d417c8b3a80f70c4c1808b3b06d20d42036c313094e215c57b403f89c200fa02dc297048e15741f5403f8a320fb40ec8a3509da02da01cc03900ca016c004800b03c2078c01c806d01ce02e415f80bd0582142413c803f090e006c18982a502460d3a01fc00b017200240f081e3007201b407382bf017a0abc545827903b209b401f807b10a2212c35586a709ea253203dc64512d6103436d403f801207840f180e7057e02f4545827903b200fa02dc3ed0012002c0f081e3007201b407380b9057e02f41608509151609e40ec807b054607f401f84870036016a01fc2af14fa09b401f8b0b16562b4458b407b80120f641ee83d305f6121c25f8a0d00362eac03d812306d902f618d85f303ee129424189b9098902e601c8509001609e444640b383f60b6a036c03900da019654580648123078400485e704ba185a036c00b0072142413c82110166) (ReplayFast.packedGroup 6 0x163c26985fd1479016e03081dd00b61f8c31c884e80b701840ee805b1516017c53585b50afe2bec53c87bc80bf29e4423405b80c2077402d85211099016e03081dd148a16bc505805b0fc2098410780830a060aa202dc06103ba29142da857f0b5e169c5578afd15161e8a005c06100021e3458b837b00b62c240ee8075161629e4005805e80eb2a6c030c75f00ea1d84030856309721d7203ac75d0ebe29e43ad84b7026501a6000878080cb00043cc406180c21d843a1874b056601a40328a2080d301843b087430e960acc556406588c61d5a030ca8b0e860004398875f0e961cf43ac875d09720182031c2b9056e1f2a030c82915da17d42fb875d0b12170423e8b7105560e8c2a9405d8c32017425c8b1880bb01742e9865f1632020452184f90572164202ec00114a22a2c51a85d315360202028c4ff0a0a1072026c6d10e3603843c44047882e2582022c7f30c5e2a6c09040438572286a01ec20f15022762019c9c900a100be1e583cd11d100a62cd857f0b1e00ba011c22f1571006e0bd8177019e0eda00cc88b112210b443e401783422da2009c329064e0224469400d81160cb45458065002e0034079801900c627fc0248bdf057e008c1158093167e00f44fb801d01c60e540f2837512d224344888951009a255a006c06508be022c54582cf050a0034030801b057e0b04049809500520b640198063002605d42c280c11196256c48188e30156046407e40338036022c032800d057e0b040308095005208041578a8b13f6023c02188cb12c2221c046834900fe248a014c2af151627fc04788cb058e12d404683191151006e0328a8b14620174465400d802e01940458a8b001a0abc15f82c10126006c16c822b0052018c4fb8013087a0e641ca88b711522ab401940298116019400b800d0582006c11582d904960afc0498a8b0052232c53f81c5110e2ce454d879480530de41968b01118221e446388bb008a00a436386e28053035414d810f0a8e22e430088bf00d205fc46180290462011a00dc0170415003654582cf14620a7406a800d00ea006c02ecb0114fe221c0218a9b010d006e14288c1118a22e402e88c2801b0a7403e800c802f01940458a8b03ee005c0798af100c628c402483c505260a640118b3f138a13a200bc1f71516005c0ff89ff00360abc465808d1601006e00b81ff13fe2a2c00d808e802f07cc00b82c101260a5c0fb845f15160b3c142808501220b64465889311c6256c45b89030186029c07e409193fe0abc465808d811a0b1a042c297055e021416c88b7006502164ff808e802f021400b80908037010c00d4085946207dc1f6809109da143c2f285330036092c46581c5011a133200dc07d1462006c08a863b010a01b2048ca311516023e58088ca8067023c019401981e60a7406a812f0031023e35e86b6808b137c022408b81162a2c119400d8406043c00e800d03c902360e284bb0e4d022e545841c8027057c009817481032ecc3ab400b896e002a00dc1bf0002020404a822b03e6006c00e800d03ca0812040c44b06ba0372031c9ff0712012412b8081045501261608634808b138c27380d88073018c000850703ee19dc024810304ae08ac18c81f11152011401c40878e62276c2ef85c10f021e542bd8796810b276c2ef84ed03ba09dc4d18a1c8103275422583bb13ee024c20e407f843207445dc407d8362119203dc2bf012901e6050807880eb073c104404180820016000800480e31214541822a8043033c42d401780862582002c07f002e001c16781b30042001403e807100ea031c39e40058a1a00141f2815100f6098c1d5407f804201f403f82af164d01fe03e802105c2092c59c407d8f2e2a6c3af407b8d760ffc3c74019819a2d0200bc007002e0fb400c8a9b056a1d7a00cc3ed056a1e5a00bc00703720b3c00b85150bbe15e42c489c900f6006403e82b900ed01f603a874680f727243af4017800e06e400b4005800a1f6203bc9d9169a2a72010c79515361d72003c00700020b3c01085e10bba267c2ef85890af213b4038875d00ea1cf415c8a11147a05a40cb40758bc2177c2d88a6b08fa179429985c10e921cbc25c8b390f5e076c5a884ca80e317842ef85890b622a6c3ca847d14d6032c339877e804300042f085dd133e13b40108071057201d43848a3d0e1501d62f085df0b122a6c3ca8a4f0e1901ce3c08a9b0e8501c63808a9b0e1d01be2ef85e90af216242cd802e809307dc54f40439706184c54d861a806f058435c4017802e1e52011c1b910c60fca00dc2e1053a06f40d8807f0892043a00cc36b0e7d005e1b58796802b14fc50181cc801714e4535400587fe1b22000c037151600dc4d481d90002002c3f187ff0ec2211442888cf109d0006002800b00e60004021801700321b6c328867d0d0e00544054019806e099c13d81d900322c144244019801600dc039800104ce005c13d81d90086277407381e101da006428484bf07da006c340896b0ff21a1c172801502162e245c38585049a12e416888f5010610ac3f4401b881a10fc1d0401994fa0bec506816f087a191402485cf0ba225aa00bc00b006e01cc000804304ce00640f08077075e121c53e4001806e2e1403983ed04ce002c00b850912122294083807b14da07bc00089f10045005e25f80730a1a002c00d8081011a))) (q (q (ReplayFast.packedGroup 6 0xe400285e10bca14cc01f802309a2092c26585df0b6229ac3ba81d9070100fe01e8039000a17842ef85b1059e124c52280410091008e0218015804600f400285e10bbe15e450a81df007227642c485b10bba0a14276803f00960054024404b89da17842ef85c10bba11f425c85ad09b62dc421e842307660d64022c42f000d010e01e80390bc2177c2e085b1059e1d1c535823515562ce200ac1f71222005451585e3018a012a011c03d000a000401c80230e6a07dc488872f0f2a00142f085e50a66177c2e08285059e2cbc11a806b167100e62f085df1392010c01c800100c100e62f085df139200e2021c5e10bbe272401c803d000217842f28533099a132c05685df139217042d882cf0f2a01ec29e86e6807b0004017803d15361e5c1268b390f2900f601780010bc217744cf803d0e5e1e5c15984ed147a1e5201fc47f0b8a136a01ec9a503b617842ee899f0bca14cc2ef85c10b1215e401e80470e92187c3a384ed167216b45978a3d046a09440c4837f0a9100f62f0803f007a0774021874300de00ba021c7030e021c2438584b9008500fe00085e10bbe16c401f8a7b0f2900fe01e80010bc2177c2e08489007e1e5201ec0010bc2177c2bc85b114d6123426b82730f29008603281b90c5a01d40108a3113fe06ac02d8137047a04a201bc0370e2d00c6018803c808312042f085e50a660a1429d84b714c603dc0e58045015a0102024c7730ef2008c3b7404183da094a01fc7970e621e0410787ae804306e401040078082001c02a803e800f002c0038049066901a64a9806480ab015453c804080ab01243aa8831105a01a43db404995160106036804900820154038874d0ed212e4021874480e301b40248a9b10062ccc4324055808201b402480010f0e1e54599873280830104041806c809301243b3800b000e01243f380010f3601b40dc807110c901260368007000a01cc00589ff1462012411582af074a01545564073800e18b400540718bc2177c2c489df169a0ab2036c8690fd61db4000879f04c20eac435404180021e72003c0070082045a003ca8b000e01b408b4007800e20aa036c06d0a3e002c202822880db147c005841300e21c843db86d704be29cc2bb858100da1f5a038c0010229000e052800280db13dc15c85d8801b00040064029973200a42fe406580ca29e4143813280d702b40f6406580021e24408880b15361d42023cb77033e0acc03b4041800201b408a8a9b0c7500be0178a8b0fee1d2c3ff8a9b010100fe545802e804712ec23d82850bc201145748b21160a0b1c2f280230b6e14cc5078497163e0df40568086805f1fdc01f87f9005e1fbc3fe8b4b00e100fe53c803e805f00bc01fc7ff00821fda017c02f008e1fe2017c02f12361fc2017c7ab00021e1412f87fd09761fdc23d84fb078e01ac36680fb0016103c0178415054e0ed41e4803f11d100be32a87fd0f561fdc000878500160f1c12f830710ea01fc032802f05fe2c544e1400980e61f6a001c0090005012e004804a810f002424d408580120af2041c76b1536219a035ca910015019e26c83ce80630024018406580120192010c37502ee00840bd400980ce177c00440678b12192c5648066801317840044067800218aa004c68f00160024000862b1522294c32c86090cde192c564858b0b062f8454586368013002c34786210a3e103c004862b0d0619ec033806b0b8d0206000878480ff07040cd847280bb1b0c02e871480fb00043c5407b94d61e52038c07114c901d6209838880e311ec25d85f50bee17e42d885b30a662a6424b832f099501a627d84bb056e2a1a018c1dd08fa09841078a1515a6188c2be8577006215bc2de8a0b145e089c25884b30bc6028c0b382390706061c2a04065953216c42e685af133e12ec532857315c22ad415d84cc80c7103c005406189721e52026c04d0e4e0c2436a405f919a2984468405d81c21df202dc0350035011e5b2800a808b13bc095849880870acc1634033890212f4019403f975e066c59e84308067083c13180428017002c019403980021e5a005c03f00d2002c0308039007e1f2c2ed87da807f0184005803f049a0ac42c3804706f500fe005826300c200e4022806300e9002e01f800b0f822c343d182b3008d00fe00580390f55002e005803380021e5c03087e100721ff442689d103ba210a005c061000200e4005803f15161ffc54d87f68017002c0308001008e0acc3ef8781097200cc3ed404780c2093400082d30b2a16642c985c10a66267c02d80470f2a083c51e84d500bd016e3ef84b9163628f4267852706b213dc21e8461141a1f92023c2d30b2a1624030860f0bc607741078840808b00e43fd403f8f0a00e601f806500b6002c537850d00020174022800d0072011a02ec065001629bc02e8485150601c45ef807b05b5019602d80050f76019442084b9108500fe030805b007e000403e878115361f6a03ec05b00c201f43c98a9b107d01f603084ef0a22177c2e0861d00c22104583879480eb083c02f406580c21f6c15c805b159617d44208589149d016e02d8065151601d402d80010f2a1e5c3be826300fa01d4030820f055216342de805b164a29e43c9407d857201d6034805b80b621143ed826100c21f6c420820f108612e402f82af05b6086c4928a79097d017e25c82a91436) (ReplayFast.packedGroup 5 0xd4000800f0076006a008c005009601140248046801f001402280490096006400783ad008e0044193805312b601440214053800a011402480350002014a007c005008a012401a8001001e014e236801a801f00140228049006a000400789bb0035003e4ad8019000a01140248035009605ec1bb8141016a17ac007821d10c2014c021c93f0086250201fc005009601140248047007d0086025800a801b00340104063801a27ca030c00d07b5017e00686be80a7003439c4051801a2d2a002c51f000901262078004808b104c002403989fe0012018c00d0fe100be28c80048053018c002401782c2005a00cc00d0589005e0028a91001a00140008055005e00645b2804900521df435d80170f2500a6002800d00aa000400c804916ca00bc01880290db900c60d08ae501c209d43d14019801a000402984f7005e015402480190efa1aec15b80fb034200c4028864d05de111422385970b2615442c1899f025a0a341448aed0072099411b80848033001402a8001009200640148a790db900a6006802f00521b2200cc00d00aa00040248053005e068457280e1000203cc1e380190f7a008c25d805e80330014006800101e60f1c27f8517117a07040bc846908da046c47f85eb0646004417a814100320112024c00d005e01243cb405595160012029c0050016012c545800d005e1ed40298ae500f9014e0028a910da9012e529800480931b8457287c0801b002c0028a91001900fe5b98048803317ac1918019003e015201ec03f1132010c44d40198032014c01e804a807f00f401f8970809301244ab405b96e6198449f803d1285015e029803d00310126024889280ab062c0ad404b91e62634216898680431aec36486bf0f4900364d5800100420032020c04111fa156c46d400d8002003401bc0f3119500ce15c8036801b00040258005152200dc0258001000a2a44305851f080a29e4019800d00b900ce00088870e4e00cc50f405180ce0ba2025c005000226ac0104049807e256a023c41d00a21462021c32f00c901061998064807f0cdc032403d867a019201cc05700c900c61fb806480470c2403240078866001a00ac38b1365001601c8015007e0014020847d0972008c018803c808300040204005800a2112020c0050f3100fe0028760807b00143f14039800a2142011c0050d150056002884e801308ec00340058bc200e40008015000200e42f085df0af200143fb85890046011c0044039800a1d6401187db04c2002c2f089df0bbe21042c482ad176a05a41578a310e49008e00080050f210056002802f0f221c9403787da800b00e43af8039000a00543a34005807a)) (q (ReplayFast.packedGroup 4 0x196c32e8007005e00e40fc84c706562444185806112922214462894111f20e1411b8027024a000a003c021000a000401481390721000600580110012012c0028045009200040098329045a016c4424001800a01140008007001a0024025804908be003c00a8019009a22244a0802713de018c47e80170ab500660008005008a001c07986c7015227bc0314015801e00340048007000a012c02280490002236c46b804d13de018c363400f800a01140008007001a0174004804b009200644888015001e238a00ac007000a0114024845f002a236a00cc0350002175c0fe81ff10c2221a00ac035128222ac4f7802d00c623f408c816b030201e2007c727009a008c24a811916ce00c2006c001000a01140038036801300040028007008a03cc465803300b9001e00c8007000a011400780150012232c01f846d02c2117c02f888511ae016447c4009800a0114000803f08ce037c42d80090032017c006842512890056002800f000e00fc236804e800f00440258005001e05840038015000a01240348467007a117c00d88930056010200ac049002a009200dc04b000a011436088d91296253c1e688210dd215cc3764007800a11b44ad8469001e012c024801b02e201a42f58057000d006e002846d001e012c02482eb00d1003e0028049008a) (ReplayFast.packedGroup 0 0x15401080050002011400540018002044400f801d022605f404c80970382)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16366 : (runProg 6 (evenMask 217) (s16366,get4 s16366 0) p16366).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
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
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h52 h63 h64 h84 h92 h93 h102 h106 h116 h118 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u54 := (R u118 Z2772 118)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u128 := (R u126 (R u118 Z3201 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u94 := (R u126 (R u118 Z3208 118) 126)
  have u117 := (R u126 (R u118 (R u102 Z2806 102) 118) 126)
  have u120 := (R u126 (R u118 (R u102 Z2812 102) 118) 126)
  have u114 := (R u126 (R u118 (R u102 Z2815 102) 118) 126)
  have u86 := (R u126 (R u118 (R u102 Z2818 102) 118) 126)
  have good : Claims4 f s16366 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5621 u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u84 Z1008 84),Z2262,Z3974⟩,⟨⟨(R u71 Z318 71),(R (R Z6808 u28 28) u92 92),(R u71 Z318 71),(R u71 Z318 71)⟩,(R (R Z1339 u94 94) u122 122),(R u57 Z2518 57),(R (R Z4572 u42 42) u106 106)⟩,⟨⟨Z522,(R (R Z7450 u28 28) u92 92),Z522,Z522⟩,(R u102 Z1739 102),(R u121 Z3047 121),(R (R Z4923 u86 86) u93 93)⟩,⟨⟨(R u7 Z710 7),(R (R Z7828 u52 52) u116 116),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u7 Z1990 7),Z3572,(R (R (R Z5330 u42 42) u93 93) u106 106)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5756 u42 42) u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1079,Z2295,(R (R (R Z4215 u42 42) u86 86) u106 106)⟩,⟨⟨(R u7 Z336 7),(R (R Z6879 u52 52) u116 116),(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z1390 u92 92),(R Z2660 u116 116),Z4656⟩,⟨⟨Z553,(R (R Z7643 u28 28) u92 92),Z553,Z553⟩,Z1808,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z5013 u42 42) u106 106)⟩,⟨Z770,(R Z2052 u38 38),Z3644,(R Z5418 u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R (R Z5775 u42 42) u106 106) u114 114) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u71 Z1167 71),(R u63 Z2407 63),(R Z4354 u117 117)⟩,⟨⟨Z387,(R (R Z7097 u28 28) u92 92),Z387,Z387⟩,Z1585,(R (R (R Z2873 u117 117) u120 120) u127 127),Z4800⟩,⟨⟨Z590,(R (R Z7734 u28 28) u92 92),Z590,Z590⟩,Z1836,Z3372,(R (R Z5222 u86 86) u93 93)⟩,⟨Z805,(R u121 Z2126 121),Z3803,(R (R (R Z5470 u42 42) u106 106) u120 120)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z5820 u120 120),(R u84 Z186 84),(R u84 Z186 84)⟩,(R u57 Z1242 57),(R u46 Z2456 46),Z4462⟩,⟨⟨Z452,(R (R Z7254 u28 28) u92 92),Z452,Z452⟩,(R (R Z1657 u92 92) u128 128),(R u121 Z2957 121),(R (R (R Z4865 u42 42) u106 106) u120 120)⟩,⟨⟨Z652,(R (R (R (R Z7764 u28 28) u52 52) u92 92) u116 116),Z652,Z652⟩,Z1908,Z3501,(R (R (R Z5275 u42 42) u86 86) u106 106)⟩,⟨(R u84 Z892 84),Z2236,Z3860,(R (R (R (R Z5548 u42 42) u93 93) u106 106) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5665 u42 42) u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R (R u84 Z1020 84) u92 92) u116 116),Z2276,(R (R Z4011 u42 42) u106 106)⟩,⟨⟨(R u71 Z322 71),(R (R Z6841 u28 28) u92 92),(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1362 u28 28),Z2570,(R (R (R Z4580 u42 42) u106 106) u120 120)⟩,⟨⟨Z535,(R (R Z7510 u52 52) u116 116),Z535,Z535⟩,Z1773,(R u121 Z3060 121),(R (R Z4933 u86 86) u117 117)⟩,⟨⟨(R u7 Z725 7),(R (R Z7842 u52 52) u116 116),(R u7 Z725 7),(R u7 Z725 7)⟩,(R u71 Z2007 71),Z3591,(R (R Z5353 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5761 u42 42) u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1101 u30 30) u54 54),(R u46 Z2302 46),(R (R Z4274 u42 42) u106 106)⟩,⟨⟨(R u7 Z342 7),(R (R Z6990 u52 52) u116 116),(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R Z1469 u30 30) u61 61),(R Z2664 u116 116),Z4702⟩,⟨⟨Z564,(R (R Z7665 u52 52) u116 116),Z564,Z564⟩,Z1816,Z3321,(R (R (R Z5017 u42 42) u106 106) u117 117)⟩,⟨Z787,(R u102 Z2067 102),Z3722,(R (R Z5427 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z5780 u42 42) u106 106) u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1175 71),Z2428,(R (R (R Z4382 u42 42) u93 93) u106 106)⟩,⟨⟨(R u1 Z398 1),(R (R Z7133 u28 28) u92 92),(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R Z1603 u93 93) u127 127),Z2888,(R (R (R Z4816 u42 42) u93 93) u106 106)⟩,⟨⟨(R Z597 u92 92),(R (R Z7740 u28 28) u92 92),(R Z597 u92 92),(R Z597 u92 92)⟩,Z1853,Z3388,(R (R (R Z5232 u86 86) u93 93) u120 120)⟩,⟨(R u1 Z814 1),Z2190,Z3823,(R Z5491 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5826 u114 114),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u121 Z1270 121),Z2487,(R Z4500 u117 117)⟩,⟨⟨Z478,(R (R Z7288 u52 52) u116 116),Z478,Z478⟩,(R u1 Z1672 1),(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4870 u114 114)⟩,⟨⟨(R u46 Z659 46),(R (R (R (R Z7768 u28 28) u52 52) u92 92) u116 116),(R u46 Z659 46),(R u46 Z659 46)⟩,(R u102 Z1954 102),Z3524,(R (R Z5288 u86 86) u117 117)⟩,⟨(R Z938 u20 20),Z2240,Z3864,(R Z5561 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5670 u42 42) u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1038,Z2286,(R Z4028 u114 114)⟩,⟨⟨(R u71 Z327 71),(R (R Z6845 u28 28) u92 92),(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1366 u28 28),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z4584 u42 42) u106 106)⟩,⟨⟨Z543,(R (R (R (R Z7595 u28 28) u52 52) u92 92) u116 116),Z543,Z543⟩,Z1792,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z4942 u42 42) u106 106)⟩,⟨⟨(R u71 Z740 71),(R (R Z7851 u52 52) u116 116),(R u71 Z740 71),(R u71 Z740 71)⟩,(R u71 Z2016 71),Z3609,(R (R (R Z5376 u42 42) u106 106) u114 114)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5765 u42 42) u106 106) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u7 Z1141 7),(R (R Z2344 u110 110) u125 125),Z4318⟩,⟨⟨(R u71 Z362 71),(R (R Z7020 u52 52) u116 116),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1554,(R (R Z2741 u54 54) u61 61),(R (R (R Z4774 u42 42) u86 86) u106 106)⟩,⟨⟨Z574,(R (R Z7687 u52 52) u116 116),Z574,Z574⟩,Z1820,Z3333,(R (R (R Z5198 u42 42) u86 86) u106 106)⟩,⟨Z794,(R Z2081 u120 120),Z3776,(R Z5439 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z5786 u42 42) u106 106) u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1202,Z2438,(R (R Z4410 u93 93) u120 120)⟩,⟨⟨(R u65 Z421 65),(R (R Z7172 u52 52) u116 116),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1614,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z4839 u42 42) u106 106)⟩,⟨⟨Z621,(R (R (R (R Z7746 u28 28) u52 52) u92 92) u116 116),Z621,Z621⟩,(R Z1867 u116 116),Z3434,(R (R (R Z5248 u42 42) u86 86) u106 106)⟩,⟨(R u65 Z849 65),Z2217,Z3829,(R (R Z5517 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5855 u114 114),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1288,(R Z2502 u110 110),(R (R Z4556 u42 42) u106 106)⟩,⟨⟨(R Z488 u106 106),(R (R Z7375 u52 52) u116 116),(R Z488 u106 106),(R Z488 u106 106)⟩,(R u65 Z1695 65),(R u57 Z3021 57),(R Z4886 u120 120)⟩,⟨⟨Z680,(R (R Z7801 u52 52) u116 116),Z680,Z680⟩,(R u118 (R u102 Z1962 102) 118),Z3534,(R (R Z5301 u86 86) u114 114)⟩,⟨(R u84 Z947 84),Z2248,Z3880,(R (R Z5608 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5702 u117 117) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1072 u86 86) u117 117),(R Z2290 u106 106),Z4042⟩,⟨⟨(R u71 Z331 71),(R (R Z6861 u52 52) u116 116),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1385,(R Z2635 u52 52),Z4630⟩,⟨⟨Z547,(R (R Z7625 u52 52) u116 116),Z547,Z547⟩,Z1797,(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128),(R (R Z4981 u42 42) u106 106)⟩,⟨(R u71 Z748 71),(R u71 Z2023 71),Z3617,(R (R Z5380 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5770 u42 42) u106 106) u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u7 Z1149 7),(R u62 (R u46 Z2358 46) 62),(R (R Z4332 u42 42) u106 106)⟩,⟨⟨(R u71 Z367 71),(R (R Z7058 u28 28) u92 92),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u63 Z1566 63),(R u63 Z2827 63),(R Z4785 u93 93)⟩,⟨⟨Z581,(R (R Z7716 u52 52) u116 116),Z581,Z581⟩,Z1827,Z3341,(R (R Z5208 u86 86) u93 93)⟩,⟨Z800,(R Z2105 u42 42),Z3786,(R (R Z5466 u42 42) u106 106)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5799 u120 120),(R Z162 u20 20),(R Z162 u20 20)⟩,(R u84 Z1225 84),(R Z2451 u127 127),(R (R Z4431 u42 42) u106 106)⟩,⟨⟨(R u65 Z428 65),(R (R Z7249 u28 28) u92 92),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1640,(R u57 Z2947 57),(R (R Z4861 u42 42) u106 106)⟩,⟨⟨(R Z646 u93 93),(R (R (R (R Z7757 u28 28) u52 52) u92 92) u116 116),(R Z646 u93 93),(R Z646 u93 93)⟩,Z1871,Z3470,(R (R (R (R Z5271 u42 42) u86 86) u106 106) u114 114)⟩,⟨Z864,Z2222,Z3837,(R (R (R Z5544 u42 42) u93 93) u106 106)⟩⟩,⟨⟨⟨(R Z269 u38 38),(R (R Z6738 u28 28) u92 92),(R Z269 u38 38),(R Z269 u38 38)⟩,Z1322,Z2507,(R (R (R Z4566 u42 42) u106 106) u114 114)⟩,⟨⟨(R Z492 u106 106),(R (R Z7444 u28 28) u92 92),(R Z492 u106 106),(R Z492 u106 106)⟩,(R u65 Z1703 65),(R u63 (R u57 Z3031 57) 63),Z4896⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z7815 u52 52) u116 116),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,Z1977,Z3564,(R (R (R Z5307 u86 86) u117 117) u120 120)⟩,⟨Z969,Z2252,Z3884,(R (R Z5612 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5626 u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R u84 Z1017 84) u92 92),Z2273,(R Z3982 u86 86)⟩,⟨⟨(R u71 Z319 71),(R (R Z6827 u52 52) u116 116),(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),(R u121 Z2547 121),(R (R (R Z4575 u42 42) u106 106) u117 117)⟩,⟨⟨Z525,(R (R (R (R Z7451 u28 28) u52 52) u92 92) u116 116),Z525,Z525⟩,(R u102 Z1751 102),(R u121 Z3048 121),(R Z4924 u86 86)⟩,⟨⟨(R u7 Z714 7),(R (R Z7830 u52 52) u116 116),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u7 Z1993 7),Z3575,(R (R Z5337 u93 93) u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5757 u42 42) u106 106) u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1082,(R u46 Z2297 46),(R (R (R Z4216 u42 42) u86 86) u106 106)⟩,⟨⟨(R u7 Z337 7),(R (R Z6883 u52 52) u116 116),(R u7 Z337 7),(R u7 Z337 7)⟩,(R Z1391 u92 92),(R Z2661 u116 116),(R Z4664 u120 120)⟩,⟨⟨Z555,(R (R (R (R Z7650 u28 28) u52 52) u92 92) u116 116),Z555,Z555⟩,Z1813,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z5014 u42 42) u106 106)⟩,⟨Z780,(R u102 Z2057 102),Z3649,(R (R (R Z5421 u42 42) u93 93) u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R (R Z5776 u42 42) u106 106) u114 114) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u71 Z1169 71),(R u63 Z2413 63),(R Z4358 u120 120)⟩,⟨⟨(R u1 Z389 1),(R (R Z7108 u28 28) u92 92),(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1600 u93 93),(R (R Z2874 u117 117) u120 120),(R (R Z4803 u42 42) u106 106)⟩,⟨⟨(R Z593 u92 92),(R (R Z7736 u28 28) u92 92),(R Z593 u92 92),(R Z593 u92 92)⟩,Z1848,Z3373,(R (R (R (R Z5225 u42 42) u86 86) u93 93) u106 106)⟩,⟨Z806,(R u121 Z2128 121),Z3805,(R (R Z5471 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z5821,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u57 Z1248 57),(R u46 Z2458 46),(R (R Z4474 u42 42) u106 106)⟩,⟨⟨Z454,(R (R (R (R Z7255 u28 28) u52 52) u92 92) u116 116),Z454,Z454⟩,(R (R (R Z1658 u92 92) u94 94) u128 128),(R u121 Z2961 121),(R (R Z4866 u42 42) u106 106)⟩,⟨⟨Z653,(R (R Z7765 u28 28) u92 92),Z653,Z653⟩,(R Z1923 u117 117),Z3505,(R (R Z5281 u86 86) u117 117)⟩,⟨(R u84 Z904 84),Z2237,Z3861,(R (R (R Z5549 u42 42) u93 93) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5666 u42 42) u106 106) u114 114),(R u65 Z20 65),(R u65 Z20 65)⟩,(R (R (R u84 Z1021 84) u92 92) u116 116),Z2277,(R (R Z4012 u42 42) u106 106)⟩,⟨⟨(R u71 Z324 71),(R (R Z6842 u28 28) u92 92),(R u71 Z324 71),(R u71 Z324 71)⟩,(R Z1363 u28 28),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z4581 u42 42) u106 106)⟩,⟨⟨Z538,(R (R Z7520 u52 52) u116 116),Z538,Z538⟩,Z1787,(R Z3069 u127 127),(R (R Z4934 u86 86) u120 120)⟩,⟨⟨(R u71 Z733 71),(R (R Z7844 u52 52) u116 116),(R u71 Z733 71),(R u71 Z733 71)⟩,(R u71 Z2010 71),Z3593,(R (R Z5373 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5762 u42 42) u106 106) u114 114),(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1102 u30 30) u54 54),(R u46 Z2304 46),(R (R Z4275 u42 42) u106 106)⟩,⟨⟨(R u7 Z343 7),(R (R Z6994 u28 28) u92 92),(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R Z1470 u30 30) u61 61),Z2665,(R Z4716 u117 117)⟩,⟨⟨(R Z569 u28 28),(R (R Z7671 u52 52) u116 116),(R Z569 u28 28),(R Z569 u28 28)⟩,Z1817,Z3323,(R (R (R Z5018 u42 42) u106 106) u120 120)⟩,⟨Z788,(R u102 Z2069 102),Z3756,(R (R Z5433 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5781 u42 42) u106 106),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1182,Z2429,(R (R (R Z4383 u42 42) u93 93) u106 106)⟩,⟨⟨(R u1 Z402 1),(R (R (R (R Z7135 u28 28) u52 52) u92 92) u116 116),(R u1 Z402 1),(R u1 Z402 1)⟩,(R Z1604 u127 127),(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z4817 u93 93)⟩,⟨⟨(R Z598 u92 92),(R (R Z7741 u28 28) u92 92),(R Z598 u92 92),(R Z598 u92 92)⟩,Z1857,Z3422,(R (R (R Z5237 u42 42) u86 86) u106 106)⟩,⟨(R u1 Z817 1),Z2194,Z3826,(R (R (R Z5511 u42 42) u93 93) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5833 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u121 Z1271 121),Z2489,(R Z4504 u120 120)⟩,⟨⟨Z480,Z7291,Z480,Z480⟩,(R u65 Z1689 65),Z3018,(R Z4872 u117 117)⟩,⟨⟨Z663,(R (R Z7780 u52 52) u116 116),Z663,Z663⟩,(R u118 (R u102 Z1956 102) 118),Z3527,(R (R Z5289 u86 86) u120 120)⟩,⟨(R Z940 u20 20),Z2241,Z3866,(R Z5564 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5694 u114 114) u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1044,Z2287,Z4030⟩,⟨⟨(R u71 Z328 71),(R (R (R (R Z6846 u28 28) u52 52) u92 92) u116 116),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1378,Z2613,Z4590⟩,⟨⟨Z544,(R (R Z7596 u28 28) u92 92),Z544,Z544⟩,Z1793,(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z4952 u93 93)⟩,⟨⟨(R u71 Z742 71),(R (R Z7852 u52 52) u116 116),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u71 Z2018 71),Z3614,(R (R Z5377 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5766 u42 42) u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u7 Z1145 7),(R (R Z2345 u110 110) u125 125),Z4322⟩,⟨⟨(R u71 Z363 71),(R (R Z7036 u52 52) u116 116),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u63 Z1557 63),(R (R Z2744 u54 54) u61 61),(R Z4775 u86 86)⟩,⟨⟨Z576,(R (R Z7694 u28 28) u92 92),Z576,Z576⟩,Z1822,Z3335,(R Z5200 u86 86)⟩,⟨Z796,Z2083,Z3778,(R (R Z5444 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5792 u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1203 u20 20),Z2440,(R Z4414 u93 93)⟩,⟨⟨(R u65 Z422 65),(R (R Z7192 u28 28) u92 92),(R u65 Z422 65),(R u65 Z422 65)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u57 Z2939 57),Z4840⟩,⟨⟨Z629,(R (R Z7749 u28 28) u92 92),Z629,Z629⟩,(R Z1868 u116 116),Z3437,(R (R (R Z5268 u42 42) u86 86) u106 106)⟩,⟨(R u65 Z854 65),Z2219,Z3830,(R (R (R Z5522 u42 42) u93 93) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5864 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z2503 u110 110) u128 128),(R (R Z4558 u42 42) u106 106)⟩,⟨⟨(R Z489 u106 106),(R (R Z7390 u52 52) u116 116),(R Z489 u106 106),(R Z489 u106 106)⟩,(R u65 Z1698 65),(R u57 Z3022 57),(R (R Z4890 u114 114) u117 117)⟩,⟨⟨Z689,(R (R Z7806 u52 52) u116 116),Z689,Z689⟩,(R u118 (R u102 Z1966 102) 118),Z3545,(R (R Z5303 u86 86) u117 117)⟩,⟨(R u84 Z948 84),Z2249,Z3881,(R (R Z5609 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5753 u42 42) u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,(R (R (R Z1073 u86 86) u93 93) u117 117),(R Z2291 u106 106),(R (R Z4082 u42 42) u106 106)⟩,⟨⟨(R u71 Z332 71),(R (R Z6867 u52 52) u116 116),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1386,Z2651,(R Z4636 u117 117)⟩,⟨⟨Z548,(R (R Z7630 u52 52) u116 116),Z548,Z548⟩,Z1799,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R Z4992 u42 42) u106 106)⟩,⟨(R u71 Z749 71),Z2024,Z3619,(R Z5391 u114 114)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5771 u42 42) u106 106) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u71 Z1158 71),(R u62 (R u46 Z2364 46) 62),Z4334⟩,⟨⟨(R u71 Z368 71),(R (R Z7072 u28 28) u92 92),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u63 Z1571 63),(R u63 Z2830 63),(R (R Z4789 u42 42) u106 106)⟩,⟨⟨Z583,(R (R Z7728 u52 52) u116 116),Z583,Z583⟩,Z1829,Z3351,(R Z5209 u86 86)⟩,⟨Z802,(R u121 Z2121 121),Z3787,(R (R (R Z5467 u42 42) u106 106) u114 114)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5800,(R Z164 u20 20),(R Z164 u20 20)⟩,(R (R Z1232 u86 86) u120 120),(R Z2452 u127 127),Z4434⟩,⟨⟨(R u65 Z430 65),(R (R Z7250 u28 28) u92 92),(R u65 Z430 65),(R u65 Z430 65)⟩,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R Z4862 u42 42) u106 106) u114 114)⟩,⟨⟨Z647,(R (R (R (R Z7761 u28 28) u52 52) u92 92) u116 116),Z647,Z647⟩,(R u102 Z1898 102),Z3471,(R (R (R Z5272 u42 42) u86 86) u106 106)⟩,⟨Z873,Z2223,Z3854,(R (R (R (R Z5545 u42 42) u93 93) u106 106) u114 114)⟩⟩,⟨⟨⟨(R u102 Z288 102),(R (R Z6754 u28 28) u92 92),(R u102 Z288 102),(R u102 Z288 102)⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),(R u57 Z2509 57),(R (R (R Z4567 u42 42) u106 106) u114 114)⟩,⟨⟨Z503,(R (R Z7445 u28 28) u92 92),Z503,Z503⟩,(R u65 Z1704 65),(R u57 Z3033 57),(R (R Z4898 u117 117) u120 120)⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z7817 u52 52) u116 116),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,(R u7 Z1981 7),Z3566,(R (R Z5310 u86 86) u120 120)⟩,⟨(R u84 Z997 84),Z2259,Z3885,(R (R (R Z5613 u42 42) u106 106) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5639 u114 114) u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R (R u84 Z1018 84) u92 92) u116 116),Z2274,Z3990⟩,⟨⟨(R u71 Z320 71),(R (R Z6839 u28 28) u92 92),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1341,(R u121 Z2548 121),(R (R (R Z4576 u42 42) u106 106) u117 117)⟩,⟨⟨Z526,(R (R Z7452 u28 28) u92 92),Z526,Z526⟩,(R (R Z1762 u106 106) u114 114),(R u121 Z3058 121),(R (R (R Z4927 u42 42) u86 86) u106 106)⟩,⟨⟨(R u7 Z716 7),(R (R Z7832 u52 52) u116 116),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u7 Z1996 7),Z3579,(R (R Z5342 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5758 u42 42) u106 106) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1088,(R u46 Z2299 46),(R (R Z4239 u86 86) u117 117)⟩,⟨⟨(R u7 Z339 7),(R (R Z6957 u52 52) u116 116),(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1392 u92 92),(R Z2662 u116 116),(R Z4686 u114 114)⟩,⟨⟨Z557,(R (R Z7651 u28 28) u92 92),Z557,Z557⟩,Z1814,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R (R Z5015 u42 42) u106 106) u114 114)⟩,⟨Z783,(R u102 Z2058 102),Z3691,(R (R Z5425 u93 93) u114 114)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5777 u42 42) u106 106) u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u71 Z1171 71),(R u63 Z2418 63),Z4362⟩,⟨⟨(R u1 Z392 1),(R (R Z7128 u28 28) u92 92),(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R Z1601 u93 93) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127),Z4804⟩,⟨⟨(R Z595 u92 92),(R (R Z7738 u28 28) u92 92),(R Z595 u92 92),(R Z595 u92 92)⟩,Z1849,Z3382,(R (R Z5227 u86 86) u93 93)⟩,⟨Z808,(R Z2131 u106 106),Z3806,Z5476⟩⟩,⟨⟨⟨Z189,(R (R Z5824 u114 114) u117 117),Z189,Z189⟩,(R u57 Z1250 57),Z2461,Z4478⟩,⟨⟨Z469,(R (R Z7256 u28 28) u92 92),Z469,Z469⟩,(R u1 Z1663 1),(R u121 Z2962 121),Z4868⟩,⟨⟨(R u46 Z656 46),(R (R (R (R Z7766 u28 28) u52 52) u92 92) u116 116),(R u46 Z656 46),(R u46 Z656 46)⟩,(R u102 Z1951 102),Z3519,(R Z5283 u86 86)⟩,⟨(R (R Z915 u86 86) u114 114),Z2238,Z3862,(R Z5552 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5668 u42 42) u106 106) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R (R u84 Z1022 84) u92 92) u116 116),Z2278,Z4014⟩,⟨⟨(R u71 Z325 71),(R (R Z6843 u28 28) u92 92),(R u71 Z325 71),(R u71 Z325 71)⟩,(R Z1364 u28 28),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z4582 u42 42) u106 106)⟩,⟨⟨Z540,(R (R (R (R Z7529 u28 28) u52 52) u92 92) u116 116),Z540,Z540⟩,Z1788,Z3071,Z4937⟩,⟨⟨(R u71 Z736 71),(R (R Z7846 u52 52) u116 116),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u71 Z2012 71),Z3594,(R (R Z5374 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5763 u42 42) u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u7 Z1132 7),Z2310,(R (R Z4276 u42 42) u106 106)⟩,⟨⟨(R u7 Z344 7),(R (R (R (R Z6999 u28 28) u52 52) u92 92) u116 116),(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R Z1472 u30 30) u61 61),Z2735,(R Z4722 u120 120)⟩,⟨⟨(R Z571 u28 28),(R (R Z7680 u52 52) u116 116),(R Z571 u28 28),(R Z571 u28 28)⟩,Z1818,Z3325,(R (R Z5019 u42 42) u106 106)⟩,⟨Z790,(R u102 Z2071 102),Z3763,(R Z5437 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R (R Z5783 u42 42) u106 106) u117 117) u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1197,Z2432,(R (R (R Z4384 u42 42) u93 93) u106 106)⟩,⟨⟨(R u65 Z415 65),(R (R Z7156 u52 52) u116 116),(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R Z1605 u93 93) u127 127),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z4828 u42 42) u106 106)⟩,⟨⟨Z599,(R (R Z7743 u28 28) u92 92),Z599,Z599⟩,Z1859,Z3425,(R Z5239 u86 86)⟩,⟨(R u1 Z823 1),Z2207,Z3827,(R (R Z5515 u93 93) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5844 u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u121 Z1276 121),Z2498,(R (R Z4554 u42 42) u106 106)⟩,⟨⟨Z483,(R (R Z7305 u52 52) u116 116),Z483,Z483⟩,(R u65 Z1692 65),(R u63 (R u57 Z3019 57) 63),(R Z4873 u120 120)⟩,⟨⟨(R u46 Z667 46),(R (R Z7789 u52 52) u116 116),(R u46 Z667 46),(R u46 Z667 46)⟩,(R u102 Z1957 102),Z3528,(R Z5290 u86 86)⟩,⟨(R Z942 u20 20),Z2242,Z3868,(R (R (R Z5573 u93 93) u114 114) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5698 u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1046,Z2288,(R Z4036 u117 117)⟩,⟨⟨(R u71 Z329 71),(R (R Z6847 u28 28) u92 92),(R u71 Z329 71),(R u71 Z329 71)⟩,Z1379,Z2632,Z4602⟩,⟨⟨Z545,(R (R Z7610 u52 52) u116 116),Z545,Z545⟩,Z1794,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z4956 u42 42) u106 106)⟩,⟨(R u71 Z745 71),(R u71 Z2021 71),Z3615,(R (R (R Z5378 u42 42) u106 106) u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5768 u42 42) u106 106) u114 114),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u7 Z1146 7),(R (R Z2346 u110 110) u125 125),(R (R Z4330 u42 42) u106 106)⟩,⟨⟨(R u71 Z365 71),(R (R Z7043 u28 28) u92 92),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1559,Z2825,(R (R Z4780 u86 86) u117 117)⟩,⟨⟨Z577,(R (R (R (R Z7695 u28 28) u52 52) u92 92) u116 116),Z577,Z577⟩,Z1823,Z3337,(R Z5203 u86 86)⟩,⟨Z798,(R u57 Z2095 57),Z3783,(R (R Z5464 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5793 u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1205 u20 20),(R Z2448 u127 127),(R (R Z4429 u42 42) u106 106)⟩,⟨⟨(R u65 Z424 65),(R (R Z7217 u28 28) u92 92),(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u57 Z2941 57),(R (R Z4859 u42 42) u106 106)⟩,⟨⟨Z632,(R (R Z7751 u28 28) u92 92),Z632,Z632⟩,(R Z1869 u116 116),Z3443,(R (R (R Z5269 u42 42) u86 86) u106 106)⟩,⟨(R u65 Z856 65),Z2220,Z3833,(R (R (R Z5542 u42 42) u93 93) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5866 u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z2504 u110 110) u128 128),(R (R Z4562 u42 42) u106 106)⟩,⟨⟨(R Z490 u106 106),(R (R Z7397 u52 52) u116 116),(R Z490 u106 106),(R Z490 u106 106)⟩,(R u65 Z1700 65),(R u63 (R u57 Z3029 57) 63),(R Z4892 u114 114)⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z7810 u52 52) u116 116),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,(R u118 (R u102 Z1969 102) 118),Z3546,(R (R Z5304 u86 86) u120 120)⟩,⟨(R u84 Z950 84),Z2250,Z3882,(R (R Z5610 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5754 u42 42) u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R (R Z1074 u86 86) u93 93) u117 117),(R Z2292 u106 106),(R (R Z4084 u42 42) u106 106)⟩,⟨⟨(R u71 Z333 71),(R (R Z6872 u52 52) u116 116),(R u71 Z333 71),(R u71 Z333 71)⟩,(R Z1388 u92 92),Z2655,(R Z4638 u120 120)⟩,⟨⟨Z550,(R (R Z7632 u52 52) u116 116),Z550,Z550⟩,Z1802,(R (R (R Z3121 u92 92) u116 116) u122 122),Z4993⟩,⟨(R u71 Z751 71),Z2030,Z3620,(R Z5394 u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5772 u42 42) u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u71 Z1163 71),Z2401,(R Z4346 u114 114)⟩,⟨⟨(R u71 Z369 71),(R (R Z7080 u52 52) u116 116),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1574,(R u63 Z2836 63),Z4797⟩,⟨⟨Z585,(R (R Z7732 u52 52) u116 116),Z585,Z585⟩,Z1831,Z3353,(R (R (R Z5212 u42 42) u86 86) u106 106)⟩,⟨Z803,(R u121 Z2123 121),Z3789,(R (R Z5468 u42 42) u106 106)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z5803 u114 114) u117 117),(R Z166 u20 20),(R Z166 u20 20)⟩,Z1235,(R Z2453 u127 127),Z4450⟩,⟨⟨(R u65 Z431 65),(R (R Z7252 u28 28) u92 92),(R u65 Z431 65),(R u65 Z431 65)⟩,(R (R (R Z1655 u92 92) u94 94) u128 128),(R u121 Z2955 121),(R (R Z4863 u42 42) u106 106)⟩,⟨⟨(R Z649 u93 93),(R (R Z7762 u28 28) u92 92),(R Z649 u93 93),(R Z649 u93 93)⟩,(R u102 Z1899 102),Z3498,(R (R (R (R Z5273 u42 42) u86 86) u106 106) u117 117)⟩,⟨Z882,Z2224,Z3858,(R (R (R Z5546 u42 42) u93 93) u106 106)⟩⟩,⟨⟨⟨(R Z294 u86 86),(R (R Z6769 u28 28) u92 92),(R Z294 u86 86),(R Z294 u86 86)⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),(R u57 Z2512 57),(R (R (R Z4568 u42 42) u106 106) u114 114)⟩,⟨⟨Z514,(R (R Z7446 u28 28) u92 92),Z514,Z514⟩,Z1706,(R u57 Z3034 57),(R Z4901 u120 120)⟩,⟨⟨Z705,(R (R Z7821 u52 52) u116 116),Z705,Z705⟩,(R u7 Z1984 7),Z3568,(R (R Z5317 u42 42) u106 106)⟩,⟨(R u84 Z999 84),Z2260,Z3886,(R (R (R Z5614 u42 42) u106 106) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5663 u42 42) u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,(R (R u84 Z1019 84) u116 116),Z2275,(R (R Z4010 u42 42) u106 106)⟩,⟨⟨(R u71 Z321 71),(R (R Z6840 u28 28) u92 92),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1358,(R (R Z2556 u114 114) u117 117),(R (R (R Z4578 u42 42) u106 106) u120 120)⟩,⟨⟨Z529,(R (R Z7488 u52 52) u116 116),Z529,Z529⟩,Z1765,(R u121 Z3059 121),(R Z4928 u86 86)⟩,⟨⟨(R u7 Z719 7),(R (R Z7835 u52 52) u116 116),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u7 Z1997 7),Z3589,Z5344⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5759 u42 42) u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z1098 u30 30) u54 54),(R u46 Z2300 46),(R Z4248 u86 86)⟩,⟨⟨(R u7 Z341 7),(R (R Z6980 u52 52) u116 116),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1461,(R Z2663 u116 116),(R Z4688 u114 114)⟩,⟨⟨Z561,(R (R Z7658 u52 52) u116 116),Z561,Z561⟩,Z1815,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z5016 u42 42) u106 106)⟩,⟨Z785,Z2061,Z3703,(R Z5426 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z5779 u42 42) u106 106) u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1172 71),(R u63 Z2420 63),(R Z4370 u93 93)⟩,⟨⟨(R u1 Z396 1),(R (R Z7132 u28 28) u92 92),(R u1 Z396 1),(R u1 Z396 1)⟩,(R (R Z1602 u93 93) u127 127),(R (R Z2876 u120 120) u127 127),(R Z4813 u93 93)⟩,⟨⟨(R Z596 u92 92),(R (R (R (R Z7739 u28 28) u52 52) u92 92) u116 116),(R Z596 u92 92),(R Z596 u92 92)⟩,Z1851,Z3385,(R (R (R Z5231 u86 86) u93 93) u117 117)⟩,⟨Z809,Z2189,Z3809,Z5479⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5825 u114 114) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u121 Z1265 121),Z2485,(R Z4492 u114 114)⟩,⟨⟨Z472,(R (R Z7263 u52 52) u116 116),Z472,Z472⟩,(R u1 Z1668 1),(R u121 Z2963 121),Z4869⟩,⟨⟨Z657,(R (R Z7767 u28 28) u92 92),Z657,Z657⟩,(R u118 (R u102 Z1953 102) 118),Z3521,(R (R Z5286 u86 86) u114 114)⟩,⟨Z917,Z2239,Z3863,(R (R Z5560 u93 93) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5669 u42 42) u106 106) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1032,Z2285,(R Z4026 u114 114)⟩,⟨⟨(R u71 Z326 71),(R (R Z6844 u28 28) u92 92),(R u71 Z326 71),(R u71 Z326 71)⟩,(R Z1365 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z4583 u42 42) u106 106)⟩,⟨⟨Z541,(R (R Z7594 u28 28) u92 92),Z541,Z541⟩,Z1791,(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z4938 u93 93)⟩,⟨⟨(R u71 Z739 71),(R (R Z7848 u52 52) u116 116),(R u71 Z739 71),(R u71 Z739 71)⟩,(R u71 Z2013 71),Z3596,(R (R Z5375 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5764 u42 42) u106 106) u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u7 Z1135 7),(R (R Z2342 u110 110) u125 125),(R Z4314 u93 93)⟩,⟨⟨(R u71 Z361 71),(R (R Z7000 u28 28) u92 92),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1553,(R (R Z2740 u54 54) u61 61),(R Z4734 u86 86)⟩,⟨⟨Z573,(R (R Z7683 u52 52) u116 116),Z573,Z573⟩,Z1819,Z3326,(R (R Z5194 u86 86) u93 93)⟩,⟨Z791,Z2074,Z3775,Z5438⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z5784 u42 42) u106 106) u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1198,Z2434,(R Z4386 u93 93)⟩,⟨⟨(R u65 Z418 65),(R (R Z7170 u52 52) u116 116),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1606,(R (R Z2902 u54 54) u64 64),(R Z4834 u117 117)⟩,⟨⟨Z620,(R (R Z7745 u28 28) u92 92),Z620,Z620⟩,(R Z1865 u116 116),Z3428,(R (R Z5243 u86 86) u117 117)⟩,⟨(R u65 Z843 65),Z2212,Z3828,(R Z5516 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5847 u117 117) u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u121 Z1277 121),(R (R Z2501 u110 110) u128 128),(R (R Z4555 u42 42) u106 106)⟩,⟨⟨Z487,(R (R Z7361 u28 28) u92 92),Z487,Z487⟩,(R u65 Z1694 65),(R u57 Z3020 57),Z4876⟩,⟨⟨Z679,(R (R Z7792 u52 52) u116 116),Z679,Z679⟩,(R u118 (R u102 Z1960 102) 118),Z3531,(R (R (R Z5299 u86 86) u114 114) u117 117)⟩,⟨(R u84 Z945 84),Z2247,Z3875,(R (R Z5588 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5699 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1070 u86 86) u93 93),(R Z2289 u106 106),(R Z4038 u120 120)⟩,⟨⟨(R u71 Z330 71),(R (R Z6854 u52 52) u116 116),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1384,(R Z2634 u52 52),Z4614⟩,⟨⟨Z546,(R (R Z7616 u52 52) u116 116),Z546,Z546⟩,Z1796,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z4969 u42 42) u93 93) u106 106)⟩,⟨(R u71 Z746 71),(R u71 Z2022 71),Z3616,(R (R (R Z5379 u42 42) u106 106) u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5769 u42 42) u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u7 Z1148 7),(R u62 (R u46 Z2351 46) 62),(R (R Z4331 u42 42) u106 106)⟩,⟨⟨(R u71 Z366 71),(R (R Z7051 u52 52) u116 116),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u63 Z1560 63),Z2826,(R Z4782 u86 86)⟩,⟨⟨Z579,(R (R Z7696 u28 28) u92 92),Z579,Z579⟩,Z1825,Z3339,(R (R Z5205 u86 86) u120 120)⟩,⟨Z799,(R u57 Z2097 57),Z3784,(R (R Z5465 u42 42) u106 106)⟩⟩,⟨⟨⟨Z159,Z5794,Z159,Z159⟩,(R u84 Z1213 84),(R Z2450 u127 127),(R (R Z4430 u42 42) u106 106)⟩,⟨⟨(R u65 Z427 65),(R (R Z7248 u28 28) u92 92),(R u65 Z427 65),(R u65 Z427 65)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u57 Z2946 57),(R (R Z4860 u42 42) u106 106)⟩,⟨⟨Z638,(R (R (R (R Z7752 u28 28) u52 52) u92 92) u116 116),Z638,Z638⟩,(R Z1870 u116 116),Z3445,(R (R (R Z5270 u42 42) u86 86) u106 106)⟩,⟨Z859,Z2221,Z3835,(R (R (R Z5543 u42 42) u93 93) u106 106)⟩⟩,⟨⟨⟨Z247,(R (R Z5869 u117 117) u120 120),Z247,Z247⟩,(R (R Z1312 u28 28) u58 58),(R (R Z2506 u110 110) u128 128),(R (R Z4564 u42 42) u106 106)⟩,⟨⟨(R Z491 u106 106),(R (R Z7413 u28 28) u92 92),(R Z491 u106 106),(R Z491 u106 106)⟩,(R u65 Z1701 65),(R u63 (R u57 Z3030 57) 63),(R Z4894 u117 117)⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z7813 u52 52) u116 116),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,(R (R u102 Z1972 102) u110 110),Z3563,(R Z5305 u86 86)⟩,⟨(R u84 Z952 84),Z2251,Z3883,(R (R (R Z5611 u42 42) u106 106) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z5755 u42 42) u106 106) u114 114),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1077,(R Z2294 u106 106),(R (R Z4197 u86 86) u93 93)⟩,⟨⟨Z334,(R (R Z6876 u52 52) u116 116),Z334,Z334⟩,(R Z1389 u92 92),Z2656,(R Z4652 u114 114)⟩,⟨⟨Z551,(R (R Z7641 u52 52) u116 116),Z551,Z551⟩,Z1805,(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128),(R (R Z5012 u42 42) u106 106)⟩,⟨Z758,Z2047,Z3642,Z5395⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5774 u42 42) u106 106) u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u71 Z1165 71),(R u63 Z2404 63),Z4350⟩,⟨⟨(R u71 Z370 71),(R (R Z7085 u28 28) u92 92),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1584,(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z4799 u93 93)⟩,⟨⟨Z587,(R (R Z7733 u28 28) u92 92),Z587,Z587⟩,Z1833,Z3357,(R (R Z5218 u86 86) u117 117)⟩,⟨Z804,(R u121 Z2125 121),Z3801,(R (R (R Z5469 u42 42) u106 106) u117 117)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z5819 u117 117),(R u84 Z183 84),(R u84 Z183 84)⟩,(R u57 Z1239 57),Z2454,(R Z4454 u117 117)⟩,⟨⟨Z440,(R (R Z7253 u28 28) u92 92),Z440,Z440⟩,(R (R Z1656 u94 94) u128 128),(R u121 Z2956 121),(R (R (R Z4864 u42 42) u106 106) u117 117)⟩,⟨⟨(R Z651 u93 93),(R (R Z7763 u28 28) u92 92),(R Z651 u93 93),(R Z651 u93 93)⟩,(R u102 Z1902 102),Z3500,(R (R (R (R Z5274 u42 42) u86 86) u106 106) u120 120)⟩,⟨Z884,Z2225,Z3859,(R (R (R (R Z5547 u42 42) u93 93) u106 106) u117 117)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R (R Z6783 u28 28) u92 92),(R u7 Z317 7),(R u7 Z317 7)⟩,(R (R Z1338 u92 92) u122 122),(R u57 Z2515 57),(R (R Z4570 u42 42) u106 106)⟩,⟨⟨Z515,(R (R Z7449 u28 28) u92 92),Z515,Z515⟩,Z1712,(R u121 Z3046 121),(R Z4922 u86 86)⟩,⟨⟨(R u7 Z707 7),(R (R Z7825 u52 52) u116 116),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u7 Z1986 7),Z3570,(R Z5324 u120 120)⟩,⟨(R u84 Z1002 84),Z2261,(R (R Z3935 u42 42) u106 106),(R (R Z5615 u42 42) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16366 ok16366)
