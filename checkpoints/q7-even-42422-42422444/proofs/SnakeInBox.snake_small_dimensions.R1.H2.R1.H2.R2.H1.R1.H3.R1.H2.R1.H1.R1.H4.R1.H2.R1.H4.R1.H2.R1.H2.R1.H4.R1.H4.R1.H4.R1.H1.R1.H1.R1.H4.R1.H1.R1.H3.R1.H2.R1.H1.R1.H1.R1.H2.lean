import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s18530 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080947480969297944) (lf 57349) (lf 57349)) (node (lf 10847144912192639614982) (lf 1035933474257109050) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 136904298930389) (lf 8191029990041315360788) (lf 136904298930389) (lf 136904298930389)) (lf 3211591)) (node (node (lf 24740957921293) (lf 8265006121918684200988) (lf 24740957921293) (lf 24740957921293)) (node (lf 12282388627) (lf 9371972915721065496640) (lf 12282388627) (lf 12282388627)) (node (lf 127558718357668) (lf 118757993938976) (lf 127558718357668) (lf 127558718357668)) (lf 3506553)) (node (node (lf 117108525703317) (lf 9371810775139363586092) (lf 117108525703317) (lf 117108525703317)) (node (lf 13356277955) (lf 9150666050922397696102) (lf 13356277955) (lf 13356277955)) (lf 1144045712428351662) (lf 9328721972)) (node (node (lf 4228128799) (lf 1008918473160097844) (lf 4228128799) (lf 4228128799)) (node (lf 1695823) (lf 8781397851398063046664) (lf 1695823) (lf 1695823)) (lf 3350935) (lf 126452897726536))) (node (node (node (lf 1335435) (lf 7822338305145354944536) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 1008918473160097850) (lf 1400875) (lf 1400875)) (node (lf 1843405) (lf 91269397528596) (lf 1843405) (lf 1843405)) (lf 3391829)) (node (node (lf 1187979) (lf 8265096193911231774748) (lf 1187979) (lf 1187979)) (node (lf 1581239) (lf 1117009263874179144) (lf 1581239) (lf 1581239)) (node (lf 135805189808295) (lf 107763280150566) (lf 135805189808295) (lf 135805189808295)) (lf 702645114081869848)) (node (node (lf 1253401) (lf 1035922479409578028) (lf 1253401) (lf 1253401)) (node (lf 55531042086981) (lf 6124985639985762959368) (lf 55531042086981) (lf 55531042086981)) (lf 2023651) (lf 139646432870411)) (node (node (lf 14966579351) (lf 1080983764853276724) (lf 14966579351) (lf 14966579351)) (node (lf 1794259) (lf 104462731952136) (lf 1794259) (lf 1794259)) (lf 3244303) (lf 1026943869403299936))) (node (node (node (lf 13221568645) (lf 819740897712701468) (lf 13221568645) (lf 13221568645)) (node (lf 96768634470540) (lf 125351439925306) (lf 96768634470540) (lf 96768634470540)) (node (lf 17114587343) (lf 7969714098252183502870) (lf 17114587343) (lf 17114587343)) (lf 3440993)) (node (node (lf 1140957193) (lf 9372026939125384740892) (lf 1140957193) (lf 1140957193)) (node (lf 532525) (lf 126450951569480) (lf 532525) (lf 532525)) (node (lf 66528037642313) (lf 108864402407486) (lf 66528037642313) (lf 66528037642313)) (lf 1143997877296545816)) (node (node (lf 10268876937) (lf 116553870164020) (lf 10268876937) (lf 10268876937)) (node (lf 98531217785703672605851654) (lf 8191029983444245594120) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2040055) (lf 9328721978)) (node (node (lf 7084274890716363292816) (lf 136347495776308) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 14564352199) (lf 118756383326216) (lf 14564352199) (lf 14564352199)) (lf 3244315) (lf 702645108243398680))) (node (node (node (lf 40133852209157) (lf 9150404801462079504412) (lf 40133852209157) (lf 40133852209157)) (node (lf 106114751783085) (lf 105560230395968) (lf 106114751783085) (lf 106114751783085)) (node (lf 15504023779) (lf 8191075029336124031002) (lf 15504023779) (lf 15504023779)) (lf 3375473)) (node (node (lf 10134659219) (lf 819749694074175532) (lf 10134659219) (lf 10134659219)) (node (lf 1144019871287656606) (lf 9150611997831264501844) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 62129856929895) (lf 122059079008326) (lf 62129856929895) (lf 62129856929895)) (lf 94567328596012)) (node (node (lf 1286173) (lf 105560230330420) (lf 1286173) (lf 1286173)) (node (lf 12101532535098123517960) (lf 6272631650169745866760) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 2089087) (lf 954868683179196480)) (node (node (lf 1351717) (lf 1008906378532159542) (lf 1351717) (lf 1351717)) (node (lf 53332287332425) (lf 7453205258689818394636) (lf 53332287332425) (lf 53332287332425)) (lf 3195179) (lf 819738698689445912)))) (node (node (node (node (lf 286739) (lf 8412580072309605793816) (lf 286739) (lf 286739)) (node (lf 1368229) (lf 1144019866924613690) (lf 1368229) (lf 1368229)) (node (lf 1558297154224275530) (lf 7305604288900155785236) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3342663)) (node (node (lf 81000833945388945089052676) (lf 9150449837458353291292) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1499191) (lf 954875276826345544) (lf 1499191) (lf 1499191)) (node (lf 61029942616103) (lf 8560054952304818077732) (lf 61029942616103) (lf 61029942616103)) (lf 3416479)) (node (node (lf 954846693886673028) (lf 1026915279751938092) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 13624729795) (lf 6051162634893771505672) (lf 13624729795) (lf 13624729795)) (lf 1657386792662138928) (lf 119852807651339)) (node (node (lf 6375596059) (lf 1117004865827602484) (lf 6375596059) (lf 6375596059)) (node (lf 7449731143) (lf 7305676339897124077576) (lf 7449731143) (lf 7449731143)) (lf 3383707) (lf 136348770959432))) (node (node (node (lf 1597603) (lf 8412670144302153367576) (lf 1597603) (lf 1597603)) (node (lf 783720904639398026) (lf 1008922871206674490) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1679517) (lf 107762072190996) (lf 1679517) (lf 1679517)) (lf 3359067)) (node (node (lf 1695889) (lf 9150539909450900865052) (lf 1695889) (lf 1695889)) (node (lf 2039991) (lf 1035947767908483144) (lf 2039991) (lf 2039991)) (node (lf 9076843046387410583718) (lf 118758396592166) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 83572212318232)) (node (node (lf 18143619768329) (lf 100060390408244) (lf 18143619768329) (lf 18143619768329)) (node (lf 125908377247941) (lf 8191020976244990836744) (lf 125908377247941) (lf 125908377247941)) (lf 1859763) (lf 864791193073483830)) (node (node (lf 53328528777241) (lf 123152416636980) (lf 53328528777241) (lf 53328528777241)) (node (lf 1531272257522516036) (lf 7305793433487435923464) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3195157) (lf 1117015861950873696))) (node (node (node (lf 13221666949) (lf 918820090991247388) (lf 13221666949) (lf 13221666949)) (node (lf 16040468655) (lf 1080990361923141690) (lf 16040468655) (lf 16040468655)) (node (lf 193520556818520) (lf 91269531746326) (lf 193520556818520) (lf 193520556818520)) (lf 3375461)) (node (node (lf 3288473609) (lf 864785690750517292) (lf 3288473609) (lf 3288473609)) (node (lf 368669) (lf 1117024657037197384) (lf 368669) (lf 368669)) (node (lf 16175145191) (lf 127556100358206) (lf 16175145191) (lf 16175145191)) (lf 85765799510027)) (node (node (lf 14563942553) (lf 126450682773556) (lf 14563942553) (lf 14563942553)) (node (lf 1035941177349128326) (lf 6493947543058389352456) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 2023655) (lf 125351036928011)) (node (node (lf 8265006124671624741008) (lf 100060390441014) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 14967054487) (lf 8560262102494514708488) (lf 14967054487) (lf 14967054487)) (lf 3211553) (lf 8264843990133075312664))) (node (node (node (lf 9740205138888510980100) (lf 954848888547131420) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16174686381) (lf 7822338327135587500096) (lf 16174686381) (lf 16174686381)) (node (lf 1876069) (lf 107762474844186) (lf 1876069) (lf 1876069)) (lf 3482023)) (node (node (lf 12013723795) (lf 94562832302124) (lf 12013723795) (lf 12013723795)) (node (lf 1581121) (lf 1080980466318524500) (lf 1581121) (lf 1581121)) (node (lf 69826572574799) (lf 127557845188696) (lf 69826572574799) (lf 69826572574799)) (lf 1026915282369413164)) (node (node (lf 18143888187405) (lf 112155286896692) (lf 18143888187405) (lf 18143888187405)) (node (lf 927853687049044106) (lf 7453223270889304653832) (lf 927853687049044106) (lf 927853687049044106)) (lf 1720444884563509310) (lf 1116998269764829248)) (node (node (lf 11611185315) (lf 1144014369366540342) (lf 11611185315) (lf 11611185315)) (node (lf 48933972287513) (lf 8560027917512914272268) (lf 48933972287513) (lf 48933972287513)) (lf 3244337) (lf 918817891967991832)))) (node (node (node (node (lf 1138821) (lf 981868287690866712) (lf 1138821) (lf 1138821)) (node (lf 1908903) (lf 123151745351738) (lf 1908903) (lf 1908903)) (node (lf 12765570287405265141786) (lf 7010483405318030360596) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3195211)) (node (node (lf 95118293049477) (lf 981870486714122268) (lf 95118293049477) (lf 95118293049477)) (node (lf 11437512784544503578646) (lf 112157300195400) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 65427854647335) (lf 104464611000356) (lf 65427854647335) (lf 65427854647335)) (lf 3506559)) (node (node (lf 30238650343447) (lf 1116987273641525292) (lf 30238650343447) (lf 30238650343447)) (node (lf 1613893) (lf 7010393326728413020168) (lf 1613893) (lf 1613893)) (lf 16175186096) (lf 126452897726516)) (node (node (lf 10805829787) (lf 1035944469373550644) (lf 10805829787) (lf 10805829787)) (node (lf 16040714443) (lf 8781415865796572561416) (lf 16040714443) (lf 16040714443)) (lf 3293449) (lf 1008922873824018516))) (node (node (node (lf 2483101701) (lf 9150539907251877609496) (lf 2483101701) (lf 2483101701)) (node (lf 1417261) (lf 1026940568519524410) (lf 1417261) (lf 1417261)) (node (lf 69825498701855) (lf 118757188632596) (lf 69825498701855) (lf 69825498701855)) (lf 3490139)) (node (node (lf 1302663) (lf 9150593952646429409308) (lf 1302663) (lf 1302663)) (node (lf 2039961) (lf 123152416637000) (lf 2039961) (lf 2039961)) (node (lf 66527500755045) (lf 8781541985277836836906) (lf 66527500755045) (lf 66527500755045)) (lf 918817895927611416)) (node (node (lf 48929945329673) (lf 1008906378532012084) (lf 48929945329673) (lf 48929945329673)) (node (lf 954875284410613892) (lf 6124994647185017716744) (lf 954875284410613892) (lf 954875284410613892)) (lf 8523817079) (lf 1026920779927552054)) (node (node (lf 87046201075363972919787536) (lf 125351439925300) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 119311307530437) (lf 8781532959386884407304) (lf 119311307530437) (lf 119311307530437)) (lf 3227927) (lf 1080989264223535204))) (node (node (node (lf 188423) (lf 1026906483658752028) (lf 188423) (lf 188423)) (node (lf 12819226791) (lf 1117024657037197370) (lf 12819226791) (lf 12819226791)) (node (lf 123710025179297) (lf 107762206408726) (lf 123710025179297) (lf 123710025179297)) (lf 3506533)) (node (node (lf 10805715081) (lf 981879282806980652) (lf 10805715081) (lf 10805715081)) (node (lf 69823350956087) (lf 8412724216084984234060) (lf 69823350956087) (lf 69823350956087)) (node (lf 16712016101) (lf 111063828348996) (lf 16712016101) (lf 16712016101)) (lf 1008892087498440732)) (node (node (lf 85231410240267290920763402) (lf 139646432919604) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 57730333745223) (lf 7453178234893030866952) (lf 57730333745223) (lf 57730333745223)) (lf 1693419988264484952) (lf 7114014731)) (node (node (lf 2886000675) (lf 1008906378532044854) (lf 2886000675) (lf 2886000675)) (node (lf 14966907031) (lf 81373255860236) (lf 14966907031) (lf 14966907031)) (lf 3195173) (lf 9150287705672744402968))) (node (node (node (lf 221195) (lf 1035913683047759900) (lf 221195) (lf 221195)) (node (lf 16174686353) (lf 8265096213702441074752) (lf 16174686353) (lf 16174686353)) (node (lf 1603338648727093284) (lf 91270202834976) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3424627)) (node (node (lf 29139004497941) (lf 1008900880973905964) (lf 29139004497941) (lf 29139004497941)) (node (lf 1441187619047604256) (lf 1035947768177016922) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 140203907735759) (lf 1116987274916986924)) (node (node (lf 86322065875085) (lf 125351037042740) (lf 86322065875085) (lf 86322065875085)) (node (lf 1679437) (lf 6272640657369000624136) (lf 1679437) (lf 1679437)) (lf 140204243140798) (lf 116553870278663)) (node (node (lf 15369347237) (lf 9371981917422762115126) (lf 15369347237) (lf 15369347237)) (node (lf 66526963769369) (lf 7969876222341210996748) (lf 66526963769369) (lf 66526963769369)) (lf 3391797) (lf 1035911484024455192)))) (node (node (node (node (lf 1204359) (lf 83569997840408) (lf 1204359) (lf 1204359)) (node (lf 1450121) (lf 131948912115770) (lf 1450121) (lf 1450121)) (node (lf 1794261) (lf 87970862596116) (lf 1794261) (lf 1794261)) (lf 3391821)) (node (node (lf 7526974222789667537028) (lf 7822338307344378200092) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12819292311) (lf 1026937269984591944) (lf 12819292311) (lf 12819292311)) (node (lf 131407143526599) (lf 118758262374436) (lf 131407143526599) (lf 131407143526599)) (lf 123154362793995)) (node (node (lf 10256632915856606773254) (lf 8855392013067104190508) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 46734412161093) (lf 8190984947447971807240) (lf 46734412161093) (lf 46734412161093)) (lf 974931) (lf 131950724382772)) (node (node (lf 10671579287) (lf 1144030862041055284) (lf 10671579287) (lf 10671579287)) (node (lf 1728595) (lf 96766150443016) (lf 1728595) (lf 1728595)) (lf 3260685) (lf 1144030862041055239))) (node (node (node (lf 4630683653) (lf 774704901304713244) (lf 4630683653) (lf 4630683653)) (node (lf 3288703013) (lf 1026943867054456890) (lf 3288703013) (lf 3288703013)) (node (lf 17114603743) (lf 5903651740395191353366) (lf 17114603743) (lf 17114603743)) (lf 3318163)) (node (node (lf 1695903) (lf 8855473069064303984668) (lf 1695903) (lf 1695903)) (node (lf 483381) (lf 1035953265466703944) (lf 483381) (lf 483381)) (node (lf 66527500755017) (lf 108863462883376) (lf 66527500755017) (lf 66527500755017)) (lf 1026904286984699928)) (node (node (lf 10805780631) (lf 1144014369366392884) (lf 10805780631) (lf 10805780631)) (node (lf 1026937276964839556) (lf 7305586267904576503816) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 8523800631) (lf 1116992772475125814)) (node (node (lf 123705863938201) (lf 126450951569460) (lf 123705863938201) (lf 123705863938201)) (node (lf 119311307415701) (lf 8191246156226359771144) (lf 119311307415701) (lf 119311307415701)) (lf 3424537) (lf 1117019160754192486))) (node (node (node (lf 1237127) (lf 1116978477548339228) (lf 1237127) (lf 1237127)) (node (lf 62126769446957) (lf 981890277923422272) (lf 62126769446957) (lf 62126769446957)) (node (lf 6913040483) (lf 127553416003606) (lf 6913040483) (lf 6913040483)) (lf 3457387)) (node (node (lf 1812111379) (lf 94565113954348) (lf 1812111379) (lf 1812111379)) (node (lf 140200686117023) (lf 1008922871877861460) (lf 140200686117023) (lf 140200686117023)) (node (lf 1630363545429098570) (lf 8560262135479863541828) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 1116978478823964700)) (node (node (lf 711654513434574986) (lf 981890277923356724) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 57729259970569) (lf 87970057289736) (lf 57729259970569) (lf 57729259970569)) (lf 16712130793) (lf 139646432919563)) (node (node (lf 12013854883) (lf 1080963973643714614) (lf 12013854883) (lf 12013854883)) (node (lf 1108004269683425430) (lf 7305604284502109274124) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3211559) (lf 774702703623634968))) (node (node (node (lf 1269899) (lf 1144000075715264540) (lf 1269899) (lf 1269899)) (node (lf 3691421747) (lf 8855419045659984740416) (lf 3691421747) (lf 3691421747)) (node (lf 127558718603460) (lf 107762877497376) (lf 127558718603460) (lf 127558718603460)) (lf 3408249)) (node (node (lf 46732801122309) (lf 1080958476085575724) (lf 46732801122309) (lf 46732801122309)) (node (lf 4765294659) (lf 9372063005305799114848) (lf 4765294659) (lf 4765294659)) (lf 1144046262788341934) (lf 105562176487476)) (node (node (lf 10537312397) (lf 136347495497780) (lf 10537312397) (lf 10537312397)) (node (lf 182524098150412) (lf 7453232278088559411208) (lf 182524098150412) (lf 182524098150412)) (lf 3227907) (lf 119856096297032)) (node (node (lf 56628540137507) (lf 954868679756480570) (lf 56628540137507) (lf 56628540137507)) (node (lf 14564368537) (lf 7231799298206673846292) (lf 14564368537) (lf 14564368537)) (lf 3350935) (lf 1143997876691959832))))) (node (node (node (node (node (lf 155653) (lf 1116976278525132824) (lf 155653) (lf 155653)) (node (lf 15503581351) (lf 105560230330426) (lf 15503581351) (lf 15503581351)) (node (lf 1117015867454554264) (lf 8559964871516177481748) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3227975)) (node (node (lf 42333143965709) (lf 8412580074508629049372) (lf 42333143965709) (lf 42333143965709)) (node (lf 100067571941522) (lf 8855473088855513284672) (lf 100067571941522) (lf 100067571941522)) (node (lf 1892455) (lf 127554087092256) (lf 1892455) (lf 1892455)) (lf 3539321)) (node (node (lf 702645114753925252) (lf 918828887084433452) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 13624713411) (lf 5534653800828964536328) (lf 13624713411) (lf 13624713411)) (lf 1974385) (lf 116553870114823)) (node (node (lf 6375612447) (lf 1026932871938015284) (lf 6375612447) (lf 6375612447)) (node (lf 5302214727) (lf 6494019600652427411464) (lf 5302214727) (lf 5302214727)) (lf 3482023) (lf 126453166161992))) (node (node (node (lf 1597579) (lf 8412634115505134338072) (lf 1597579) (lf 1597579)) (node (lf 58827831877675) (lf 112157300195386) (lf 58827831877675) (lf 58827831877675)) (node (lf 1843357) (lf 93468420816916) (lf 1843357) (lf 1843357)) (lf 3424597)) (node (node (lf 1187975) (lf 8412670146501176623132) (lf 1187975) (lf 1187975)) (node (lf 12953510041) (lf 1144030862041055304) (lf 12953510041) (lf 12953510041)) (node (lf 9076870068535266394310) (lf 7453376409769309945894) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 774702708119928856)) (node (node (lf 18143619768341) (lf 8855473077860397006892) (lf 18143619768341) (lf 18143619768341)) (node (lf 55530505150469) (lf 7010429355525432049672) (lf 55530505150469) (lf 55530505150469)) (lf 2023635) (lf 100059450884103)) (node (node (lf 14966841503) (lf 1117012562409111604) (lf 14966841503) (lf 14966841503)) (node (lf 1728707) (lf 7969849198544423469064) (lf 1728707) (lf 1728707)) (lf 3260687) (lf 1026943869671735392))) (node (node (node (lf 11074117765) (lf 85765799706652) (lf 11074117765) (lf 11074117765)) (node (lf 95119165653132) (lf 1080989262411497530) (lf 95119165653132) (lf 95119165653132)) (node (lf 17114587295) (lf 8191075027137100775446) (lf 17114587295) (lf 17114587295)) (lf 3490145)) (node (node (lf 2214731789) (lf 9372062967922403770396) (lf 2214731789) (lf 2214731789)) (node (lf 532509) (lf 1080990361923141704) (lf 532509) (lf 532509)) (node (lf 132506789404901) (lf 111063425695806) (lf 132506789404901) (lf 132506789404901)) (lf 85765396856843)) (node (node (lf 14563877013) (lf 119852807700532) (lf 14563877013) (lf 14563877013)) (node (lf 12027736546106338197510) (lf 5903651732698609958920) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 17114783975) (lf 112155286781963)) (node (node (lf 8264866511433774596240) (lf 1117024657037197364) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 14564352151) (lf 122054918258696) (lf 14564352151) (lf 14564352151)) (lf 3277083) (lf 702645108646051864))) (node (node (node (lf 40133852274697) (lf 864776894657544220) (lf 40133852274697) (lf 40133852274697)) (node (lf 16174686383) (lf 1080969471201968192) (lf 16174686383) (lf 16174686383)) (node (lf 15369789635) (lf 8560009910810986151962) (lf 15369789635) (lf 15369789635)) (lf 3408241)) (node (node (lf 12013707411) (lf 819749695013699628) (lf 12013707411) (lf 12013707411)) (node (lf 1144019871287591070) (lf 1035944469642133588) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 69826572574827) (lf 127556637229126) (lf 69826572574827) (lf 69826572574827)) (lf 864785695783780396)) (node (node (lf 18143888236565) (lf 1080969471201902644) (lf 18143888236565) (lf 18143888236565)) (node (lf 58829979623499) (lf 6493992579054663139336) (lf 58829979623499) (lf 58829979623499)) (lf 69826438225983) (lf 1026926277485690944)) (node (node (lf 10773132750418740527108) (lf 1026920777310076982) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 66526963769429) (lf 87970325725196) (lf 66526963769429) (lf 66526963769429)) (lf 3309867) (lf 83566776451096)))) (node (node (node (node (lf 548883) (lf 9371810764144247308312) (lf 548883) (lf 548883)) (node (lf 1450151) (lf 112155286896698) (lf 1450151) (lf 1450151)) (node (lf 1558297154224275482) (lf 84672327663636) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3408201)) (node (node (lf 81000834017446539126980612) (lf 9371810766343270563868) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 30239992635415) (lf 981896874993221704) (lf 30239992635415) (lf 30239992635415)) (node (lf 57731273252903) (lf 7453277329477995986980) (lf 57731273252903) (lf 57731273252903)) (lf 3359103)) (node (node (lf 954848893111279748) (lf 1035922479140896812) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 14161600707) (lf 6124949611188743929864) (lf 14161600707) (lf 14161600707)) (lf 202317723664432) (lf 123154362794036)) (node (node (lf 4228112407) (lf 1144026463994478644) (lf 4228112407) (lf 4228112407)) (node (lf 7449862223) (lf 7453250292487068925960) (lf 7449862223) (lf 7449862223)) (lf 3178761) (lf 1026932874287022156))) (node (node (node (lf 7158066364012550996100) (lf 8486457120597125791768) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 783720904639398026) (lf 1026937269984591930) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1826911) (lf 7969876226739257507860) (lf 1826911) (lf 1826911)) (lf 3391835)) (node (node (lf 1302667) (lf 9371900838335818137628) (lf 1302667) (lf 1302667)) (node (lf 1581209) (lf 1117012562409111624) (lf 1581209) (lf 1581209)) (node (lf 9076870068535266164902) (lf 127554489745446) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 864774700399067160)) (node (node (lf 48930482233367) (lf 918834384642424884) (lf 48930482233367) (lf 48930482233367)) (node (lf 125907840311429) (lf 8559955857719852957704) (lf 125907840311429) (lf 125907840311429)) (lf 1728691) (lf 100064886849590)) (node (node (lf 53328528744465) (lf 1080987063388209204) (lf 53328528744465) (lf 53328528744465)) (node (lf 1531272257522515988) (lf 7453367386077380771848) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3227925) (lf 1117015862219309152))) (node (node (node (lf 13221798021) (lf 954848888547082268) (lf 13221798021) (lf 13221798021)) (node (lf 11745452199) (lf 1117019159478976570) (lf 11745452199) (lf 11745452199)) (node (lf 1585320401457315872) (lf 96767089967126) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3391845)) (node (node (lf 3288604689) (lf 94562832252972) (lf 3288604689) (lf 3288604689)) (node (lf 1564735) (lf 954875278302806092) (lf 1564735) (lf 1564735)) (node (lf 16712016103) (lf 130854635290686) (lf 16712016103) (lf 16712016103)) (lf 85771235573788)) (node (node (lf 7969714099905612644488) (lf 7114014772) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 48933166964805) (lf 7010456377123196321800) (lf 48933166964805) (lf 48933166964805)) (lf 16577781943) (lf 125353654517818)) (node (node (lf 8265006124671490523280) (lf 918834384642457654) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 16577667271) (lf 5903624713299868942348) (lf 16577667271) (lf 16577667271)) (lf 3244321) (lf 8412417942723020161048))) (node (node (node (lf 684626317392527492) (lf 981870486714007580) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 106114751766673) (lf 8412634137495366893632) (lf 106114751766673) (lf 106114751766673)) (node (lf 57731139018789) (lf 7969876230037792391194) (lf 57731139018789) (lf 57731139018789)) (lf 3506545)) (node (node (lf 12013756563) (lf 918828887084318764) (lf 12013756563) (lf 12013756563)) (node (lf 4362592305) (lf 1144030862041235540) (lf 4362592305) (lf 4362592305)) (node (lf 69826438324327) (lf 130856380121176) (lf 69826438324327) (lf 69826438324327)) (lf 1035922481624170540)) (node (node (lf 2214830101) (lf 116553870278708) (lf 2214830101) (lf 2214830101)) (node (lf 981897982156300426) (lf 90169080578056) (lf 981897982156300426) (lf 981897982156300426)) (lf 140203773386943) (lf 1116998270033264704)) (node (node (lf 15369281699) (lf 9371900852629469298742) (lf 15369281699) (lf 15369281699)) (node (lf 66526426865689) (lf 8560054939110678544396) (lf 66526426865689) (lf 66526426865689)) (lf 3260721) (lf 954846689523826712)))) (node (node (node (node (lf 1204357) (lf 1008889885857742872) (lf 1204357) (lf 1204357)) (node (lf 1450149) (lf 125351037042746) (lf 1450149) (lf 1450149)) (node (lf 122610245001371) (lf 7231844334202947633172) (lf 122610245001371) (lf 122610245001371)) (lf 3260747)) (node (node (lf 112711552835717) (lf 1026906483658915868) (lf 112711552835717) (lf 112711552835717)) (node (lf 11437512780695877238806) (lf 1117004865827602504) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 108203214782563847118798918) (lf 7969849213937586257956) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 83571943604235)) (node (node (lf 84022336846697872777953286) (lf 7822338316140471222316) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 55530236715075) (lf 7305541231908302716936) (lf 55530236715075) (lf 55530236715075)) (lf 132507124957360) (lf 126450682724363)) (node (node (lf 10805829783) (lf 116555346772020) (lf 10805829783) (lf 10805829783)) (node (lf 14966972615) (lf 7010555456314998652936) (lf 14966972615) (lf 14966972615)) (lf 3178765) (lf 1035944471588290644))) (node (node (node (lf 4630585349) (lf 9371900836136794882072) (lf 4630585349) (lf 4630585349)) (node (lf 26941055131685) (lf 119853881704506) (lf 26941055131685) (lf 26941055131685)) (node (lf 12913153249393756454942) (lf 122055723565076) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3211615)) (node (node (lf 1433735) (lf 8486529180390187106332) (lf 1433735) (lf 1433735)) (node (lf 136352328237208) (lf 1080987063388209224) (lf 136352328237208) (lf 136352328237208)) (node (lf 57731273498697) (lf 8560262121186212380714) (lf 57731273498697) (lf 57731273498697)) (lf 954846692946640920)) (node (node (lf 10330573015638421438472) (lf 1026920777309929524) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1026932878448541828) (lf 6272568599774962565128) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 8121147495) (lf 1035927979182309430)) (node (node (lf 106113677910169) (lf 1080989262411497524) (lf 106113677910169) (lf 106113677910169)) (node (lf 119311307530389) (lf 7453376393276635529224) (lf 119311307530389) (lf 119311307530389)) (lf 3277079) (lf 1117018061242564708))) (node (node (node (lf 319495) (lf 1035913683047710748) (lf 319495) (lf 319495)) (node (lf 16040452263) (lf 1144046255204073530) (lf 16040452263) (lf 16040452263)) (node (lf 15101272225) (lf 108861718052886) (lf 15101272225) (lf 15101272225)) (lf 3424615)) (node (node (lf 11879587985) (lf 1008900880973856812) (lf 11879587985) (lf 11879587985)) (node (lf 69823216705591) (lf 9150611993433217990732) (lf 69823216705591) (lf 69823216705591)) (node (lf 16712081641) (lf 118760409858116) (lf 16712081641) (lf 16712081641)) (lf 1035913685262712860)) (node (node (lf 85232590831888008332066826) (lf 105557948629044) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 48933166964745) (lf 84671522357256) (lf 48933166964745) (lf 48933166964745)) (lf 206716307161192) (lf 131950724382778)) (node (node (lf 11476967587) (lf 1026920777309962294) (lf 11476967587) (lf 11476967587)) (node (lf 1108007568621060294) (lf 8559955859918876213260) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 3227941) (lf 774702702281457688))) (node (node (node (lf 352267) (lf 85769020981276) (lf 352267) (lf 352267)) (node (lf 132504104607889) (lf 8412670166292385923136) (lf 132504104607889) (lf 132504104607889)) (node (lf 128108474425541) (lf 96767761055776) (lf 128108474425541) (lf 128108474425541)) (lf 3473779)) (node (node (lf 46731190542357) (lf 1026915279751823404) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953575585) (lf 9371981937213971415130) (lf 12953575585) (lf 12953575585)) (lf 140203907735727) (lf 100059182432267)) (node (node (lf 10537361549) (lf 126450682888244) (lf 10537361549) (lf 10537361549)) (node (lf 42336231399437) (lf 7010510420318724866056) (lf 42336231399437) (lf 42336231399437)) (lf 140203706269886) (lf 116557292929096)) (node (node (lf 15369281669) (lf 9372026953419035902006) (lf 15369281669) (lf 15369281669)) (node (lf 66526426767385) (lf 108861046964236) (lf 66526426767385) (lf 66526426767385)) (lf 3522869) (lf 83569997676568)))) (node (node (node (node (lf 1335431) (lf 1080947480969412632) (lf 1335431) (lf 1335431)) (node (lf 1908913) (lf 136347495497786) (lf 1908913) (lf 1908913)) (node (lf 1794253) (lf 8191075026037589147668) (lf 1794253) (lf 1794253)) (lf 3457357)) (node (node (lf 7527046280383705464964) (lf 8043699236229295472668) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16577388695) (lf 1035944469373550664) (lf 16577388695) (lf 16577388695)) (node (lf 127008828350631) (lf 8781415882289246978086) (lf 127008828350631) (lf 127008828350631)) (lf 126452897726475)) (node (node (lf 12282159251) (lf 9150539918246993887276) (lf 12282159251) (lf 12282159251)) (node (lf 55530505183301) (lf 8781280757807751200776) (lf 55530505183301) (lf 55530505183301)) (lf 811091) (lf 136348502523956)) (node (node (lf 12819095707) (lf 1026940568519524404) (lf 12819095707) (lf 12819095707)) (node (lf 6107603027) (lf 8781442887394336833544) (lf 6107603027) (lf 6107603027)) (lf 3293453) (lf 1144030862041055243))) (node (node (node (lf 4630814725) (lf 774704901707366428) (lf 4630814725) (lf 4630814725)) (node (lf 26941055082509) (lf 123152416636986) (lf 26941055082509) (lf 26941055082509)) (node (lf 140202833862863) (lf 7010456384819777716246) (lf 140202833862863) (lf 140202833862863)) (lf 3342687)) (node (node (lf 1695919) (lf 9371981903129110954012) (lf 1695919) (lf 1695919)) (node (lf 483373) (lf 125351439925320) (lf 483373) (lf 483373)) (node (lf 66528037642341) (lf 8191264192615101841456) (lf 66528037642341) (lf 66528037642341)) (lf 1035911486239457304)) (node (node (lf 10268893321) (lf 105557411708980) (lf 10268893321) (lf 10268893321)) (node (lf 56629748359235) (lf 7453160220494521352200) (lf 56629748359235) (lf 56629748359235)) (lf 7986798647) (lf 105557411708939)) (node (node (lf 106113677893777) (lf 1080990361923141684) (lf 106113677893777) (lf 106113677893777)) (node (lf 14295802005) (lf 8781541966586139164680) (lf 14295802005) (lf 14295802005)) (lf 3490073) (lf 1144040758518464614))) (node (node (node (lf 1368199) (lf 1144000075715215388) (lf 1368199) (lf 1368199)) (node (lf 1369129474381414416) (lf 1008911876090298432) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 7181475939) (lf 8560289131788860375062) (lf 7181475939) (lf 7181475939)) (lf 3506539)) (node (node (lf 1812127763) (lf 1080958476085526572) (lf 1812127763) (lf 1812127763)) (node (lf 140200551833759) (lf 8855446078252865290324) (lf 140200551833759) (lf 140200551833759)) (node (lf 1630363545429098538) (lf 8781623064364780814404) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 94567328546860)) (node (node (lf 8043492070650799079562) (lf 1008911876090232884) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 57730333745161) (lf 7969714090555602108424) (lf 57730333745161) (lf 57730333745161)) (lf 16712130777) (lf 139647305891898)) (node (node (lf 15235080355) (lf 918834384642572342) (lf 15235080355) (lf 15235080355)) (node (lf 1108007568620961942) (lf 8559982881516640485388) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 3227943) (lf 7822194189957278826520))) (node (node (node (lf 1400971) (lf 864776895194464284) (lf 1400971) (lf 1400971)) (node (lf 3959857203) (lf 8412724209487914467392) (lf 3959857203) (lf 3959857203)) (node (lf 127558718603428) (lf 7969876233336327274528) (lf 127558718603428) (lf 127558718603428)) (lf 3424633)) (node (node (lf 83417800140907063963435012) (lf 1116987273641410604) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 5033746499) (lf 8855473108646722584676) (lf 5033746499) (lf 5033746499)) (lf 1080995317645164718) (lf 105557411659787)) (node (node (lf 720662262378037388) (lf 139646433034292) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 112713566560397) (lf 91268592222216) (lf 112713566560397) (lf 112713566560397)) (lf 3252619) (lf 123154362794056)) (node (node (lf 1324087979878400006) (lf 981890277923356730) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 16711950553) (lf 7305586274501646270484) (lf 16711950553) (lf 16711950553)) (lf 3506497) (lf 864774695634288664))))) (node (node (node (node (node (lf 286725) (lf 864774696171208728) (lf 286725) (lf 286725)) (node (lf 15503646887) (lf 1080969471201902650) (lf 15503646887) (lf 15503646887)) (node (lf 1794139) (lf 5903651739295679725588) (lf 1794139) (lf 1794139)) (lf 3260743)) (node (node (lf 42333143932933) (lf 8486367050803601473564) (lf 42333143932933) (lf 42333143932933)) (node (lf 3557072917) (lf 1080969471202246720) (lf 3557072917) (lf 3557072917)) (node (lf 65428391796839) (lf 7305676355290286866468) (lf 65428391796839) (lf 65428391796839)) (lf 3187075)) (node (node (lf 7822122132367603810436) (lf 954857684640268332) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 14161584323) (lf 5682227753418909384712) (lf 14161584323) (lf 14161584323)) (lf 62129856913457) (lf 116553870114827)) (node (node (lf 2080595991) (lf 112157300195380) (lf 2080595991) (lf 2080595991)) (node (lf 6375989323) (lf 7010528434717234380808) (lf 6375989323) (lf 6375989323)) (lf 3514795) (lf 9329000520))) (node (node (node (lf 1335443) (lf 918817893981454360) (lf 1335443) (lf 1335443)) (node (lf 58827831861283) (lf 1080976068271767610) (lf 58827831861283) (lf 58827831861283)) (node (lf 1745101) (lf 96766955749396) (lf 1745101) (lf 1745101)) (lf 3473749)) (node (node (lf 1302673) (lf 8486457122796149047324) (lf 1302673) (lf 1302673)) (node (lf 16711688375) (lf 1008926169741606984) (lf 16711688375) (lf 16711688375)) (node (lf 9076870068535266394278) (lf 108862791794726) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 83571943833624)) (node (node (lf 13745439023113) (lf 100059450884148) (lf 13745439023113) (lf 13745439023113)) (node (lf 125907840311491) (lf 7305577260705321746440) (lf 125907840311491) (lf 125907840311491)) (lf 2023603) (lf 100059450884107)) (node (node (lf 1318945) (lf 1026943867054456884) (lf 1318945) (lf 1318945)) (node (lf 1728659) (lf 8191210127429340741640) (lf 1728659) (lf 1728659)) (lf 3293455) (lf 1035951068658057312))) (node (node (node (lf 13221601413) (lf 864776894657495068) (lf 13221601413) (lf 13221601413)) (node (lf 96768634421388) (lf 1117018059967332410) (lf 96768634421388) (lf 96768634421388)) (node (lf 9371954918371161129118) (lf 7305649325995941199894) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3514795)) (node (node (lf 3288473613) (lf 819749693805723692) (lf 3288473613) (lf 3288473613)) (node (lf 434221) (lf 1117019159478976584) (lf 434221) (lf 434221)) (node (lf 136904835916005) (lf 118760007204926) (lf 136904835916005) (lf 136904835916005)) (lf 85771235524636)) (node (node (lf 10805780617) (lf 123151745237044) (lf 10805780617) (lf 10805780617)) (node (lf 15503777987) (lf 6125012661583527231496) (lf 15503777987) (lf 15503777987)) (lf 2089207) (lf 119852807700491)) (node (node (lf 8265006124671624773784) (lf 1144046255204073524) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 14967054535) (lf 127552476479496) (lf 14967054535) (lf 14967054535)) (lf 3293467) (lf 702645109585575960))) (node (node (node (lf 9739988966106397196292) (lf 85766739279900) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 132504104607919) (lf 1116998268757803072) (lf 132504104607919) (lf 132504104607919)) (node (lf 15369789603) (lf 104463939911706) (lf 15369789603) (lf 15369789603)) (lf 3441009)) (node (node (lf 14161191059) (lf 9371765739143089799212) (lf 14161191059) (lf 14161191059)) (node (lf 9371810785588483047582) (lf 8855473099850629562452) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 62129856929871) (lf 118760812511306) (lf 62129856929871) (lf 62129856929871)) (lf 94562832187403)) (node (node (lf 18143888236557) (lf 1116998268757737524) (lf 18143888236557) (lf 18143888236557)) (node (lf 99739700883462732043010058) (lf 7010501413119470108680) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1720444884563640414) (lf 1035933476472012864)) (node (node (lf 10773348923200854310916) (lf 100062672257078) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 53332287332377) (lf 8560009903114404757516) (lf 53332287332377) (lf 53332287332377)) (lf 3178801) (lf 864774695634239512)))) (node (node (node (node (lf 77978150488493595035746308) (lf 918817891968155672) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879637129) (lf 116553870278714) (lf 11879637129) (lf 11879637129)) (node (lf 1558297154224209946) (lf 8559982885914686996500) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3457353)) (node (node (lf 81000834017453136398098442) (lf 918820090991411228) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 34638307581975) (lf 1026932871938015304) (lf 34638307581975) (lf 34638307581975)) (node (lf 56631493189671) (lf 8560081973902582349860) (lf 56631493189671) (lf 56631493189671)) (lf 3383707)) (node (node (lf 1237015) (lf 94565114118188) (lf 1237015) (lf 1237015)) (node (lf 15235342531) (lf 6272523563778688778248) (lf 15235342531) (lf 15235342531)) (lf 16175186152) (lf 125351036878859)) (node (node (lf 6375596055) (lf 1008922871206674484) (lf 6375596055) (lf 6375596055)) (node (lf 13893198023) (lf 93467615510536) (lf 13893198023) (lf 13893198023)) (lf 3211529) (lf 1026932874555457612))) (node (node (node (lf 872488965) (lf 954846691000483864) (lf 872488965) (lf 872488965)) (node (lf 95669055742090) (lf 116555346772026) (lf 95669055742090) (lf 95669055742090)) (node (lf 69825498701915) (lf 108861583835156) (lf 69825498701915) (lf 69825498701915)) (lf 3440987)) (node (node (lf 1433739) (lf 8855419025868775440412) (lf 1433739) (lf 1433739)) (node (lf 2040001) (lf 1026943867054456904) (lf 2040001) (lf 2040001)) (node (lf 1908841) (lf 8560081977201117233194) (lf 1908841) (lf 1908841)) (lf 83571943997464)) (node (node (lf 18143619751945) (lf 954863182198259764) (lf 18143619751945) (lf 18143619751945)) (node (lf 125908377182341) (lf 5682272789415183171592) (lf 125908377182341) (lf 125908377182341)) (lf 135255098540210) (lf 1008906381149601846)) (node (node (lf 53330676293657) (lf 1117015860944044084) (lf 53330676293657) (lf 53330676293657)) (node (lf 1531270608053633044) (lf 107761266884616) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3293461) (lf 1144037459715145824))) (node (node (node (lf 1105927) (lf 981870486713958428) (lf 1105927) (lf 1105927)) (node (lf 12819226795) (lf 131948912394298) (lf 12819226795) (lf 12819226795)) (node (lf 1585320401457315872) (lf 104463671476246) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3424613)) (node (node (lf 9731940489) (lf 918828887084269612) (lf 9731940489) (lf 9731940489)) (node (lf 35738356244535) (lf 9150539935839179931724) (lf 35738356244535) (lf 35738356244535)) (node (lf 136905372803301) (lf 8781623061066245931070) (lf 136905372803301) (lf 136905372803301)) (lf 864776899690758172)) (node (node (lf 1269787) (lf 131948912001076) (lf 1269787) (lf 1269787)) (node (lf 57729259987013) (lf 7231817306008113594376) (lf 57729259987013) (lf 57729259987013)) (lf 2023607) (lf 126450682773515)) (node (node (lf 2617548835) (lf 954863182198292534) (lf 2617548835) (lf 2617548835)) (node (lf 14564253847) (lf 7305577262904345001996) (lf 14564253847) (lf 14564253847)) (lf 3277089) (lf 8486204919017992585240))) (node (node (node (lf 1138699) (lf 1008892084880883740) (lf 1138699) (lf 1138699)) (node (lf 132504104607917) (lf 8855355995265201438784) (lf 132504104607917) (lf 132504104607917)) (node (lf 1603338648727339076) (lf 127553684439066) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3359091)) (node (node (lf 14161240211) (lf 954857684640153644) (lf 14161240211) (lf 14161240211)) (node (lf 35738356162593) (lf 9372026969911710318676) (lf 35738356162593) (lf 35738356162593)) (node (lf 13503521126143666995278) (lf 127558247841886) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 1080958476085461003)) (node (node (lf 1946329101) (lf 119852807815220) (lf 1946329101) (lf 1946329101)) (node (lf 981896882577490058) (lf 8191093033839028895752) (lf 981896882577490058) (lf 981896882577490058)) (lf 140204243271902) (lf 112159246352456)) (node (node (lf 125905692565667) (lf 9371954895824997842998) (lf 125905692565667) (lf 125905692565667)) (node (lf 66526963769417) (lf 8560081960708442816524) (lf 66526963769417) (lf 66526963769417)) (lf 3309873) (lf 1008889885857579032)))) (node (node (node (node (lf 1335429) (lf 1026904284635660312) (lf 1335429) (lf 1335429)) (node (lf 1351817) (lf 126450682888250) (lf 1351817) (lf 1351817)) (node (lf 999919527894007962) (lf 7305631310497920057364) (lf 999919527894007962) (lf 999919527894007962)) (lf 3293515)) (node (node (lf 112711552966797) (lf 1035913683047874588) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282388631) (lf 981901273039798344) (lf 12282388631) (lf 12282388631)) (node (lf 108203214782563847118798886) (lf 107763145932836) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 85770966892555)) (node (node (lf 10256524826167014998022) (lf 918828889097732140) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 55530505150531) (lf 7453115184498247565320) (lf 55530505150531) (lf 55530505150531)) (lf 16175136944) (lf 126453166161972)) (node (node (lf 12819112095) (lf 1080980466318344244) (lf 12819112095) (lf 12819112095)) (node (lf 16040714439) (lf 7305703361494888349704) (lf 16040714439) (lf 16040714439)) (lf 3195149) (lf 1117009264881107028))) (node (node (node (lf 1409392645) (lf 8412724187497681911832) (lf 1409392645) (lf 1409392645)) (node (lf 26941055131661) (lf 1080983764853276730) (lf 26941055131661) (lf 26941055131661)) (node (lf 12913288357382577569822) (lf 127553281785876) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3244383)) (node (node (lf 1695879) (lf 8855464061865049227292) (lf 1695879) (lf 1695879)) (node (lf 34638576050203) (lf 1117015860944044104) (lf 34638576050203) (lf 34638576050203)) (node (lf 66528037642343) (lf 107763951239216) (lf 66528037642343) (lf 66528037642343)) (lf 954846693215076376)) (node (node (lf 10268893333) (lf 1035927976698888244) (lf 10268893333) (lf 10268893333)) (node (lf 1026937276495052932) (lf 7010438362724686807048) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 8121147447) (lf 1080963975456096310)) (node (node (lf 123708011454623) (lf 1117018059967332404) (lf 123708011454623) (lf 123708011454623)) (node (lf 14564368581) (lf 108860778528776) (lf 14564368581) (lf 14564368581)) (lf 3293463) (lf 126453166194790))) (node (node (node (lf 581639) (lf 85769020932124) (lf 581639) (lf 581639)) (node (lf 16040583343) (lf 918839882200711232) (lf 16040583343) (lf 16040583343)) (node (lf 123709958062240) (lf 8191246163922941165590) (lf 123709958062240) (lf 123709958062240)) (lf 3391851)) (node (node (lf 792721505079361672) (lf 1026915279751774252) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 140200686117047) (lf 9371981929517390020684) (lf 140200686117047) (lf 140200686117047)) (node (lf 1117024664621465828) (lf 122058944790596) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 85769020735495)) (node (node (lf 85232590957989897477251082) (lf 918839882200645684) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 57729259986953) (lf 8191047997842755108872) (lf 57729259986953) (lf 57729259986953)) (lf 206716307161176) (lf 136347495383051)) (node (node (lf 12013838499) (lf 1035927976698921014) (lf 12013838499) (lf 12013838499)) (node (lf 999917878626533526) (lf 82472767504396) (lf 999917878626533526) (lf 999917878626533526)) (lf 3309861) (lf 774702702684110872))) (node (node (node (lf 614411) (lf 1080949679992553500) (lf 614411) (lf 614411)) (node (lf 8855301943827497320592) (lf 9150539929242110165056) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 128108474425509) (lf 104464342564896) (lf 128108474425509) (lf 128108474425509)) (lf 3252619)) (node (node (lf 46732801155093) (lf 1035922479140782124) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953460897) (lf 1026943867457142880) (lf 12953460897) (lf 12953460897)) (lf 140203773452495) (lf 3892740107)) (node (node (lf 88521223348365) (lf 7114129460) (lf 88521223348365) (lf 88521223348365)) (node (lf 182524098199620) (lf 7231871349203642138632) (lf 182524098199620) (lf 182524098199620)) (lf 3162371) (lf 116553870278667)) (node (node (lf 1026915284114751620) (lf 105557948629050) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15101272277) (lf 118756651761676) (lf 15101272277) (lf 15101272277)) (lf 3359031) (lf 1080947480969248792)))) (node (node (node (node (lf 1597575) (lf 1116976278525247512) (lf 1597575) (lf 1597575)) (node (lf 1908873) (lf 139646433034298) (lf 1908873) (lf 1908873)) (node (lf 1794205) (lf 8560009907512451268628) (lf 1794205) (lf 1794205)) (lf 3490125)) (node (node (lf 647179) (lf 8412634117704157593628) (lf 647179) (lf 647179)) (node (lf 105015642841239) (lf 116555346772040) (lf 105015642841239) (lf 105015642841239)) (node (lf 135805726941383) (lf 104464745218086) (lf 135805726941383) (lf 135805726941383)) (lf 136348770959367)) (node (node (lf 12282224791) (lf 9371900847131911159852) (lf 12282224791) (lf 12282224791)) (node (lf 55531042054213) (lf 5534689829625983565832) (lf 55531042054213) (lf 55531042054213)) (lf 679987) (lf 136347495333899)) (node (node (lf 14966579355) (lf 1035947767908483124) (lf 14966579355) (lf 14966579355)) (node (lf 6107586579) (lf 7305766411889671651336) (lf 6107586579) (lf 6107586579)) (lf 3162383) (lf 1026940571136852058))) (node (node (node (lf 9463472261) (lf 7084324429206577840156) (lf 9463472261) (lf 9463472261)) (node (lf 792728653582860428) (lf 1080987063388209210) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 140202833862815) (lf 8191048005539336503318) (lf 140202833862815) (lf 140202833862815)) (lf 3375457)) (node (node (lf 7600842271574581133446) (lf 1080949679992946716) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 483357) (lf 1080989262411497544) (lf 483357) (lf 483357)) (node (lf 62129454227529) (lf 118759067680816) (lf 62129454227529) (lf 62129454227529)) (lf 1080947482513244184)) (node (node (lf 14563877015) (lf 4832313396) (lf 14563877015) (lf 14563877015)) (node (lf 56630151028807) (lf 82472499068936) (lf 56630151028807) (lf 56630151028807)) (lf 17114800375) (lf 105562444922938)) (node (node (lf 123708011454621) (lf 1117019159478976564) (lf 123708011454621) (lf 123708011454621)) (node (lf 972894631594852500) (lf 111059801817096) (lf 972894631594852500) (lf 972894631594852500)) (lf 3522841) (lf 136348770959466))) (node (node (node (lf 1630343) (lf 819740897981153308) (lf 1630343) (lf 1630343)) (node (lf 1369155862660481040) (lf 1026926274868215872) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 6778806339) (lf 7231844337501482516506) (lf 6778806339) (lf 6778806339)) (lf 3285391)) (node (node (lf 3422740499) (lf 1116987273641361452) (lf 3422740499) (lf 3422740499)) (node (lf 864796144030826654) (lf 9150593983432754987092) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1630361895557480490) (lf 8781560015069509140550) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 819749699509993516)) (node (node (lf 981871590655615114) (lf 1026926274868150324) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12101532535098123534404) (lf 8191075019440519381000) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 16712016089) (lf 105562176553024)) (node (node (lf 12013887651) (lf 954863182198407222) (lf 12013887651) (lf 12013887651)) (node (lf 1108007568218308758) (lf 7231844329804901122060) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3260711) (lf 8855211858086892765208))) (node (node (node (lf 1663115) (lf 7527136358968959959068) (lf 1663115) (lf 1663115)) (node (lf 3959873587) (lf 8855446067257749012544) (lf 3959873587) (lf 3959873587)) (node (lf 1044961022799544484) (lf 108862389141536) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3449251)) (node (node (lf 83418980732527781374738436) (lf 1144008871808286764) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 5570617411) (lf 9150621013826612281444) (lf 5570617411) (lf 5570617411)) (lf 1144046262788145326) (lf 9060286516)) (node (node (lf 2214846491) (lf 954875276826345524) (lf 2214846491) (lf 2214846491)) (node (lf 13758931085) (lf 7969741112153366380552) (lf 13758931085) (lf 13758931085)) (lf 3318163) (lf 125353386082376)) (node (node (lf 1324114368157466630) (lf 1008911876090232890) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 15101272217) (lf 82473304375316) (lf 15101272217) (lf 15101272217)) (lf 3547567) (lf 1008889885857628184))))) (node (node (node (node (node (lf 548871) (lf 7822284261949826400280) (lf 548871) (lf 548871)) (node (lf 8486322024707295297670) (lf 1116998268757737530) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 52232909840411) (lf 7231817312605183361044) (lf 52232909840411) (lf 52232909840411)) (lf 3293511)) (node (node (lf 80999653353768227677749252) (lf 8855301932278463594524) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1387137825643986964) (lf 9372026958916594040896) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 61029942616135) (lf 7453250307880231714852) (lf 61029942616135) (lf 61029942616135)) (lf 3219847)) (node (node (lf 954848893111279762) (lf 981879282807144492) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 15235326147) (lf 5903588682303826657288) (lf 15235326147) (lf 15235326147)) (lf 202317723713640) (lf 116557561364532)) (node (node (lf 4228112411) (lf 1080976068271767604) (lf 4228112411) (lf 4228112411)) (node (lf 6375989319) (lf 7231889363602151653384) (lf 6375989319) (lf 6375989319)) (lf 3547567) (lf 131950724382792))) (node (node (node (lf 1597587) (lf 8265096191712208519192) (lf 1597587) (lf 1597587)) (node (lf 10994520700901422022666) (lf 1144026463994478650) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1745053) (lf 104463537258516) (lf 1745053) (lf 1745053)) (lf 3490133)) (node (node (lf 1433745) (lf 8855392004271011168284) (lf 1433745) (lf 1433745)) (node (lf 1499289) (lf 1026940568519524424) (lf 1499289) (lf 1499289)) (node (lf 8781695141208057757862) (lf 8781559997477323096102) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 83572212269080)) (node (node (lf 48929945346069) (lf 864791188308672564) (lf 48929945346069) (lf 48929945346069)) (node (lf 125908377182403) (lf 81372987424776) (lf 125908377182403) (lf 125908377182403)) (lf 1859795) (lf 100064886734902)) (node (node (lf 35736342732825) (lf 1035951066443415604) (lf 35736342732825) (lf 35736342732825)) (node (lf 1744981) (lf 8781505937789120135176) (lf 1744981) (lf 1744981)) (lf 3326223) (lf 1080987064931844192))) (node (node (node (lf 11074183301) (lf 85766739230748) (lf 11074183301) (lf 11074183301)) (node (lf 12819243183) (lf 1144039658134208570) (lf 12819243183) (lf 12819243183)) (node (lf 1843297) (lf 90170020102166) (lf 1843297) (lf 1843297)) (lf 3539297)) (node (node (lf 2214731785) (lf 94561892728876) (lf 2214731785) (lf 2214731785)) (node (lf 434205) (lf 136347495776328) (lf 434205) (lf 434205)) (node (lf 15638257893) (lf 122058542137406) (lf 15638257893) (lf 15638257893)) (lf 85765799510023)) (node (node (lf 119307817394313) (lf 125351036928052) (lf 119307817394313) (lf 119307817394313)) (node (lf 15503843527) (lf 6272586614173472079880) (lf 15503843527) (lf 15503843527)) (lf 17114783927) (lf 123154631229498)) (node (node (lf 8265006124671624773776) (lf 864791188308705334) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 16577716441) (lf 130851011411976) (lf 16577716441) (lf 16577716441)) (lf 3178785) (lf 7822122132363240767512))) (node (node (node (lf 79791760533807327459983364) (lf 918820090991296540) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12953460909) (lf 1144019866924679232) (lf 12953460909) (lf 12953460909)) (node (lf 15504007363) (lf 8191210137324945391642) (lf 15504007363) (lf 15504007363)) (lf 3457393)) (node (node (lf 10403111059) (lf 864785690750566444) (lf 10403111059) (lf 10403111059)) (node (lf 1144019320927797406) (lf 9371981933915436531796) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 69826572574823) (lf 127556905664586) (lf 69826572574823) (lf 69826572574823)) (lf 94567328710700)) (node (node (lf 15944730714125) (lf 1144019866924613684) (lf 15944730714125) (lf 15944730714125)) (node (lf 99740291233317385788735498) (lf 7305649318299359805448) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1720444884563640382) (lf 1035933476740448320)) (node (node (lf 10773348927598900822020) (lf 1116992771199664182) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 66526426865737) (lf 7453223273088327909388) (lf 66526426865737) (lf 66526426865737)) (lf 3211569) (lf 83567715975192)))) (node (node (node (node (lf 1106053) (lf 954846689523990552) (lf 1106053) (lf 1106053)) (node (lf 1368201) (lf 119852807815226) (lf 1368201) (lf 1368201)) (node (lf 1558295504352788506) (lf 6125039689778361270292) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3490121)) (node (node (lf 95118293082253) (lf 954848888547246108) (lf 95118293082253) (lf 95118293082253)) (node (lf 65424633159703) (lf 1035940071326974024) (lf 65424633159703) (lf 65424633159703)) (node (lf 61029808136231) (lf 7305766427282834440228) (lf 61029808136231) (lf 61029808136231)) (lf 3408255)) (node (node (lf 30238247673875) (lf 1080958476085690412) (lf 30238247673875) (lf 30238247673875)) (node (lf 15235375299) (lf 6493884492663606050824) (lf 15235375299) (lf 15235375299)) (lf 132507124957360) (lf 125353654517812)) (node (node (lf 6375858207) (lf 1026937269984591924) (lf 6375858207) (lf 6375858207)) (node (lf 14966972619) (lf 8191120055436793167880) (lf 14966972619) (lf 14966972619)) (lf 3227913) (lf 1117004867103031372))) (node (node (node (lf 1409359877) (lf 8855392002071987912728) (lf 1409359877) (lf 1409359877)) (node (lf 95668988559498) (lf 1117009263874179130) (lf 95668988559498) (lf 95668988559498)) (node (lf 69825498701903) (lf 111060607123476) (lf 69825498701903) (lf 69825498701903)) (lf 3473755)) (node (node (lf 1695883) (lf 1008892085552283676) (lf 1695883) (lf 1695883)) (node (lf 16711688345) (lf 1035951066443415624) (lf 16711688345) (lf 16711688345)) (node (lf 62129454243941) (lf 7453367404769078444074) (lf 62129454243941) (lf 62129454243941)) (lf 83572212432920)) (node (node (lf 48930482233365) (lf 981884780365135924) (lf 48930482233365) (lf 48930482233365)) (node (lf 1026937276964839618) (lf 5903633718300100444168) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 2023543) (lf 1026920777309929483)) (node (node (lf 87045020344130017658339344) (lf 1144037459110920244) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1531272257522401300) (lf 7969876220142187741192) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3162391) (lf 1035953267949748324))) (node (node (node (lf 73735) (lf 1008892084880834588) (lf 73735) (lf 73735)) (node (lf 16040452267) (lf 136347495776314) (lf 16040452267) (lf 16040452267)) (node (lf 193520556769312) (lf 8191210135125922136086) (lf 193520556769312) (lf 193520556769312)) (lf 3457381)) (node (node (lf 10805715085) (lf 954857684640104492) (lf 10805715085) (lf 10805715085)) (node (lf 69823350956091) (lf 981896876067078220) (lf 69823350956091) (lf 69823350956091)) (node (lf 16175145189) (lf 108864805060676) (lf 16175145189) (lf 16175145189)) (lf 954848892238331932)) (node (node (lf 50031738724379) (lf 136347495383092) (lf 50031738724379) (lf 50031738724379)) (node (lf 40136939708425) (lf 7305604282303086018568) (lf 40136939708425) (lf 40136939708425)) (lf 2039929) (lf 126453166161978)) (node (node (lf 2885984291) (lf 981884780365168694) (lf 2885984291) (lf 2885984291)) (node (lf 16577667223) (lf 7453151215494289850380) (lf 16577667223) (lf 16577667223)) (lf 3178789) (lf 8855139800492854706200))) (node (node (node (lf 106507) (lf 1026906483658801180) (lf 106507) (lf 106507)) (node (lf 16174817457) (lf 9371864829330008408128) (lf 16174817457) (lf 16174817457)) (node (lf 1603338648727339044) (lf 90170691190816) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3391859)) (node (node (lf 1220629) (lf 981879282807029804) (lf 1220629) (lf 1220629)) (node (lf 4362477601) (lf 8412724223781565628506) (lf 4362477601) (lf 4362477601)) (lf 140203907735783) (lf 1080958477897957420)) (node (node (lf 10805813403) (lf 123151745351732) (lf 10805813403) (lf 10805813403)) (node (lf 981897982089117834) (lf 8781388844198808289288) (lf 981897982089117834) (lf 981897982089117834)) (lf 140204243271870) (lf 112159514787912)) (node (node (lf 11611185285) (lf 8486529194683838267446) (lf 11611185285) (lf 11611185285)) (node (lf 53332287234073) (lf 107761535320076) (lf 53332287234073) (lf 53332287234073)) (lf 3375413) (lf 1026904284635496472)))) (node (node (node (node (lf 1597573) (lf 1035911484024619032) (lf 1597573) (lf 1597573)) (node (lf 1908901) (lf 7114129466) (lf 1908901) (lf 1908901)) (node (lf 1843419) (lf 7453205263087864905748) (lf 1843419) (lf 1843419)) (lf 3342667)) (node (node (lf 6346382602072256233604) (lf 1080949679992668188) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12819292327) (lf 1008922871206674504) (lf 12819292327) (lf 12819292327)) (node (lf 131407277777095) (lf 108862657576996) (lf 131407277777095) (lf 131407277777095)) (lf 100064618266635)) (node (node (lf 10256632915856673923078) (lf 9371864818334892130348) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 55531042021443) (lf 76974940848136) (lf 55531042021443) (lf 55531042021443)) (lf 974947) (lf 131948911951883)) (node (node (lf 14966595743) (lf 1117009263874179124) (lf 14966595743) (lf 14966595743)) (node (lf 16040845519) (lf 7453277314084833198088) (lf 16040845519) (lf 16040845519)) (lf 3244301) (lf 1117009265149542484))) (node (node (node (lf 2483134469) (lf 9150593950447406153752) (lf 2483134469) (lf 2483134469)) (node (lf 24741897609229) (lf 1117012562409111610) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101321435) (lf 130851816718356) (lf 15101321435) (lf 15101321435)) (lf 3277151)) (node (node (lf 1433759) (lf 9371972895929856196636) (lf 1433759) (lf 1433759)) (node (lf 532539) (lf 1144037459110920264) (lf 532539) (lf 532539)) (node (lf 62129454243913) (lf 7969876242132420296752) (lf 62129454243913) (lf 62129454243913)) (lf 1008889888475185176)) (node (node (lf 88520954929289) (lf 1080963973643681844) (lf 88520954929289) (lf 88520954929289)) (node (lf 8412670172895966150788) (lf 7231799291609604079624) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 8523800679) (lf 1116992772206690358)) (node (node (lf 106113677893785) (lf 1144039658134208564) (lf 106113677893785) (lf 106113677893785)) (node (lf 14564368533) (lf 7969885227341442498568) (lf 14564368533) (lf 14564368533)) (lf 3326231) (lf 1117019160485757030))) (node (node (node (lf 1122439) (lf 1080949679992504348) (lf 1122439) (lf 1122439)) (node (lf 1450033) (lf 954868679756546112) (lf 1450033) (lf 1450033)) (node (lf 1859683) (lf 118757322850326) (lf 1859683) (lf 1859683)) (lf 3441003)) (node (node (lf 1543675923) (lf 1035922479140732972) (lf 1543675923) (lf 1543675923)) (node (lf 140200686117039) (lf 8412724220483030745172) (lf 140200686117039) (lf 140200686117039)) (node (lf 61030076604459) (lf 127556503011396) (lf 61030076604459) (lf 61030076604459)) (lf 1116978478555529244)) (node (node (lf 85232590957989897410068490) (lf 954868679756480564) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 48933166948361) (lf 7305631303900850290696) (lf 48933166948361) (lf 48933166948361)) (lf 206716307046488) (lf 136348770959418)) (node (node (lf 11476983971) (lf 100062672142390) (lf 11476983971) (lf 11476983971)) (node (lf 1108007568621060246) (lf 7231817308207136849932) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 3162407) (lf 7084324427007554584600))) (node (node (node (lf 1155211) (lf 1116978477548388380) (lf 1155211) (lf 1155211)) (node (lf 1466419) (lf 8412697187890150195264) (lf 1466419) (lf 1466419)) (node (lf 128108474179749) (lf 8560145022098342395936) (lf 128108474179749) (lf 128108474179749)) (lf 3375481)) (node (node (lf 46732801187861) (lf 94565114003500) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115624206496) (lf 9150666047623862812768) (lf 106115624206496) (lf 106115624206496)) (lf 1144046262788341966) (lf 9328607284)) (node (node (lf 10805813389) (lf 131948912115764) (lf 10805813389) (lf 10805813389)) (node (lf 182524098199564) (lf 7305658325498614562824) (lf 182524098199564) (lf 182524098199564)) (lf 3195139) (lf 116557561364552)) (node (node (lf 1368103) (lf 918839882200645690) (lf 1368103) (lf 1368103)) (node (lf 16711885013) (lf 5682272796012252938260) (lf 16711885013) (lf 16711885013)) (lf 3522871) (lf 1116976278525083672)))) (node (node (node (node (lf 1204363) (lf 1143997876692123672) (lf 1204363) (lf 1204363)) (node (lf 1044931881714614408) (lf 954875276826345530) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1843413) (lf 90169885884436) (lf 1843413) (lf 1843413)) (lf 3375445)) (node (node (lf 9961593097067841011718) (lf 9371864809538799108124) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 9076653868811560468630) (lf 1080980466318344264) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 131407143297191) (lf 7969849215037097885734) (lf 131407143297191) (lf 131407143297191)) (lf 702645113813434392)) (node (node (lf 6715326495144419672198) (lf 9371954890327439704108) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 55530236715013) (lf 5682263782215928414216) (lf 55530236715013) (lf 55530236715013)) (lf 1666396739890462770) (lf 136348770959412)) (node (node (lf 12819095703) (lf 119853881704500) (lf 12819095703) (lf 12819095703)) (node (lf 1745107) (lf 7453340364479616499720) (lf 1745107) (lf 1745107)) (lf 3211535) (lf 1117012563684425818))) (node (node (node (lf 10000343173) (lf 8855211860285916020764) (lf 10000343173) (lf 10000343173)) (node (lf 96768634470564) (lf 1117015860944044090) (lf 96768634470564) (lf 96768634470564)) (node (lf 17114587355) (lf 87970996813846) (lf 17114587355) (lf 17114587355)) (lf 3408225)) (node (node (lf 1187857) (lf 1144000075715657756) (lf 1187857) (lf 1187857)) (node (lf 532533) (lf 1117018059967332424) (lf 532533) (lf 532533)) (node (lf 66527500738633) (lf 107764890763326) (lf 66527500738633) (lf 66527500738633)) (lf 1116976279532273688)) (node (node (lf 10805780629) (lf 112155286782004) (lf 10805780629) (lf 10805780629)) (node (lf 12027628456416746422278) (lf 7969669054559328321544) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 16712130791) (lf 9060286522)) (node (node (lf 123708011454609) (lf 1144040757645852724) (lf 123708011454609) (lf 123708011454609)) (node (lf 14967054547) (lf 8191264170624869285896) (lf 14967054547) (lf 14967054547)) (lf 3195163) (lf 1117024658312331376))) (node (node (node (lf 1122313) (lf 8855256896282189807644) (lf 1122313) (lf 1122313)) (node (lf 11879702701) (lf 1035933474257174592) (lf 11879702701) (lf 11879702701)) (node (lf 7181492323) (lf 7305631313796454940698) (lf 7181492323) (lf 7181492323)) (lf 3309935)) (node (node (lf 5570224147) (lf 1144008871808237612) (lf 5570224147) (lf 5570224147)) (node (lf 1144019871287656622) (lf 9371954912317672259668) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1957999) (lf 118760544075846) (lf 1957999) (lf 1957999)) (lf 94561892663307)) (node (node (lf 981871590588432522) (lf 1035933474257109044) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12101532535098123534344) (lf 6125057697579801018376) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 136905708339416) (lf 105562444988480)) (node (node (lf 15235113123) (lf 981884780365283382) (lf 15235113123) (lf 15235113123)) (node (lf 1777753) (lf 7305631306099873546252) (lf 1777753) (lf 1777753)) (lf 3309863) (lf 9150359763266782461976))) (node (node (node (lf 1155085) (lf 7822284264148849655836) (lf 1155085) (lf 1155085)) (node (lf 12282388643) (lf 9150593972437638709312) (lf 12282388643) (lf 12282388643)) (node (lf 125909249589412) (lf 111061412429856) (lf 125909249589412) (lf 125909249589412)) (lf 3473785)) (node (node (lf 83418980840616371454885892) (lf 9150449846254446313516) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 6644359235) (lf 9150666049822886068324) (lf 6644359235) (lf 6644359235)) (lf 9372026984762097385646) (lf 4832264203)) (node (node (lf 2214846487) (lf 981896874993221684) (lf 2214846487) (lf 2214846487)) (node (lf 112713499443340) (lf 8191102041038283653128) (lf 112713499443340) (lf 112713499443340)) (lf 3326211) (lf 125353654517832)) (node (node (lf 1324114369164140550) (lf 1026926274868150330) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 16711884953) (lf 7969669061156398088212) (lf 16711884953) (lf 16711884953)) (lf 3162439) (lf 1026904284635545624))))))
set_option maxRecDepth 524288 in
private def p18530 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x362e18383309b130a9c16e4d8789e215b22ebc1cd1a96175c0fd4d858a8a10e42b84d838342047a6bdc0591af517260258330862f16542e441e7862e079a343c6870b15360618083309aff00a41994d6b9ad60452686c4890a0a34340fe4d579aae0b726bec231013535ce1ca8d049abf162c2d781149ab715ac1714d5784aa15b26a4c5450ad934ee070811e9a6b15ac12a82e48d1b11dc19a46898c521022343c5af0ca51a1618083348cfb351c08a46759a920192183c307060a14b2339c545087215b2338c427021119b606280370476197a0ffc1ff1abe0d02334c0db0231197e0378d568b2701bc2c9465d80a634ea32cc17f1a69089e0398226870b0e146ad465382fe35ca2efc17f0bbd01a6027806880cb013c0324067809e019a0a8c07102a107ee02981fa811701bc045415380e2054a0abc07102ad0d0602a8340810f01bc043433f80aa0cfa1a1c0550685055603881548403014c10041ff80a607fa08cc051023104560288114822f014408b411380a2044a1b2c07506c902260378088811b01bc046436780ea0d9a326c67d0ce1191633e86528b7319f42dc46198cfa19322fec6890c3115e633a85788ba719d42e945ab8cea16aa2cec6850b3915d634285748be717f42f945bd8bfa16f2321c6450c8518c632286308c4f1914313461d8c8a1872307c6450c1d193e33486588c3719a430d460d8cd2183231dc6690c9d15fe346857e8bf317e431d46398c72197a2eac6390ba918de32e86368b9b19742e645778d0e15da2e8c6870ba1147e339851e8aff19b428f400d8afe00322bcc579001915de2bb800c8aeb15d40064c17818e013c60b4d65809e05f4064812d005e058c60b4047808e04fc0814145832a051268cc07b1a3108a603d8228813701dc04d436980fa0da21b6c07d06d9081e02d8206845f01ec117422b80f608aa116c07b04590d2602e8348823f016408f409980ee026204bc077012d056e03c815a82b301e40ac41478082051a677c05b19dd2f8602c819317c1305e6b2806497c304e408f45b1819216c25e7cbe102ca058c5e74be197c2059c60b4d71830e014c1468d709a6300f402b8d308c2f17e430b4d7b832602f22d1c24f0a0107f602981fc80d7015c035409f8b46027a2c9c5930115098e13180bc8bff17fc2c54d798b7e18026bbc6010c231a1c308436b80fa0daa6bac1650d410dbe03e836e8b6b0a342da45a78b4e027a6b9c04f025204522cec59d013d356613782f69a7734ec0fe466f8d1219bc28f4d4b809e00c403245df8252031c2dac04f0b6a18e42ef81fb001200146a545b5809e16442da8d589a9f003404f8d4f0aed178e31c85e29aa301ec6a846098bf218222c9c593013d167e2cf809e849701ec1254d659aca06ba2c7c58f0b2d35c606d8112844f0ad41134d6f80e6089a6b6c2b71295280e15c82bf140535ae6a385ca8b37178c31c859a8497075c125822e9a5f0e6c1f58d2e8b0b16143134d699a26112a6b3c5310aa518ae344862a8cf719f433d45a58b4a027a310c6890c4106f60de82f68d171a343458d28833f01640cf8299023d05160a282f301a207022edc6750bb535962e5858f8cea163a2d8c0531ac9168609481ae8af7014404f85a10af616c408c4d65805e01922cac6870b2917962f2825c9a8b147c6a286488bc31a1c2f04d5d80a635722c9c59d0d0a164a6b1c0c50476097245dc4e311751606304809f0b02169a6b0c5a1013d180e33a86029abf177c31c86069abb07440fe4d5b85f60d0a6acc0650006044a6abc08704b635562ca86870bcd17b62f6809e9a8f19d42d845ed8b6219d42d0457d8afa17b214bc29705cd16be34285ae9a6b014401880c70252019404f8d350b15170e32e85c28baf351c2eb4d538d0a175a2dfc6870b7d35460e9822e8bff1a142ff4d4f8d0e167a6a6c0cb035e027c69a85c682bb01e40ae45dd813e16842bd85b1022916ce2d9865d0bb9352e08980651a9316bc6a3c6850b1516a634385a89a8b1a343364d43819634da69cc07b1a71350614c82e69a7f0a841734d3d8afa177a347c68f0cab1a2432a4d3b8bbe027c2be85a49a7309341164d3784b6179604f85e51a6b1a142ce4d33814a029c1734667877204222c1c5830ccd34c6066806a99f314c42b38cf90aa1057e03c815e99fb0f5c1ec83931a090b862988cfc85bf0b8405b82de9a2f09bc28a45f789de15ba2c3c3ed0982345a0edc5870bed07660ec81db0a5934be1d586270aaa16162c286809a5b348c2c4c5890d1534ae29984b90aa134a629885688be31a242f845898b1219dc2aa4d278a621552692c6230755348e29c85688beb1a342fa4d2188921884344863e8ce319c428f46238cfa188a68fc53d0add16ee2c285ba9a3b187c314c68d0c51346e17b826584e6099405e4229849a08a268cc24b0455345e2a88d158892344e33d867d0c81344600980270661343e5e08bc506a22ed2686c25d0bae1a142f24d0b815202e40e14d098c0a341e32e85b28a4702bc05a802a87b715042af41cb8aba0524201414781a2015c0a3806a838b072c05281c487ab0f6c29183d49a0b017418083489a0714d41f885549a0319e4325c6890c9533fe1b1840e99fb154c67dc56719f319dc67bc68d0d1533d629a855499e733c415b82c310e933c644382bd140933be0eb824b040d) (ReplayFast.packedGroup 6 0x132c2e28bc118ae337c64c8c8102521a4434986bb067a19622e2c6ad0d4a1712356c6b70d5a1a941f086b28d4b017402c839f07b117162e283e907ca1dea2e2c79107de1dca1e3c5c50d4a0f1c37c46d388521b4a388cb3d0d7b048c59343c7816a02c422283f7078e1af42ae82ad0836048402e805b003a003c19887110e52320c63e8c7918e237fc24587730f0237dc3b647298242017402c81291bf61a42388c05d00ae2d645e28bb5175a0d3434846f987ee1a9402b855d0d7a2f0c15681210032003c38881090df11c4602e805918b6315462183550d211be6092812918351af609080b101460ab40e446a587fe0ab435245c587fe0ab4352875d0b8a0aa429e855d055a0ffc02e805b00ae006400787290df206b43858b2107ee042435e8b2b163a03d43888b290ad612aa590c05b00b2015c00c800f1662048c590876587ee042237cc55d055a1d742e283ff00b6015c00c800f0df22c8c3b283f702121af46fc8b2b80ba015c00c800f02121af407a8b2509162caa591c53d0aba0ab437c82a90eba1ca42e283ff00ba016c02b8019001e12ac1fb81090d7a03d45948b210ad62c7602c80570032003c08486bd01ea2c741468b228e531cb40d687288ebb171405883ff01460ab40e486ab80ae2d622e2c2ad0b8a1d7415f86fc8d231dec35681ad0eb9171600c83ff001e0fdc08480b1014614f42ae82ad03920f7c02c85c50e2237f434886a58d560afc3524691825204b460183550d2137f602e805b18e231f42458c828b8b016400e800f1bee37f419a85c51bfe3806094812d17f937fe63c835919051c463b282bf0e2137f602e805b09de12aa6fdcc5306aa31626fcc0f516411d866fb86b88d7b1acc3c881ad0ec1171635686bd0d6e1ae42e286b29bef017402d8d9788c212a22e2cde31b2d166e0e681fc8a47148c1a44599872a0d220a8c5470add001615a8235000a054400180090b3500162e285c30bc616641138005010d055e20381568cd30614334430f87460c3c2964cf385120a341738ba090bf14d421c885f1bee108c6794df79bb6276242fcd850a6a0af4211885f05aa33ca6fac391061e0da26f9c64f0c5d1f2e6f98df50f9603d44514df581e203dc4144df38fde2144079898e9be319e4325846c9bdf13bc2a1856c9bdb14cc2a84deb873e15342964de9863a379e22d846c9bb7151c16a85708d1f0c6c25f846c8c6310b4318851b0a32136434785648c6310b43188dda9bcb14c42a84de387c212f46f0c31d1b39377e331850a9bbb15341e9433988b60ce426c4ddb885a10226ecc4e108be13626ebc0950481199630c86648bef150c2fb4dc58a4e0f72681ccf70acd1d1e31383a88be7375c2f98dc705721b6a365c07700f60902354c1f1047917ce6eb86e1055a372439385f31b8a1b2a341c07700f609b412045f38846373c3a381e11bb203bc37b8279050e17cc3418d0305561aa26ecc07700f601e40bd82f50481375e15d82c50ded375616982e09ba7116c237470787ca1b3e1cd83aa8d6b1b3c38386a701ee1ad2383c0f301e21c1a367c6a10d8a03d43674dc99b921d5a6e8c45b04460d8c26e467180ee007c00880790ce205ea6e7c07700f6090a09ac0ab003e047c155813480d30e0c0344dc780f601dc6e34dcd80fa01e46e5c3a1087e10526e3c26704810a4629a8dc683b7076c1484dc7852215540edc1db0d0504d609a8dc7057a0adc3664135803e02ac08f807700f204e409a817a9b930ae438f4dc7803e02ac08f8135003e3714365807700f22f840bd4dc5858e1bda6e1c1dd03be14b26e0c38305f60d0c6bb83668aeb014c0e685749b7f0da420d836e83c707340f14dbd833605626ddc0d3032a02f26dcc0d3032e02f2561c4bf09762b0a6dbc4b5097212c455e468b8d1619da6d7cd010aa51e2e02c8dae8efb14d42a8476d8efa1db418e878a8efb0c8418c877c9b6b30ec26d4db38a1236c62c1867e80cf0bec1c1835300ce0cfa6d7c05d07a912661ca856c861b0f14186856d09320d222cdc235010e166c6b74dad893e081a6d5c18501b605426d0c0eb02be10fc16f4c018aee16322eec0510bb92ffe025802a839f073c11b8d6e871b0e346d0469197fe30041e28bfa8bdb05fc2f681168c6318c4348862f0c9e138c26c85170ac934b61698d2c9b5333dc2b24da7857e254247ec951058a23f26d2c869058627e2225c45908dd042e22586430d21041e0858013020d368e27185669b430c241a4433988da186432b432f865e005c19c4d9f885a112a6cec6210c9611b428d83a89b3715341ee4d99873e0ef2182c52708f611e402583050661365e31f84489b2b11940154d259a4a18b26c9c6790aa936460d6844e9a131194231802a98cf13cc05e474d8a8a15c2389c71305721d32627c26d0a2130f603a806f06ed30ee33d8656881f0e6c20740cf80ee033c05e4317835e0c5c04345ff987606142ff4c3b987a30ec0c68c66987b062c0c3818f187917fe0c48187189d01a617d8355068217fc0344ba5974a2cd40c78b40974b062c0c68ba4823301441c28d090231174e1ac806880cf17fc033403d807a02622bcc19901ce05620f3c0eb02b1044e0c5828d022503fe2d585d30af2079c07f4d8f832a072224ec499093a14b26c6c19503810a6e14a829b06170c34185852c9ae30a346b885b303f5)) (q (ReplayFast.packedGroup 6 0x166a246c18b0b691136080803b051e017402b8bb500ae2f0402b834b175a0eee00e800f07760cf62108330863f073411d859301160cf42cb85db03f90bfe16e8b9c845714f42af41718166015c00d8231045605c45848233161905c611a823b16c104061478143051e00ec06fc3f50b4902761dc81430b4900ee14780df078e1a34080809d0f4a00ec1a787a9097201643b681430d6e05c410b8c51192a04a45f741718eda335a01dc0df013a1e941e387a90972015c5e280df078e1ea404e87a5097204041ef85330aa21a042dd868d0d320a3c0a186b702660bfc19d83c700ae113401d8bc300ae05c217fc3c70f521e9425c8533091a154204ec101078e0a3c3b680df051e1a3408082ff00ae2eb408083c7051e050c02e80590a92100c1d983dd01be1adc3468491095a0bfc1ef87a90992155c34085bb0266131c25687a90f4e155c33f858305f21a6402b87a1063e085c285809d16d5124617f83c70f52015c3688bc485ff2d0c00e800f09220ee417f4491869e016462881430d6e04a46018437842e3252080c68d01be10dc080835506a61c2c02d84911951040621b80df078e1ea402b871b17b21e9425c810117911c6e21b868d01be016c02b84ad02022df4248870b97b21e92248c3c70f52124424785510d2e19dc6d487ac886f037c1e387a900ae1e441f38bc101be0f1c3d4879107ce1a341a783550f2210dc2ab468d81be0f1c3d4828f00ba1a343c883e719be0f1c0a184028d1b0a3c1db868c8daf017402b8bb48da312e425f84c10f4a1e843c087a68d1b017466f810181be0f1c3d4828f07e61adc08086d1058e1c2a32cc05d00b632922efccdf06b6338a147c05d051e30b221bc6790c420eba147c28b06aa30d414580df051e30cc1a980b10146016c02c8bfd184230c421b86b7025230640e482f30542309c146872c886f2c84155821b0bbe3092147c28b069e0d4c14742ff898e0cd2147cc33083e016400e800f086e2ff46148c310d1a0cc42288c1f0dfa306460580c71c02036c3438d4a8517015c593400b891e3584301834300160bfc17e857b051e0a2c2a881178afe19da06fc057088e045c5938447022e017402b8bb5078e1b5c08b80df089b0f1c02b844d0d4a1db4320cbc50b730d345d6444d80ae085c5b5413f8d7e155469585570a5e1aec25684bf0ec1037e08b83c700ae037c36b844d0c8219ec2dc81330e3612b41a68659027e122c35f86bb097e155435c852f1bed1c6e08b83c701be1b5c22686410b7204cc33d871b0aae050c35f471b822e0f1c36b86a580ae2f0209fc143027e2d6a34ac05717891976230847a8cb3016c02b8b7d0eda2dd2307c5270a420f6206fc11701bd175e11d85928b4b00640078108891b0d84307868081bf0f1c05980b100b6016402b8b7b167a037c5e083ed07c21e5434b86a50a9a33cc39b40df80ae2f0c1e383df0eda050c5d682f900760d345e280df02e3027410d8b98813b016402b8b3d02fe016c5bd81cd0196027406e40df80ae01bc0388693162e2d4c0d481710d290376026859f0b4a19742bb8d3d0922123406e80df03f615fc08786770aa21afa04ec05b00ae2dec02c8b3d0162013400c809d067a0e0c0fe8bbd0bb215dc06d8b530826057a08bc3c700b6016408b8b2b0bae1db40a1871b17ea0d3c60180c7194231440e681291a961a4c2c58d530cb20cf40fe4c03878e1db46014bef828602c40518c790eba070c17a8bee9807050c05880a318f2086c3ae81c317df05d465a82e902c219b45f74bf582860f7c05880a300ba2fd463e821b0eba070c0ba8cb905d205843368bf297eb12b41e3805d00b2314c0948b070d7d1c6e595871b069e085c02e8c968e37045c2eb83c70eda325410b8b2a8baf2cac256871b06a62c1c38d83531656045c1e3805b0f1632a410b8c990062073410d8cbd01922fd435f80650bae0aac153858b0b8a354c0fe4bf580b2315c05880a3024204a464081c3039205840ba82e90cda2fd238dc117078e2f7c36bc3ed07c20fbc3ca86bf02021c6c16386d697bf017466f4bd98a921a925a1cbd9078e1db45a1834f19ad2f661ad835906aa01745ec4b2b822e01745958b4306b60d645ecccdf078e01743b68cce968701746714b2b869e0d5466b8353078e045c3b684ab86aa33a208bc11709560d5461a4b238e520d0a255c05d1859129e2558521094d045e02e8c2d069e0d4c6148c31076a045a590c217183d177e02d8c210192073402c8bfd01621d7460c8e0102fe177c6a585b50512162c6138d531a6a07f42478c368ebb02c4051875c963b086c6124b079a2a155a08bc353069e30c4614805b184201645fe83c7003a003c00d840303960cd43468121183211a460f80c702fe00c46a581cd0b1616342d785d10436045c0f28c25051a08c41198c270452308a346c01d001e1a3233ac67518be059c5ef467582d2058c5ec46538cea194a3c0c4c30ef715246fb47738a6215922c0c58106851db60a183b908051d760a481c88e7f35a42ab47299aee0d9237ec0b1003210a40ad46978a8a1a922f6c04d051a1a5c2f646f98df22c1c0b38b428df305a40b18b048d5b1bf415c873e821f04440878d4e8d2303d41d743c785620f1a2e2c0b100ba016462b8cdf051a123c6628d3519d50f1e2a083c70abe0ab405880a300ba016402b81c9042e) (q (ReplayFast.packedGroup 6 0xf742dd854d0a8a1aec25c8361063e32aa05ac0b3088e000c09181a5009a00ec02e8059003a003c2ad83c708560fdc1ee833107421bf407e822904b902ce0018123009a00ec35b83fb0006048c02686b702fe0c4401d83df01ae006c00e800f0d7e107c19a86b3022a16dc2fc80dd016615541c380b50865037629785331bee1aea059c04d0076000c09186bf083e1acc349817f06220f7c06b801b00ba016c2aa86790cfe19dc310860d19ee02cc360856509be0e2425385dd0d76031c24383608167017402c854508720f741cc83a8813716242b2408b8bb207f2026c01b000600ec026808b0292048406b805b00ae2ef45bd8b5907060bec0bf809b173204542db86090686122c10d8bc48137015c5de838300ea048406b80b28117022c01d801d001e026c1fc8330813700ec026814900ae2d64045837b06e2013402b8b1702fe048400180d702d2026c06e40b382fe08e2045c04d00ae022c5cc803b000602cc1db81490d56032c0bf812101ae02c402b80190296044c6a385cb035e05840b1815916a5052e02b81490d5604845d0817f01ae35ac0a581ae8167015c026808b173200ec0a486ab05da015c0598ba08297015c00c816102c636f45a940b385d202cc0588d888117013410d817480df030c18b404d8036000c01d81490242052c1a78355005e035c02d8c7918e2320c0268be3042e01bc637404d809a085c637404d80b631c4017804d039a022c1bd821b18fe31cc03a82fb180216c2037c1cd00de03046a5858b1aa615d419d81fc8453000c0a5c0d7051504062ab80b58736161201dc0b5003600ec1a9834f0016334a05ac44d003602d401d83530006049401780d701de02c4051805b00b2015c1e386bf0296040465482ab0ed2071c0b0821b197a16c4114858c816b000c01d812500360d541a7835300ba01640808cd307aa10ac05a8b07074e1ada05ac05900ba0f5405a80b106790e9e02d8ca9003a003c19a82ab054e131c39685c50f490ca6321844e8077006c02b86a506962eb419480b50162017402c801d001e0f5401d8331067b106434b84448653006c352834b00ae002c5d6403b80ba01641ea842508560f1c01d83e107ce1ea212ec0ef00ae1be40bd869e8473032c2ee42298b520afc07d41cb8c8617ea04dc67d0b2d022e051801d001e0ccc04d808b08d208c42d685d503c903f600e800f06fa027204bc18d0229006e19e86d700ba12ac65c848d03960cf400186d7005e017400e800f019216d409280d7003615dc32c85b10b1616342c88d530b5217442be8217192e07340fe8483012e0cd4234823903c9025e04580b10146003c1d3832901fa058404b823104b60974174850303820ac426a408b814600740078099066205841d9401b80ba177c2da8125019200bc02e86590b62162c2c685af0b2a174410b8c9717e6073400e800f003608ec1b881e508d20cca00dc05d0036022c2bd8231046a123c1148c84810f08ec043448f80ba01646228c8f01ae044a246c0030dae0cf4255805d00b616d409280d7091a0bcc3ae8451194a32e467085b1031a357a246c5b500ba016c6528cb91982032424641cb8dae01742c7833d0dae02c4051805d091e05242f681cb084e070a2f6c6d700ba0cf4229848e8b6b017402c8c528b1f333c1ac8ce28aef01742ef44ab80ba086c2ef82f508a61d72247ccdf06ae333a19ec33d00ba31f20b8c0d702e10ece1d380fc867b1b5c001805900ba314c06b812d0517031c017865282e31a1c2d841438b1e16c2044c1690111037e03981d10aed037601a80898186022201dc79107da1e52005c01d001e107c19e400381be017402b8bb50006037c14581750956050c2ae803b0856017402c85b508060ecc1ee85490a8a17b40b886ab01ba12b41ef83870b4a016c02b804d16f62f1c24787a50d761edc34d81ab001517b605a80b30a0105d602e80570c822ed20b8c03b0856016406f8057051612ac0a180b10b6a028c0e482f3174a070c0ba816105ea0ba410b85ed070e2e6458b806f009a03140b88d368bdb017402b8b95162619b45b345b58956037c2da45bb80ba016c2a484a88b6b0064007841f08460a2c0a181048b4b016402b8b3c886f36c428343b780b6015c5bd40df886e0d6406f84ab00ba30b467181430aba006400783b7020a108c201457b8476022a21bc0df0006017466743bb895a12e425f86bb0d72118423c41f9843632d206fc34f000612ac6148143007610ac0fc8355069e0e1c00184ab07be017402d805918a232842ae818d01be100c1d983dd0a9a151418f8bef086d0c7e02680c702521a4c35f85ed07761b0206fc0df095507e61aa834f19ae000e007801d000612ac04ec3b50661000e255809d0005037602c8057030606345974003807616941c384ab07be016c02c828b06aa30d42ae8bfd1842063418f8bd106f630bc17d821b184a01d40648355009a000c6b0812100c2180c06e8343001207e42bd431f86e22c74060802d00b63084026831f1641169602e8c2d013a12aa290c05d00b2149c29083dc8b2714ac29283dc8b0b16141d444ab80761136215878a800703242ce85dd0b16000c03243bb801633e2147cdb11acd040602e80571a1e0d4c255403b851e00ec080844d0b260d3c1a983bb19a5164e147803b0202113402e8bdf06ae0eec66744918912) (ReplayFast.packedGroup 6 0x6ba41ec4c10aad1f160dd82f68f87152c1028461098e12923dbcdb31acd1eb627384b50a0d17ee1cf85fa8f533354670834f178517ee1fb85fa8f171e2c4b246bf8cae19ec35f47a79a0215423d2c46503d611ea3d0c4c90a251d1e6d78de68e5b137c339471b9bce1bf63a386508c7318e415f82c70e5918e637e871a8c0f18e43034791857e1e423cac2790cde364a3c9c3211b391e4616288fe8f170b0446e477b8ef61e0615f82c512011dee46f82c112cd1b4636886508657120423d832b1b291db626785148ed30ffc1ed476187423772376c4610a961bb2138c2bf10a1098e13882628ebb12fc6f447378a7a15b2396c2c510791c6e41c82c110891afe29986be8e17137c28846fd85860b2446446f9866211fa021c04301311bb610284a88dcb09a435c46df857e213a36bc2c712b51b4e25f89528da3189c1d746c9857e2212361c461098611ea360c8490586255235fc4b10aa51aee13485148d7307c411f46b78d6e0b1c15c86c88d6f1b0c15e86f48d67280c2c646b18a8a14b2355c2bd108d172e25d84bf12ed17162e585c48d4b1a9455683f310691a961f683f110291a6e05c82e485171a6c145469f8cae18646f3469b857e0ae44fa46998572285a34bc2b91475164615c85908d2b009c00b81088d270adc4a1468d856e25222c2c945056e256a2bec57d05721612343c2bf0cfb0ae44fd466384f20a1a32fc2bf14e5196607a8d2e8ca709a412246418a720b442b34631857a2132005c45f0a66002a2fdc54107a5074e0ef81d308f502c629980b11bb117e642982c312bd17b61f183e71561177e25a8dec8bbb0f8c1f38ab28bab13042a8451d8a3a0eaa2e5c2c7057e22222e2c859058625922ddc2c7114d16be33c8556891f16bc24745b9874a03841ee445189a211422dbc6550cc6141a2d8c5b115d116d610c82448b63139c57145af858e0afc44545ad89c613ac57245a9874a14b22d2c3a50236366a2cbcd9d0cf1164615f8a068b1f0f8c1d7458d9ada25822c4c26b0489161615f89f88afb250415b89568af702dc0e44577889e344c2ab457589c22b9a2adc68b0aa9148619e830c89f3099c12244f7898e11ea255c4e319f1125e42b82c312c5123e42d82c312cd1236326865688ef064405e445381ea03dc3e4445183e21202226c3e107c62afa219c6790aa10bb619d82ec88270af442243c792ba0b0c42843bb929a0af442b43b78a7a15c21d9c2b90f850e261c483b1858e0e9e15c886c8713251415e884e870b0ae4163886886f7212c15e8940867b0b1c15c887286770afc16382b910c50ca6298853512710bb6176831f85860adc421431787c20f8c4bc430d92960af442a42ed908a0af449d428b92a60adc49e425d908e0af449e424787960c3211cc5391a5908a6062865e801f12c400741f98346368208cc18d0231078e01b857a81bf014c06f41d786aa16e20d7c4e30c61055e0c4815682eb00c40f1417189622b0a0adc2471b75056602a8384803b067400e415184a636b20a5c1a31a69050e1cb824f017904fe15f82b90e75045e15c82c50dbd044e13382f682030b1437240ff858a1bb207ec2d502a103362a2856e8167109419940b198761552051c50b1b62155a04ec391049e13ea04bc397034615ac222408985720adc3f240879b4a0adc15e887e80bb1f1c3e283e70fa1016e25e84b709822bf202cc4af097a12ec5624057957e36dc55c403d819a00f2026c9b50572291201dc4970b3100e60eb8d18803b0e3c2098444803713dc05d84f8803300e407f400f8a6611646f885528017045c2a9400380b2006c00c80030b4a0d4c62b40038032006c0058003003a003c026809d0075013605880a300b210a461f81490385000e02c80190036000c02d8057005e0d54096804d06e201746248c5917aa086c04481431895017607e803a809b04b40638355005e0164051805b003a003c01d8c4918b20ccc23484770436311c62581cd1a9616342ca85d1009a07946be8bd480af015c00c8059167901360b480868017006400d800b007701642d2834f18a1006600d803b00ba00641a7804d016631e42288cd5031a025a059c01b00320d3c1aa805d19ae016c6508003024a05c40fc404d8076006c00c834f06aa017466b855d0006049402683df027e1a0432182290165025e22380030032049400d8355069e013401d83df01ae0e1c04b841f0b6e0fec35985f90d7e040421940198006006c01d804d00ba0064091811308a61aaa089c0b10146052c201842703861aaa00cc05d009a00ec00d8003022600640a58402803302c405180570032003c21384250832070c34f815b01321be20a5c0570aba1902089c04d0076044c1fd86be822700ec1ef804d00ba0eec2ab867f0c1a0d84026841f0d660c6421086b080bb00ec02e855d009a002c1da840281bb0e6c1d440b387be113c35b405d8076006c001805d024a0ed400e800f066a0cc43bd805b00ae1a54059848b16f502ce3c980f30da5017601d80dd07ee00ec06e855b01660c4402683df00ba016435983fb0d6e0f1c21583dd07320ea4310863f089d037602680dd0076002c20140dd809a02cc01d83df083e1adc09f80b586521a02059c0b30006048c01d83df009a02d409f86810c8619fc30686bf088e100c1d8817f0622006c02e805b00b2112421583870a42)))) (q (q (ReplayFast.packedGroup 6 0xb946e6814b17721e723c6c07d00ee2c4c5d98ba906e60dfc3c684b30edd32d63d984b30f1132ae01180110f1e0cdc1b184190f3d329e3d980af0156008c0088ca7088a106c20c878f066e1e5c654c3211751329e03c8b4f00fa2ee43cf8ca587421052651c7b9015a02ac00f80210552081c3998b77055a0ac408f8b39051a0bfa650c029004e0a0a3d3c7a71bcd1d7625f875c993310fc6a44c978642379a64ac3e707d61f9a403c2bf100d323e6a2846c991725ac15f8a56990f11046c34c85915203d442c440d86c610323c8c45f09c212d43c84c6f89c2141a62ec25708dd315e2ae8cd2988736742194c1d802a35fa3fec7ed0a1b0ae43fe447b83e211ea140c2810055130e27784c30a190e5e1cb8c56981b15142218570831306140be818918851dce21687728cc30e6c22d832108da0d8c330475d8eba0f9c3d344db89c6136a0ffc48b03fd3026127822e97bb0c6c23644018802157a5ebcbd71946121c6534bd78916122466e416982d2059c0b18bdc82d32f5c0b48c5c979b30245e64c07980e05946094c09982a05946044bd3983a2f4c0b28c0c98c705a40b38c628bd731bc28545cd8b9a17aa641c839057220ea63fc0db02a52ee65dc840717652fde0098c7e91f30ae447c4b1f97ee04a458f4c7f804e0cca303c029004e0a0c1834565912a12f445c40d181a2064c0e4403f807e042227bc0d1039113b624383430c0e13b2274c38b08910a4e23084f681bf014402982928117037c045442f89d210bc2b24c6b857223aa427c0f3075d119e233834509511996283866508d916de10282e6874f0e9c427446f88b618ec3278c6b08dd16a613682f68b3f16dc26c4595844208dc2d443ad857e0c5a142c64b0c4211c414283ac811b0bec1c1805500ea06142d3859f0c2e17842ca83651ade053c0464c7b81b205f40a94c73853e0b2c2ad4c71874210fc1ee4c6f9b62154a635c64703c2088411f4c6784da143a62fc09904890c7e6e1822e84d7150462f4261857e0c7a0f1c0c503c5043e028810e817b09ac13080bc98bf0fec2af4c5b80920cc262cc4f118cd315e1248db898ab0b6416b80bc95b306fc17b45ed8bda2a741f68ad88d171a2c6f24c4b885a348a2c4c08f0b113126022804902f51dee214877a988f046c1ec8bf507ad3116104829e850309fc1404c41899e345a3bdc4cf0d761dea5f3c48108f6118c198495b857e1daa361c2130d851e2e3b384b90ebd1dee213876d04de108c4fd841d0ef61e2c4ad82c117cd27ee18b82bf14b507b623281ed08f5074e0e9822e93eb029c2bd46f988ca1be24adc95b057227f44fd842d13e92b0e2a68ac298570adc4634be79a4e19dc67b8be7059e0ae469488d3085a23425f3c2bf118d16a65f38c8b046a321a0ccc2cd1271039e0cc80e7023d0db61b68a1107ce28a21b6c3e30b510c0e1b68463060611fa478c2c5057223c246fc2bb0572237a37cc01500521be25adc26d04892cfe5ad8b3f025a31025adc123024a2d6a60dcc7b175e32dc6158d6518d5300e136823f05ee3006126822e97eb0e4c1a443d587be0f525f9cb99196a0d3c65c4afd93ba27841f189e683b714c40ed8d2695d30c0429145a987da2832140c54d0b5109fe13f828095bb0a542964ab781720d2254bc3cf078614b2140c2810055204e409880f07e22a5a409c3eb07c6204a53fc53115f9026e298809a911714641d4481d911620745748adc9413282415c8966911315341d282810a5906e60dc888894eb0f8c4e64a5b906e299453a83e114fd20de41b83e707c6296a0dcc3e707c62ada072c1b908a9038e07180e50a592ad605480b9039127d64fa89fb13ee2ad44fc495b92b6254c4ac895512ae10b455a4bef924e0b4c49d4be383e2090a416c2c512ed1f6e3f583f312d51f663ed83e707d61f623edc90507e61f6a40cc82d07ce0fac40c482d953a0fcc4164bdf8a9212921e9c3d91b060f4a347c45b0d1d27ce298853513e52f6605380a505c92d0e5a189c297ab116c26c4b0189662c025d2c32117492f2621c8dee978f134c2af4ba5863a2a4a5bdc43b0ae52dae6f98cfe881b13646f9840c968712f44bc4b2f89be15b22adc5310ab52cae25f8a5a964313bc2864795888215b234fc69f0c8d1a2629a8794801f0c6c00744f389e609943e280bc8cc31a2432445699a061982085c10b0ad1248e16289228c8f116c26d45bd8b7a191a58ecdf309b11c6e190871a960f0c646694afd99f61552574c3ef154125be1f4896e8e6f137c215873695cf18b4317867b0c9e154c28b84da95cb093c066438f871e0daa561c3a30a591ede27187b6956b0c641f08ab39a420372335c6430cd529c627185390ac929163d68db10bbd1c1e07a8706940f118423e461b87360d8c1f0831907520dd430d862494070c6406e49f19a2a15524dac4e30a0d258600a802906610106020821e9117222c40e490187c60f9c1f588128f2336d42a9478b8f221e2a2b3c5390acd23fe22f84eb09b5222e1f283e91569222656f83ed154520de41b8a70862f0c5c4bc89ad07c2265a18bc889062e0fb44b5488992de0f9c4c6483787da295a40ec837103a0f8441848858a6214d429989f090ff11940f5847e8947117c27084da840712a4251820309f921ce10982f690d313044b94863814202ac0e486709097134411541af86c6) (ReplayFast.packedGroup 6 0x1dc03d82c104821b82004c005008e12b40878119022a002404087b4823301ec03c8b8909122d3a040c48b01010456230853f0952082432e410f895a347c29e80af015a043c1048d970a2a13ea087c0ad0042087c32e8206810701dc03d86a8800b0014023c0470105022e05680ab021d020e041808a821f17cc16e408b8be60592041c0a100220ac403540478552011c150876a808f0aa40454005808e001404182a91969030e03d807916e20ad45a2408385521ee2023c0050256011c040848b0be6020a040c0ad0042081c055807b00f22dc45a282e716e617cc15a873d0e4e0b443ad4047815a0084103807d00f6011c0618b7901022e0424387b4818712b424587b90456122c3d7807d0046004403d83f70f060cd41a684bd170e2eac5d8838305f6135c2764047808e122c3dc848b055a020e3b382bf0e29011e0568021040e12b402387b90456008c00883f70f060cd41a68b74808f02b40108207008e04d45984047815a00841038561008e2dfc2b5807b16e201e45a28b73056a008c008874109660d441a687b316fa2dd41fb8334808f01e45a2818500fa2de417d83830046004420384350c6a18cc3018611067e0d941a6837106662dd2004c135015a008410380af00f6140400480470102122c39987bb05a61d3a040cb7109ae2e02023cb8509ae2e9a004c0ad0042081c03e8b9f16762de45eb828d0e65001605680ab000a0024023854b05cd011e0408083008e04346e284ad0952002400280ad015616da040c005001212b40408419015e02b420d80c309fa0a5c25340c3815a02ac03d82e705c60a9434187b30f2e1e3c3de87570de20c841118b868103106401180110669011e241812b00fa01dc0118011008e02045818b3b0106101420c80c3066a2cda061c2fb07060d341b987290681020e0408005025602bc0558023002212b422280830a92030c19a81d70f11030e1cf83f507b1020600280af015612b42a483c901021114041879f0842107c0a587bc8103008c0088419082e106c19b855f0f2e1eac3c7878907c22c1a023c047000a002405680ab1a81011e241812b00fa01e45968b411676101c1c382fb164601f459d80771606008c008808080130014095805500fa01dc0368023002201ec03c8dc9055204d45d080c30bfe011c5968b0316662d0459d8407070e0bec004836501030dc41b98333166d002620382b50c2a184c30b85e30b86169c0ab81550102002411340c3895a2e8404184190186045403d807d171601dc586802300220cd40878b86822b12b4041841900fa01dc011801100f20ad45828b51066a2d34087c37f03ae043a061c4ad010610640118011066a075c3a04083815e02ac1358444808f2e840c5848300aa01f403b806d003e01ec03c8083177e2c645aa8b8f07060ad408a86010c0617842df8d61039e36ac0618b6d02c2059c5ae80471651045603e8bbf05f60e0c1a140838316120c03e8023002201ec03c838701062d445c582b5022a0d0c17c8bab0bf60cd208ac07d00f62e2c03b8b15070e015403686010c0617846b081cf018a2da41098b968107120c03b807902b218042df811501062c1415a80db02ad04560ac86050c6e341c1c3818b00f601e45a380db080e19a435182d30869020e241806d00f2020c5a9410f86e61dba041c18501b60bec1c18407023205646e086010c0a16fc3088d0702ae054c1b28115044a020c042810e82cb1dac045c2bf0e3d001609582e505fe00144ad82a10be500163c685f70a8602ac00f82a90562047c24180050416084c0b2859500fa01dc03c818716222e7c5a58b3516e62d9417d80db03a200dc045418780fa01e415a8b4516a22cb41c182fb051a1cc439a84bd03fd05963a58753097a1d02002c48300aa01f403680790cce00145c98b971692061c1c182fb0b0100163338595000a1d04395875f059a2e82002c023002212b40028401066a075a002c0ab014201dc03c81c917422c5c5a98b59030e059400242ff8bee1c3c38c84bd0e010b9617282ff0f1b0a942f946a380f601e45a38b8f02b235e40ab466780ee2c5c0628b988b2b01ec5c642ff815a02ac15482dc85cb12b43d987bd05ca13bc3df84bd0f110b9603b807b094e0824105823d0de20b9417f84d708d72c345b0823b17050bfe58d8b9b04762dba172c07d00ee01ec58a85951715052e3cb87b300fa008c008878f066e0c841b18baa825701f403d807917662e245a7814b02561ecc23587bd09ae0b945dd856b17721e7c20c841b05fe1e5a244c2b517390a5e05680ab052d11ae03c8b4f00f62e245ce82b50ead0bfe3c78cab19510b9603e8bb30f66329c210878f19561e2418d8ba8825701ec5c48077055a0ac415482e5041608240958b95047a2d9c11986a285cb120c03c8b4f00f62e2405680ab002200845bb81d11aba17642f082ff16ce07d411882e485ff01ec5c481d100f22d3c03b8b13015a02ac11b82e5844e0bfa095c0ab003e0aa4158811f167201ec5c480a100ee12b41058209172a08f45b382330dd211ac5d4826b025607245ab414b81560284011801f0022328c65a878d029612cc15682b10552047c59c86af02562d5c0e48421066504ae00f8011024604ac5928667176d052e03c8b4f015a02ac03e801f00420ab415882a9023e081c3988b3916ee0a342448b9d1776)) (q (ReplayFast.packedGroup 6 0x1b440c343658a4a14a42524351896611645ee434b87220da21a1c34b068625bc4c6434b8fce1fb41f087ea86870fbc1f2896a868304e40e243378996008a199c54506020b8c1a441e383c635546b1431f89922c82186c1951819058e6318be502c62f6a134c2690ed90a0e52c84bf14ed06c6065825b0b9a06c208ec1d9023a081414140f1861a321407980f1132d0c3641887d101ee1fda185c2d1059f0b3c492419983322542183c5cb16850bfe268847a85f70b1c43e42f98a4a14ac18f42e587760ae4163887485c7110424c42cd8572268a023c4d3008d022e0bf808a813f08c404f413784da08fa068c13701a10ad62a48466855f058c63d42a58a8a321a14bc2d715c9036e14b80db06a60d2c5d6429799be333c1ab8bb4851b0c841f18c4284ab0bbc2bb42378b2e155a0b6c58d12ea05b44c984270a4105b60b682ad138105b612a816d136212fc6f085ae82db095411b816d0cf234ac146416d84aa05b414b898482db18842fe831906f20ebc06e816d133e107442a42978852148212ac25513520fb41f789c1055e1fca146c153137108362738537041909d61f38a0282bb066c0ae425588460c32128c4d304d508de46c82bb129508d613386b8844f03dc1d7418183060604345422581d20a0a106c5690a0d056627381588393034c0e442018572232a084cca1061503861ec80e107a5012602483b91a2204220ffc251040d07ee1b18b6b09b107d615c88fa83df09f433741a384aa15ac0d18d3f04aa068c6ad41d798aa303462c41d18a8610ec0e7c4f50ad9071e4b4832112d501a603481c701e603dc3f841c7905603c44c841c1870e0d0a02dcd570ae1015e02b805b038212fc25c8afa8383016c57f846900b62c020d3c1ef0ca5062e1368514830f0c84236417185aa36120b3c2b714b1040e0138017020505960b280f301ea215a0b2c8a701e226520a5c14b17da2fa41198bea82b312bc22c866482af138425b850682ab0aec4a2415383e20a4a0a5c14b195a08dc646414b847608d4644405780ae05c402c8ac8826b04f408f83c3079e2b72095c28d03f5047624d84a10a59046614682010b6619a2087c30717fd041624581fc81b7334c1a78bc081872074060c81312020fcc1f68826815f1f1c3e483e30fa102b650482b71b4d02ae15c89f881430fac1f88ad6813f020c15d82c1127502361e583c10a59022e06385a0811304742a683d681070afc16282b911cd020604487fb057e1f8a03ecc2f06e62f42036c0f513050046008824280d31f3445280f510a500b61cd8d250811008e2a0806c80430b0c15b8864803f297c15b8a14800b008c0108069003e001404186e6800b001425c807d00460084034801f095a2c8401682c10dd501f60108023000a153c3bd801f00d218e2016c78b0009007e0118683003d0086002807d097e00b437382c5000a008403e402d805a008a03ec70f00fa0afc3b1407d8e1e008c34182c50dd1008e03e8081011a008c3774081811a0014260808105761d02041c2c10ebd020600284c10dcd01f603e8005097e13043d8407d800a1e1c25d877e80d309a40414021897e1c0200fc01f0db60aec37b401f85720b1437040118022008400f402385761d4a002c0051b91007e13481f480130d8c58e8408800b001400880230042007c2918009014201a400880ab055a12b415881c900ee01e40bd801f0eca0f6a034c2b10a7e12b4034806d87ee157a034c2a9055a0024055801f023e02840e38011003e0414050806b00ee01e435a8b2717a2302c60c8e011ae90026256826b0011011e134850e8013108c36c82bd0ead001600280091b9100b613486ca80130ab400482a90562011c055801f023e028403b801100f2040c0e0802d00be01a4092812d187101a658f8c04801312b43b48009008f19c425682ad0156028413581c880130ab405580a10382004400f81030156002435a80470552047a023c3f700be011c0988b3e808f01dc03c802d8d4202141aa86ae8013004400f810300fa01dc03c8009010a2f3c01682c70d4d00b615683550ebe02b403b8021034e2f2c060802d055201a4241848b040e303a004c6c5055a0afc366400580120aa40028081010612b43de86f1008e1d5c111851500d9011e002808101061bc41078209008d01b603687b90f7a02bc056807b09f61efc270808b196102060368009015e02b403d8081054a09bc13387bd0f721d5c27d87bf0de2088c2708b9119620834045c48b19350206004800505521ef404082690de21d5c11182190b29020605680a100ee01ec5f1827480db002400284ad0dd9002600284ad001201b42f9846108f602b405086c304e901b600480ad00ee01ec01082070432027c2f9808b0426030c03680db021e08dc36e86e101021b8a087cb6709162d7a06dcb8909162dc2061c08b00f61d3c39987670f6a1bac11182cd1709027e002808d80ee01ec5f1400981160022042c675179901b6589848b1615011e03b807b08d6011c5848233161d011e11a823716c5002603e807700da01ec03c85f3008e002434e87390f7a1dac09a875702320b345a58b8516222e7c5c98b3504460894062838305f6061406d808d013e353c1b185c3010a054a040c119059a122c5b94009800a011c2f980ad004212b40048115040e1d9c39e81190916030c5b940098012) (q (ReplayFast.packedGroup 6 0xb4c1dd84ab02d90eee211831686db00245098a0d139224f450e80e50a720b1c43283bb08460db21ddc2010852282a005c4e300150e764b982c512150e462a2843f0ae107ee0b881fa801300240b3c2bd02cd0026004838f82e22192139c0a704a601ac10f41cf8a8a11040e74009884e00220d5c1ab1a6d03960728a1a828710f40a18ad90645050e139814284cb1f140ebc2a503ad050e132832316f5000e001814280f3000c03c4189800606221b9c00306e5098e0018262867f000c68d41d78006075a087c003021d0ce60018d08817b000c05e432b80063152191c00318b109fe001827e862b000c195415b8006056a067c003019d099600182648057000c01542f986422032116c02110f60b1c4a9405786422232004c05702e2107400441878a36061a02bc50100ae0024509822d14362834505841714220db414684b1142a13bc64c428d86420a3428b85190dfa11b2116c00908360a2c50d80e5141a0024505822d04f710fc6ed422d882e13ea100c793086507ee0b3886483a30aac06141a383a2068c47441d1857608020d1c2c5127905c615c86aa82cf0b1c49e414f8b8216ac07d406f80de286a072ca1309762862037c2b912f100260048057057a0ae40048429108d015e49e82c708522192006c4f51425002e2c18c5d0a11002600482ad0936322c00484d70016059c07282b714c1002e50780e5142d002602b80091516282c544800d14aa002c27782bb189e240a005c14f07362a345498a8f08b212c42998a9100de137c07e800b13b5053e13d896880df19342bf86570c92191c6e982210446078409b8902801b0adc505400980ae0cbc221839105f200242778def01fa0e3c0068a951556277c29a806f095a319c257406f851a2f24552400d89de00346f7842b09de0e6c0378ac706c60eec20484ad0c5e319c327848a80df0e6c19085f705ae37bc21584ef01fa01bc2568c67045a053c1b1845b081232bc316822311c609f429a864c829f319c15d890c80df000c2fb82d909de03f42a1806f0f0a279429a828d1562074413287a08013000c17c80090ef22a545558aa908b212c4299828d154a0a940eb8439037e108c22a889107fa10ec408400985f205c45508a9b096214cc004800d8576313c482400980062a7422d83630ee21ddc3ba82e909be13c419c8bd506d60c5419186570cb61864322861d0896124c24a81cd00120e7400681d70c120294139833f070e0ddc206814f111e19b427981a3197500260fd800882e30e6c0b88ac7158a116c1dd84ad089a137c24280fd18ce279c488827d091a3742226c45b06c600245ea842b0cae376c4f3827d0a7619321ddc45b07360c846f3806f0c9214bc2a3857f04fa279a0b8c171095a12c456083bb09be319c27643bb86c60c845ea86570c460aac06e83eb102d05c61cd83bb06422b0422c8533191e0a3413e8ab102e2279217ccaa715322afc1cd8abb06c6122455c84ef1bde03f4226842b13c61024316867b0efa12b463382f889130d8c1cd8abf08be14cc24484df01fa11344f1827d03de147c33c864f09ba088c4848551095a319a244c3630012136421586571bb6193413e89e28723110c0b3844300ae122424c83911bde10ac15b8a610cc212b4590448b9ba224421c8c321056e29945308a5f072212c452d872d06730d8c19c44898916110a226c44d0ce62ab2221c057142628345078a1b06420e6c50b8363088628542778def0a1e10ac06e8d1d0811110e25883bb8a8a01ba0fdc64d085609f46ed89dc81cb0d8c190839b01ca12b411583df01ba189430f864f0c522f5439b840880af140402b40e586420d8c33087370671015e02b8a0b057225a2005c27d0015015e02b8a0d152a2a7454f8a9915420d8c0728a9b0a860adc52b84bb08b60aec15e8905111e0eec26f81fa8777000c54f8a99154212ec54a8a9d06c61ddc2b680cd088611041c780bd18aa06ec0478ce7043a03520fdc3630b3e2a7a072ca9f0d7e3762037c363064201ba02bc0e509120cbc02b80e509ea0ae418383210a8605b41b1806f8cc201bc19c40e5942e284c5078a1914360d8c190839b09760ce438d84df0a1d015e02b84d50a4603941908cd681cb2a9c55d8abf157a2ae41cd836309c202c422f83bb03f60f7c22683eb0856053c556881501ca224a291ca171426283c50c8a1506c60c8427083388a1f19cc1b64501855a0a2a27dca13143627245088535051913d615c897089db0aec485449b8936282a26bc48b142512be15d890689370adc52a4499856e295a245c2b714b9122615c896c890f2a845d28abe88f719ac2834477887e0f5a235c5d5098210da001c0030d59119e224850700df10ac5974035806a01ba085c53905a6042a088c111031e0a4221dc3eb01e60da221ac34f18f90bc604a82448397072c178440188b212bc23643f5907e0b1c46d42f985762422126c24d05f10f6e272850685b70b6c60641d783ae3154066424b849608fa03cc07908ed0f3e15c88ec87972bdc2ee8ada8787197419a4281857229220c4c54d07b2183c2958188805b0d8c016418995860a020bfc10d02fe06240c68c608777117c2708008877314cc3c842fb8d820afc17d4397857a0ae442c414380f6050a1c8c4b10a661e9a1c1c5df1876128a07bc1650f9e03dc3fa43738ade0e5c2b843698642) (ReplayFast.packedGroup 6 0x113c28384490a16060c2748d4c85830b0415f87d2894f0cfc40d449d85861b7a24cc6d7110102ae055895684fb09e413e41ef88be07ba249c98d04022602245c9270572271a244cae315960d4454e4165945a29041008a2281ef03dc0b2882e84fb09f449d44858a6a1172236c2010eba295222ec75d00111026534868f14ad0fd634782fa87b70ae44fb42b38a9e0aca1e7c00915450f2e20482bf079625aa123c2e3048d0a361f1828c85c715141714115898a04521e5c68f0eba10a44be43138626117423643bd898e281a1dac3db0b0e142c227825f8306350a049c09304870914121825f045d0e6618e831b10410e3e1f383f310650db618e831b143d0d962a783ca867f0f9c1f9882e86670fb41f987fc865b0c54193c8cf0576250218ac2c5079d0b9e2fc82c70d910a764d283e3131d09c6346895e84c70ae415f8a00849714d429989ee834f02440d3423f871e09c20f4c24b043d005600a81e918bd050e2b5814281430b1c4df404b8142012a0e9c8df11f9059e13182bb0572231208dc11b0731027e05380a5015206ec173833e8107020c04f8c2b1191043e1f588a0805700ac213810f03a60a7419382c706d900ae0e9801f0a9e12b418a810f053a059c1b681f1058e0c9c0158267047e12d4242423f83a60d92021c043047d043e0e984c109720a744dd82b9021d0a7614e831480570bc40158244862b0c540d14327912a12d444b431583a612e40edc3470739074e0e9815303b5074e0e981a2860b0d8c1bb41db83a6076a102c85f13e5074e10281530982074c0f942db926e0ad615c89d8840b074c26084bf1486074c26084bf0409074e0e9829d895a1aea14cc2c511c9074e0e984c3077909261fa849d049109fe13f82bb057a0ae441c427f84fe231c163883a84ff0b24162884284c7249416288e0840b0ae44d9402d81ea00b20f5c54f097e059a0edc01f021b153c08641d3897e046c46a82bb0915046e15c82c511e5043e52484b9143100ae0488be6803f098c00f802b06d901061538402803f007c2568461040a222415a84928057007c002848900560e7c08d832d064e09fc6f58339076a0ff2015c01f091201042a380050236074c6c28439066616940ed81eb0056043c1d1829d1b35076e2d284ad062a0a641828d9a83a7046c00f848904c60a9c0e981f103b5074e2a78403003e12b416d8be7008a007c25681db0486091412f81d2864b11042b842db864a0c54152c3a507f9098e0208005095a0b6c15282630a29046e00f84ad090211e42948463000a00ac02085470236311416a81f10105122600f815305030a8404140418502122400f804106db126425a886885030a0426084b50912007c020836c893b0b141fa4281850212e424482b914310a0624482810912010400f449b858a246224cc9bb097225da1cec8d7057625221a3c2c5057223d20f9c1f304e7236c15d894c84930b2442b41f3858a23e20edc1db096a13041ce41db83e612e40ed41f3924626ea020c54d000a12b423082050f86365c15a834711120a9c015804109f900ae0f981eb005501061248a07008209ca249c005095a0a4c3d281f3005512362aa86790c4217c428e828687970fb41e54489803e09a400f83bd8a9e1dec1de863887fb153462340438086090218ac005095a12041928314877b12b468b436d857228521b2c2bf14bd0a7e1dd836c8507257c15c8a0081cb0b1c437404b906a0f8c414401f803e0eec150836c803f012c25f84b10542007a059c41d0af2329204dc2b71281022605983bc80970a84025848d056e122a025c2a700960afc04d83f107d60224244404b81ca0c7c15f804b054e026c1fe8531082e0a0c32c8089883e295c25f8a7280970ff415384ad0a9608142a7848900960d94253808908060f3414f82cb0ab610b420c82828113152c10280e5095a012c1b284a709260d1c5ef8527000a02241318512892b14c421689f08137202425f8804809712241538d270cee33dc2a784df01361dcc215828300961064201404b8742152c1eb82950095124e21583d118e5012e1d0849d0ec101060258040891b1b4c4ae448b927a12fc4a34489965629ea1feca67097e2a02072c2a107fa12ec25f854f14c60adc0724485857e298a21ec43d089b0afc225c2b71299110e15c8a3c887b281415c896288770b1c4db4307860e214415c886e88670ae4523440d871e220a1e3c2bf078d102632f898e87fb0ff411c89b287fb13042a784f501c90eee15f82b7128d0e664a382bb11a90db61b689fe84e309c4441438f85860b1c4ae436d85722572183c2bd058e251a11cc2b91485076e416890e83a32254163897282e30c843a3416780de04360b3838f084e108c14581d102e20a2c211836d060e0eec15582d314fe137c13e81db021a08e42158d270cee33dc33c840307fa10741cc82d318960aec6278906873314d4558845b09d607bc55783990a920f5a1fec2d3155a312c20e8aa6877705c4145842306da0c1c1fe8d5905962844693867719ee312c1dd43fd9422349c3408643034a367c1ddc41d141d0db6211828b02e200244f489c907760b2c15d88e30b52069457e8d270d02190c4f08d9f06d90eee00489e915fa27842ad842d06db10744ef43078012287415c897a82e307ec213806f00120db40b882b912f625c44bb8929060e))))) (q (q (q (ReplayFast.packedGroup 6 0xf3a048cca1061d00f601e815303a100f60aa842702aa0744102803d0a9e024423f852708c6373c0f7804107f902460aa81d1051e081401e854f12c2373c121809100820cc418085471b16258414a8188851f055421380690a9e08140aa877b007a00ac14780c30806155c33c867f0c42160c041841d10c610f405682c3062211fc0f7852708c60ff2161c5070606139c27180dd15e10a5e2a789fa851f0a9c01e4205884605520f7c47f08ca0ce4048824283a301a404141af856e25520b8c2c710cd05561768069854200f601e842700d102c614789b480d3055401e802b058606bc0b8841d05b6054c03482b9016227520d7c03d0042153c37c8171026e07bc3bd417182ce055601e8427067e00840d782c30a6a00ac0a98235188213e4110807f070e0a5c2a986790caa05540b8847f08ae07441dc84db09ba0d1c1b18af283a305b42f682b90d1228b41cd8a3282e3054c01583110cf218842fe8379040905560158535046a0e1c14b85530cf2054c0b881d1057205540b64387845e258443f437987720de41a3c67f0b0626d456a42058bda0de41e58aca83a3294c51a8495147906be01e842705860cfc01085350056154c33f86810b06190c620838703e60ae416288f1068e074447788ed11d6120c0d783e3040a074a1c3c021188200ac2a780f704e60d1c20481d30a860c5c2334347870e0ae4162834718de23da1c3c16d18de0e7219fc41d00790cf615d89428587108c01e4255857223ba102c8f1068e150c23341ef852e08ba0e8c2b911ed05564ca89a1129a26ec1cd81ee821f233415d893e81ef055446940b5858e0ae442e4055870e0152034c937125624d40b6810f125d01760da8254807b0bb4015854f04fe13e411a815304ce00f4677821f0556133c206810700ba030c20180b501ee30c202ec40d05da09fc27c803d04ce054c11a8cef043e133c155802b082e017407b833f040a154433c862100d20b1c16188a680d3265436789a080bb0bb413f823502a6103415582210a9e01a440c83b9067a0b1c02e81d0867b32544c8406984fe054c176823504420aac20684170056155c33c8621067a05b41dc806913221b3c4ce440d881a0bb413f84f9007a099c0a9823519de087c26782e4881b0bb413f8153046a107c155802b016b088405a8221067b0ae4163833d077221c205ac16d077210343f889a710a602d42ab440d92e60fb44d34409936a05b21fcc2c7113d0cfe253833f07d62a7a1c7c38f15460fac40f43bb87ce0372058c9cf13960eec05889d6821f117c1fc40af815e0fc408743f989c20d8c2cf40b5835202d20b2c02b02c902c61b180b087eb02dc17b43cb81ba2b3a17dc3a10d61081e17d848682d305a46038bd083ff380438840ab840e07fc05543c79b06067c2b843bb94ea27421d7c4c102190eb65ac843518f1015e447805711250be640782f910290d9605d869a86070c0c2d685b08677029c05484fe86072bb42ba8aea85fb0df412142fb85f62b8418c831d15a50bee18d831d15990b9e51f82bd11610b0e36788ac856722142a9428586360c74489427d84fa0f5a094c12904a5017602e83e907e622a2094c1290d7a2d62094c12502520a1203ec07d18510a16609834f182904a6096812917f20d3c5fd42838fb2246c1f487de84fb02e469d425398a2094c59e4255837e0c8a0e1c32f01b502de05380b70385094e1a78c52847f2be40d488c2845b138445d41338b7a04ca0c3c6d1080105c62ee8365153d05ae004897a80ab015417e858082af0ae40b640ab84a615ba010c02109160adc15f8924813727344e889d3051a272a043c92d12620a34495407b8742151423b407787c6113a010c0210d6500d60c382848043008401a842904c100d601a8429004100d6055833b12750086010809b0c71008601a853502ae00ac2a986790caa008403b809b05860afc17d8497082e21341b181531bb20b9a03bc269006b055c0158021006a108c04382fb0a6a154c33c864b192e0f1a008c07b00ee00441204157813600d401085350056021c17d8157081a08b41f385510cfe160c1348cf1136a11ac396848e82af021c29a802b02e1026e2118020806b107c010c09b006a055c24e83ed0041055e04d803509320fb411640ab8572104a04dc035084e026c2a783ac813700d42138836806b020c04d80350a6a02ac01582bf093a09541348496815708fc04dc09b006a0afc29a802b07e9026e04d84270899026e01a82bf084e33d433c864b0a6a00ac055809b0a6a08041dd409b8136260a055c427079500d604185350056154434086430cfe160c33c86210bfa02ac11884090566048417d822d0932055c0438319006a0eba0abc2fb045a0acc1fc841902a607c413482e70606055c672836314f100d6224844f06f205ac01a40ab8a6a00ac2a88677081202ac13e841d08da0e6c2bf845f02a60a0a236c67d12b100d60c180348157109c0554409810614d4159802b09621024206808704020bea204c1210a6a154434086430cf218842fe864b02c208c4204846d14f62974535844f08920c641bc8183006a163a258c427047f14d4015823e895f1494604824d0add11360f884cf034e2f9a1fac2b7089a09544a2409b8a6a04343ae809a84ab09542f5423f8aa219e4325822d07ea08fa204c40914e511e626384788957) (ReplayFast.packedGroup 6 0x11a400580110aae19e433f8583000e108c043853509260b0c17486810c8608c4045897d1bc605aa045c5fd0f26112461e850b0a0e113c381838b04bd001e08785570cf21e4c193400182860004003809f037101ae2ab86810c8619fc2c183b4800f027c0088143000201ac11882e90132001c15c8a26800f155c34086430cfe160c005816103a22bb43cc879b15be27ac224844f0a16141c2558279071604446a1400188d202d404d806b000e002c0b082e90462359c33c85fd0cfe160c3408643016a04d433b8cf70a6210bc00085f50c9611a4086831302e2141c2f5815504f20ae406f87430115055615c89ca800f359c33f8583081204d2000c449089e142c61e89b5085a10c4065825b1a6e179c00080070c2208a41b38376826b004409a89870572289209acd670cf202d434086430cfe18342fe864b08d204d205ac011028602d422180b10d2d02d60a180111ace19fc2c184091355026e1f6810c80d7074c0a18469021a359c34086430cfe183433c85fd0c9603dc0f7806b058a31aa035cd670d02190c33f860d0cf217f4325806b05762332008c09f016a004418f800b028617cc155854f08d20024061809b0a6a154433c864b031205546e981e10b12075a0aac54f0186154433c86210c96122418e82010d22209204dc46901360ae404340b588d2153c0058011028617cc15585610012030c20181811a72055426481670a6a154433c864b03120b141428de701690626325816d068e37844be415588d20cbc66c8cb3050a05541b6831d04462b2a0c0c26f04c902d6490835112290046008809f884e002a035c94503de24fa008c14300160aac2a7840308d20cbc05a81a7002209b4086809f0a2a01ac2648c4f01b6085c1ca85a3026d059610b818a816b0aac1378143016a11a4086854f0186359c0b3867902ca375426f87a103010596298846902ca0db43a341818c9637840ed84eb0911050e211800a816b062404c400b85da002c057c4bf08d20432005c143084a002a02bc39d015d002e02b8521001611a405a8385090a0e7202bc52108d2015c1bd853508ba02bc005c52104fe359c33f800b05ca09b41b1408b87da359c33b8cf70a6210bc34086430cfe18342c3844f0862158c065859d0b4e0a442e38609011607041af4057816a015a0a1c469028505fe18e83ba828706040bf814283030a3c0bfc02b02fe0b1c0c0817f057a00940f081b10aa619e43258471063605aa0d8c535124905fe015802503c206c405a853502fd06c601588410a6a00940f0817f82fe154a0c0c02503c2359c0bfc6790c9611c418d810c804b009417641719ace19fc2c187ac804b00f4012830682bb0ccc0044057924a0af442040258556009402b838907e20dd414a40578056015c01e80090aae148433c845b0c962f741478143857205c202bc057007a0c1a02bc05702ba0fb401e8143054604320a1c05702ba0fc41ba814282bb050c01283b08287015c0a183ed04b9050e012838880af00ac02b839d00ae02be42d82bd12a1015e01280af05720b1c1d3805710ce0b1c16282b91bca1a04321867719ee19fc2c186790bfa14c417482e5187a10bc227850b0d8e06046a14057804a02bc16383a71bca19dc67b805704de050c20c8331113502be14780af1bca19fc2c182db0cf102be6f2867719ee015c012826f028602bc4c041439bca1a04321867f0c1a19e42fe864b004a00f41508389026b07bc08640af88320cfa02bc2ab00ad02664d78999051a262a02bc2a10056026401282c7074e153c057803d0aae19e431081350f96228c44e858f0632015a09ac54f004a0b1c05785570cf20e9c09a83f9006a22aa09ac03d058e155c34086430cfe183433c85fd0c9604d444c81ef111d04d62ab8679046e378402b409980560ca4012803d0aa61a043218099134a0a743f788510352113a094cc950fb5039641188290632205202ec39905f100961508129004a00f402e80e5075e26ca094c05d007a07aa04cc09906f60804147405d883e01741558099070a0fac1ba4099852a0fac1bd405d883e00f418385570cf2188402e82c705720e14121886680bb0dec3108243051d0096015826f004a132413f8b5b055634c40f4402584de105c22382e9007a09fc1188683026e2d6c1558cef1a62087c04c841f0012041c1978c4f00ba050c60182f708aa009401481df05b2057409a803b0252094c5f983ad02fe06c204cc2ab04de313c26f820501320bdc165841f05c20e3a04cc24f036a06fc00180cf01320e5400983ce840b313c26f88850aa2081416583d4840b19e432582e1040a0e741e543d584de16a40df8015802a30221e7cbe107a90556234815481ef23c407b41dd83ba12ba152c02705490f2e4df898b06a225ea1dcc5450f290ece2838a4285870b0c4c340a38aae028c33f86810b06190c25585070892113c272818303550e7616382b910f10e1e15c8a2086f30ae451440358c9600d21bac2c70765039615c80e486c7313c26f846e868f1a3c64b896a867f25fc198c70b0ee50b6e325816d0d1e26d44bb42c393560a344ca42958f820af43f1428f90920af449f4189858a0622121c321111608020f7c35103dd081621d88b683df0fb4224831b0d1e10b41ba8dc106b9074614682010a6a27b20c4c91f122e0a3448e4035864200d20aac3210636)) (q (ReplayFast.packedGroup 6 0x1074183407b80f609ec64c839105b202cc20d80908167151420e8dcb0206079c12382fa81231514048834a80f709ec64c807b087e02cc20d803d1bea057417d41c7884a00f20d7c1c704de06ba0e8cab51af5071e2668514835f07b4041419f885a06c2021c0710565005600a8042833b06bc49f419b88ce01a2038c11f003e155c03882a1052d01c60388439084607420aac3ed035501c600f85571ace0a9c1c7405580e2015200cc071003104fe0388d60827b01c42f2411780e234da01aca0b006a283204dc1c70636026a086c19b033a0eda004c3fb0872002433941018562003a074c2cd146d001e074800681ff266c15c8a3081fb03d424640e9858a0952019c0330ba5039e09e819f01d22a5a03ac13d01cd01ce0f8827e80e301cc12c807080e70afc038c071027e094c12e80010e5e14d412d815480e301c40398717027e010407f40739882094a038c13f04b601c411b85530982043409f825b00e2154c26084b50e261bfc0a9810080e304fc08b825300e201d403985190a6a14c412786f3003e1c2439080fd1bb6137c21581f502d9093e09f853505721c9415c8253027e007c2988519022e01c403a80730eb21d143a880fd1bb6137c21581f595ce104208bc13f04a607d400081170e1a010420e827e822f04fc12981f50002093c09f8041022d07d612d813f03ea098c13d825284b719e431585fd00e201d435b825b084e107415c825e84c71c8415c875884bf1c14207870884bb0a84129425b885230f43a1424f85721d2209fc24f027e1bec12cc2b70de9094e39d82b90df5093e1568755055a0ae438e41d783ae01a20ffc00f05720202088c1ff0221009e08f824f07ee08ac212842709a20fdc11585450562132c013424f849e1094213802503e2047c127842700d60c1a127c4270131090e000830683930bd40e4411f8542109c1764103887e02cc63840e185720a1c19680f50101012e000804a804f024c6cc8017804e047c5fb8c1d002d024e08180e0804f0e7c1e9802707b1022600782b90125009e0748026802f005c5744027874a009c00980891b31047e1cf8cfd1b31040e081810706922fd41cf827c802f004c00b8ab7023d03860708106811314b4239808881c30e7c0704143828613da0eac4d30d75024e0ea80819006020404987fe846f007c2a940819006003c162808106ea02d43ea422f85721ffa112c00f05722002111c2d30acd06160c28c7e840b06e44e1411d89420472100c4590642323a020c1f1008200f20fac01f1acd07b626781ed008e302437241ef899e062a0ebc2b9036101a62c280f703de26b40fa8001134a075c0f8806883af07bc2c289ad03ea00040eb89a483eb0a842c241ef855a16120ebc04101ed06c60eb8a3f036206d64a282c710da06d44fe80b501ed077e2ae8c30836325140d881d7147e28e415081de83d303d41b441df928a00040d841d7855a27f40dac2bf128906c615f89fc82e305c42b288b282e312cc25b88b4801f075c3f7800f085207a2007c1df001e06c43fa400f801e05c40da87f6801f05c43fb82ad0fca1fa43f3800f058107ae268802283d31f0416480410fa506c60d881df83ae1fba0d8c1b104d21f4a0ebc09303ae1fda049c09300020202049c2a10101003e3f881d706e21fdc00780930fdd075e3f182b7055a1f920eac2ad010105c614a87e7098205c433f85830a0e137c0ea4171907a04a420f817083ab130401e850b03aa1f940b684e1136a1fc43fc85430ada03f421587e10a6a161c21187ec83ab09640f887d283a3376c17641c3900e1faa0e0c429012506e60e081b9007a07c413941c188520b920dfc2a100d506e64d981b9054210f20dcc001087906d623082ad0fca0bfc16041b185761f8a0d5c3791319069e1628282832710141b7409383e200f2020c1f1008212040f682fc808310a40c980410842069a020c429008213442e240418326119426881f102a610a421084251b9e024c0d3802100820a920d3c46504ce08d4600822f05560fd20c9c1f108fe064c1be82448327099c0a2c42905d9033e52582b9137900ee0678b5a8013107c2108455045600ec21183b7028a212c0e18008807700ec2a0802707460f5c09c81930536047a0cac14305b90626211827e830300ac17041718a9e109c18b4115878a045205ac26703e202d20b5c02b0f6d05760ea822482ab00ac2a940a7814e029416e4143832a065c1db4135956a0cec2bd84fe822330645ac8125187d024e19c84750125037e2168d210d9d02d6178803c815f088425140a3814616444a740a3856e0ae44b2409f8186100c103832f19a5026e18e897c81330e5c4a782c710ed022e04588dd0576253a045c2c503e9021e23d844880d70004010401184c609c2000c0af0001001e19e88d08003002c2148001000e002c155842308d20572003c00700020044005808708460ba40aa8387057209e42ab86770bea14d406f82c508d228943a18a2300d60022043c0070002004400585570cf219fc2c186770bea050c16286810c8617f41748161011614d413c80df0136021c15c8098810f11242858507089e30f404340998cf2192c23480991475026e32582b908d2293404cc68f0011022e162800b02c20ad415c87250e46274405189d6810f021c2554007813e001a043c38b022206aa003c0010ac2) (q (ReplayFast.packedGroup 6 0x32038c06900d7108c03b404d809a020c00ac1d5002901860848348809b0ab400a403b8c0e0cd2015c4d30029009e0ec80aa804b04242cc401f887e001a00ac08b0102007c21081ef002a01c40c5802504da144426f818b095a07bc00082210d3e002a00fc01504da07bc17482ab03fe100c061801f02c210a4038832f004e05dc0bc81731a62306a013c26d196e0034174823116b62fc410a8baf00c208a200fc2ab002a030c201806b020e30c200ac11f083e0aac00a82f3003e05945ad8d31031612b4264826d0a22137c11081ff03de0004005869f062200ac01385a28057106400a826d0a22025c0038427001a13c41ca83ad0f520134216809e803f059409b4015884e16a400a82ab016e007a012c217026d007e2d482ab02ca342c01d40158b5206cc0ff8197014a06942138419000e0034136802b0132007c0128573084a005200fc2bd003d00961f780a1057a0092050c42d021500ae02582c700550136213809880030004026409f800208fa04cc00105cd01ee000807a811f0004067408b8002028a040c001011501de000809880e7000404f40718002081a035c00101e101560008988809700044a740438002265a020c00114a100f60008a2e8057000443b40258002230a00fc00110c1002e0008157149d00060008043023e0006012804100d600040128041003e0afc15c800b055627fa012c0550512007c02582b90056074c01280b10079015600f828102cd007e00f805500160c1a02ac04104fe007e025801f00aa07040e9401f80aa0704196807100aa007c0dc816d00e60f9c00640739a4e19dc67b8531038205ac6d18257059606f40414071803e01c40dc40558096007c0dc800b131e26dc02a807180d20f8c693867f0b0600ac204406b80160a7a02ac04b003e002c4db81b9001605b4271816b0302095c16581bd05d6257200fc01f055600061508000803f012c0058055003e251a02ac00b056e25740e082bb119100960b682c511ed007e2a7877a8017007c213800b023e007e035801f00e219e4325802503c2374c15086b2804b0a8403886790c420034012800702fe15f2012c055083a009202ac1bf028900fe18c800c805b050401f402181b60032001c1710019000602180210002153c0068003025207c40d340038086012c01081e1000600042a7800d005a130402a8204805b010c01081e1000200b40f8832d009601cc2988535053101ce15c854f01fa020202ac9f303e2126c07e82c50fb900b60008021008607c41968001004207c4000854f000608142ab86790c42010c025800f001a05b402a84e309c226fc23084790622213c42d8423005901562a78205086e155a021c001084e01cc010403d800607ca010c001007a10a4010402d811e00b42ab8679065a1a04321867f0b06183431083a90a32074c07b81f30b0e01dc285835d148a10c40658054804300040e3800100560a4c01680030042010c33f85830606141c2a785bb04090086000800d000600b4149888500560f9c2a886790caa00842a780a1040a09241638235117a22e4460822111fd02860168293110a00ac1f385510cfe160c01082e9007a09fc1188421046a0884050816d058e22fc36a80a9115d02861f383830a0e138c050822c800700046208020800301ac14f824301aa038400082ab0d4a000c15c81b1092a0302074c42d0181038621182428007000c000843281ab0034000893304860354214898281ab0aac20e800f000e0fcc67a86790c42109c13a898e81831074003c007018211b2003c2ad000d030615f8692817b12dc00640b587de0032003c0b5000e1a4c4ac40b58d0e001e00380ff037e03a2054c5311ace19dc67b842f0d02190c1f685870bd6113c21880cb022d001e07480a9016a001a059c4bd001902be18e800c815302a415c8630815321ac1638942813706ac22980688053127c0a88029069102461ac800c80ff0d3c006406f86aa003201ac35b001b0a2c15681fb006a0034037806b00e219e4325802b00fe379c2148427013500d6006806f00d601c433c802b057210a4213803480ff1a640b6400d83f601bc0d181c1001901ee0a98235015e033a025c04b00f6070403f806b00060a7a03fc07f038201ea047c3e702a901fe03f80030852075c14f801f0afa0a340ce82bf07b501fe211804a80f7000c041404b80060bb2016c0210007000c020802d085209fa016c18904fe0aac2a28003007a00b416a842703c2310401580c10aae19e433f86810b06190c025819b0371012e2f8854f01c209e40b3402d800600f42a2857110e610ac15581a5084e00ac060873f00d20ae40da400380060b6460640038542000408d80b305420004048807b00fe00ac04781a5036e06ec02580cd0a8a15c42158003084e1cfc3d1802d06e6375a016c06915de2b4441a8af5005a06aa04ac5450649023e089807f81220a84059807f036e012c01581a5000201ec2ab86810c86023c08182b9089e01a2047c4270121012e213804a80ff0a84000809100f6371c04780a9017a01fc04a815d0056073c1dc824b09be154c33c867f0bfa160c06a82b9076505761918c4e8207274c4a38a3114561ffc29a865881ab266c0b68305130502f613382d704823544122408f812202f4195808f01aa08542c440b388460246150824280f710fc6ed800100f6) (ReplayFast.packedGroup 6 0x19404a4047835a072c6c84037806e13ac0b64043802e045a01bc2bf09d6139c26f8037008e020a009c03d0086052400980c900c5004e02180c9002500c665f8ba101223322009c017002600c4214832e8063010c0a48031032e0f1407280088063010c0a480df085203040b781770152010410c8215048a020a009c077008605240098001013203fc3a64013808603240094021801e0b0401040138086052408480df002e118408680bf040613f41e08345094a082408e83bd00260f0a010c2c50061002601080330011046608580a480db0174057803f00d90036057800c822f02bc039411581ea01ca089c15303a5032e065800e81d703ac2274023808a0ae40114053857e014a076c0af044d03ae05880af1b3a0bbc6ef40db9a66025a067c0ed01d614b2049cba11982033c662406f8126066401c4043817e031a004c0430011012e5ac80db1901010e025804280132eb466b806f199d0006004800080e301c4359410d835e0002085c10d0001042603889f4813f01c404f8000820b01c40a2401180e20042081c2510001040603881c281ff0454000409980e2026400040a780e2029a07ec071026903ee03882ec81e701c414f40f180e210f2041c0710105011e023800081d3315c000405b80e2016a056c0710159039603884f681c309ac00040df80e22ad206cc0710f01035e228800081a708ac00040d180e207e2065c3ff000103261fd8000818f157c00040c58ab2000205fc53f000102ae29e8000814301c4537408b80e229b2042c071108901f6038888280f301c4443406780e20b7a032c07105b9018e03881c480a701c4405405180e2257a027c07112c50116038895c807301c44b3403780e22a1201ac071150500ce2ae8000806301c43eb402f80e229f2014c071138d008e03889fe800b00041588005184a00bc61a8029041e08546108c1f039a34c45e880c50476008c68681050b3630dc6168483017a0e346b9807d03c500a60028029005f00040388017000a309415481df0422085c26584d1043a308460f8b2700a600c406480cf019600bc6168c2907020b8c1c983650d0a0cbc6198c27008a0dc40c785d717a1008e01b823b0bb2176c2e885e903ca02cc6b140058002086c1358001043630d4002820b1842084c60f81cd04320ac4019858b1aa6124461b8023072a00e45fe812b184e056c0888088806700cc0388001043630d4002820b1842084c60f81cd04322c9c15880bf018e30640508ab513ea025c03c8bfd184e302c0318d7080670004038820b1842084c60f81cd04322c9c018821b186a0ac40198065006a008c61483cd06022ff408880d3156a27d404b80790692309c6058483023100a6014803980460f3401a4029806a008c0008bfd0552309461a8b270192013c1e28c33031a014461082090052307c61b8505071604f411882330072308a028c071186a2c9c0488c290602005c0fb821f028a1722017c00103be032c0678c291a0a30b200ec001055200660498001003a037c06a808b184e3134080807100a2035c2238121024e04940918cc5174231d40a38215041e071427b8cbf192232740b081970322073400c8cc718ca17042168184803b01c406f80d50116111c00e813901a2003c0498c27174204c466283cd010a330200ec0e102c2037c06a808b088e03a40498561184e31d466381a107923314097800f02762e8402780c7005e0074632817d01b2039407d80ab0b560e0409f401d879233141e8801d1982019c66140e581b2053c15740e1800201c4045844706820ac4038807301aa022c070800e81bf000403880de81c3098442281a901e6306206fc56105520b7a06ac08b01aa02d406a8121020e03bc04580c101be01ca06ac1010001030e099844e814301c406980a0812f01c46c7408b811601a2049c07106162fba045c07100020aa40458093059e249a049c08b00e60b4400080710a820fec1358bc7099613444b1895f12ba023e05781588117000403882b1001e0aa42b083fb04d60874211810700e602dc6628bc118622f646c6812d19010216000855d1992030c0378cbf028e2e82040c071150e02cc540407f8562000203dc0b7016a06aa03bc2a9000101ce2be8071855a0002035c169010a030c0b18bd280b302bc0c3405589a20002006c00d1b3a182a025c09101862ed2021cce300fe2f12020c0930082010c04880d516a5010e668840718d101065e1809119a900f626580008017138c111819f14e1000603b842900020ae4005801700ee010c01e8055012e030201ec07105720006040808b00d6012c0268041001606c403b80590002189415581ff00e6005c01e40738e0e030202cc0170556054c03940018b06193c0478c6f00b201ec00040db819e31f200bc427002e01da049cc6d19da101c6734035964e30c401a8c3480472c9c61a806f1859005e15880930046132c00b4093856215041fb811f084e0cdc04940d5977a101c5e1401787ee10946cc802303d6150408f801680d70ab403540c5818a309202ec05d01c900361b0800c819f0d4c006406380c60032065c3570019030e1a6800c816f0fa400640b187c20032055c405088902a6202836a814b10140af4007882a001a051c3a1000d02864fa81d080f70ab403d409f8012050a014c395005102664fa819480bb11a402e40978c36)))) (q (q (ReplayFast.packedGroup 5 0x1c1448003004200a40d6806718ed00a600b82890051008600b8069000e0a240018021035a00a600c803880430084013c44b009d008600b800700f601a400180b3089e18f467b8021017a01444df801f0c8100860018021022626da010c01705120062003c00300ee24e400b8018800b03840018007000a007603b806e8017005c0394005802e048403b80030016036c00e8429020e001200ec017000e01a40908003000a1a5400e8c5b133200e44c581ad007e31e2005c017000e0484001800b000a1a54010801700d202d406181ad01aa00e2010c01700be10a462d8030803f1414023400b802e01a4090810700c630440d681a9010900263468050800f0afc0038077057200a2003c2bf000e048400180d9002e000c02b80050d2a10a400b80730006028462d803f01ae020466b4007802e01cc00385ef0c3e02dc00b82bf00e6198c0f082c70d9e1a4418880af0182120403e400781c203ec078807119ee002c060400380fe03ec00b80d3003e0f2403b80ab0006001c0048c49007610a40248be7042a07c40888020803f005c00180070012312403b80ab085234446c58d81078e164a004c01700020c340e4809f0026000c06980770156016c30383bf004e087c08285c8800f001c08580770156007c02d40078852005c08580031a220292001c0d30012027c6988007000600b40bd80fa805b005c055802d0132091c2dc4003802e001c00482151a62086404f842b003e000c0bd80ef048a0cb406983df0d9e188431f8449000203da001c00301a6000400f84410856002469883df01560234020806b06fe0c3c0c9406b802e041c002806d1566026a003c00301a6002403b80ab029a01d40038527048e0f74035808d81ae020a035c01701a6007c21583df00820e6c205862d0c460eac1d4806d015e10a43e54041802e085469885b50659001e08580ab0a5a033c05280a28007034c004820f042a34c410c80ab0a5614a423e80410952025404c8007011a007c04880cd013a000c0678118800708546988219013e01ac0bd80030296320a048c0d30a5614a4020808d0012026410c8d31042a01dc04a809f01a205ec13f408d81561d3407383dc800f14ac046801f0122001a046c0091a620dfc29480410132086410a820f015612a404a808d0009026600b80ab01c600b204ac1dd0479023610a852908fa09dc0468017062a03d4010408d802e01dc196816703e6076c087811b073614ec05e82008083002410a8d310432023411e80828013034c00482e307820f140488041061236fa020c041000d024603b80ab0216016a046c0d3048e02341e2824d0e99019603b80bb0172) (ReplayFast.packedGroup 4 0x12b40028001003203ca003c2bf0009000600b8073015e100432886270d2202bc20086510c4e03b4321801300020164224844f01f2001c0c18c170019004e03f8052801f00ac03f8005001602dc0588009001e014c000c07f00021432007c00b016e006403f808f045d002603f8224800b005401e8009002e004c0028561002a12b403f80770056003c03780b7041a2652009c083000a158403b806f002a08440198067193e085c64981cd043a2e8c01e80c5046205d42e78d5303fa00dc6668025012500160028069000202b2002c017002a00ac03f800f043a00f403b80c50026111c1a181ad003a0194030844b088e00cc00280a7012e012a00ec017088e0054015807f0686004c00c84ad136e26644e280af000d005604180150005004e041801700e601fc0078019008a004c03483e5009a000c02784ad007a02bc028800d1b3a016431f812d089d004e00c80450086004c25680e08033043402a80028027006402880bf007a031c009862502da18ec6f34019800200e40ac8015009d004e00b807307be03740608085109e032a003cd9d0c7e03aa002c0c5095a03342b884df0856021a001c07f0112005c00181150009000e001801d01c2005c00382890242000c034807b0042004c06d80fd004e005c00c8ccb1992007c01c402180d2)) (q (ReplayFast.packedGroup 2 0x1e2003c005000200ac00c8239002e0024000800f005612b40028459000e01cc0f4808a8013000401580088003003c0158033090600042b080370016003400b801900fe0cbc02e801b19b5003600980010032023c0064013802e002c03f81008017002c00c800f000a03d402c80f2801b10a41834001801e) (q (ReplayFast.packedGroup 1 0xf40008010800f00040038103000600f401a4007802e0cbc0118073015e013400b8073000600bc05880e880030054000802b000a001c15f82c70852) (ReplayFast.packedGroup 0 0x6400282bf01f610a400385030006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18530 : (runProg 6 (evenMask 217) (s18530,get4 s18530 0) p18530).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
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
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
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
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h23 h28 h30 h40 h64 h84 h90 h92 h93 h100 h104 h107 h110 h117 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u43 := (R u107 Z2189 107)
  have u46 := (R u110 Z2348 110)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have good : Claims4 f s18530 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4823 u93 93),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z943 u23 23),(R Z5516 u93 93),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z2280,Z7050,Z2280,Z2280⟩,Z3644⟩,⟨⟨Z261,Z4984,Z261,Z261⟩,⟨(R u121 Z1277 121),Z5642,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2612 u118 118) u122 122),(R (R Z7479 u40 40) u104 104),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,Z3863⟩,⟨⟨Z479,Z5246,Z479,Z479⟩,⟨(R u65 Z1689 65),Z5866,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2877 u117 117),(R (R Z4268 u90 90) u100 100)⟩,⟨⟨(R u7 Z713 7),(R Z5366 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1977,Z6817,Z1977,Z1977⟩,Z3328,(R Z4494 u100 100)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4849,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,(R Z5535 u93 93),Z1023,Z1023⟩,⟨(R u126 (R u110 Z2388 110) 126),(R (R Z7102 u40 40) u104 104),(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,Z3708⟩,⟨⟨(R u71 Z318 71),Z5014,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u92 (R u84 Z1425 84) 92),(R Z5670 u100 100),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨Z2659,(R (R Z7607 u40 40) u104 104),Z2659,Z2659⟩,Z3976⟩,⟨⟨Z546,(R Z5303 u117 117),Z546,Z546⟩,⟨Z1729,Z6735,Z1729,Z1729⟩,(R u121 Z2955 121),(R Z4311 u90 90)⟩,⟨⟨(R u71 Z749 71),(R Z5394 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z6851 u40 40) u104 104),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3385,Z4650⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4937 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5573 u93 93) u117 117),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u107 Z2444 107),Z7198,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3760⟩,⟨⟨(R u7 Z335 7),Z5055,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z5698 u100 100) u117 117),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2683,(R (R Z7777 u40 40) u104 104),Z2683,Z2683⟩,Z4046⟩,⟨⟨(R u92 Z586 92),(R (R Z5330 u90 90) u93 93),(R u92 Z586 92),(R u92 Z586 92)⟩,⟨Z1788,Z6761,Z1788,Z1788⟩,(R u121 (R u107 Z3047 107) 121),(R (R Z4376 u93 93) u100 100)⟩,⟨⟨Z805,(R (R Z5413 u90 90) u117 117),Z805,Z805⟩,⟨(R u107 Z2217 107),(R (R Z6874 u40 40) u104 104),(R u107 Z2217 107),(R u107 Z2217 107)⟩,Z3445,(R Z4735 u90 90)⟩⟩,⟨⟨⟨Z156,Z4964,Z156,Z156⟩,⟨Z1210,(R (R Z5594 u100 100) u117 117),Z1210,Z1210⟩,⟨(R u121 Z2535 121),Z7304,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3826⟩,⟨⟨(R u65 Z415 65),(R Z5208 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1602 u93 93),Z5777,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2826,(R (R Z7824 u40 40) u104 104),Z2826,Z2826⟩,(R Z4200 u93 93)⟩,⟨⟨Z652,(R (R Z5348 u90 90) u117 117),Z652,Z652⟩,⟨(R Z1844 u40 40),Z6794,(R Z1844 u40 40),(R Z1844 u40 40)⟩,Z3211,Z4430⟩,⟨⟨Z864,(R Z5447 u100 100),Z864,Z864⟩,⟨Z2253,Z6940,Z2253,Z2253⟩,Z3519,(R Z4784 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4832,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u92 (R u84 Z998 84) 92),(R Z5520 u93 93),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7061,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3651⟩,⟨⟨Z269,Z4989,Z269,Z269⟩,⟨Z1341,(R Z5653 u100 100),Z1341,Z1341⟩,⟨Z2620,Z7510,Z2620,Z2620⟩,Z3875⟩,⟨⟨(R Z490 u90 90),(R Z5252 u100 100),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u65 Z1698 65),Z6717,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2900 u54 54) u64 64),(R Z4283 u90 90)⟩,⟨⟨(R u7 Z720 7),(R Z5371 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u7 Z1996 7),Z6822,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3341,(R Z4508 u100 100)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4862,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1070 u93 93),(R Z5544 u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u126 (R u110 Z2394 110) 126),(R (R Z7147 u40 40) u104 104),(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,Z3733⟩,⟨⟨(R u71 Z322 71),Z5019,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u92 (R u84 Z1429 84) 92),(R Z5682 u100 100),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨Z2663,(R (R Z7623 u40 40) u104 104),Z2663,Z2663⟩,(R Z3996 u93 93)⟩,⟨⟨Z551,(R (R Z5315 u90 90) u100 100),Z551,Z551⟩,⟨Z1755,Z6745,Z1755,Z1755⟩,(R u121 Z2962 121),Z4318⟩,⟨⟨Z771,(R (R Z5399 u90 90) u117 117),Z771,Z771⟩,⟨(R (R Z2157 u46 46) u58 58),Z6856,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3413,Z4666⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4941 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1165 71),(R Z5578 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R Z7222 u40 40) u104 104),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3775⟩,⟨⟨(R u7 Z340 7),(R Z5195 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5705 u100 100),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u84 Z2699 84),(R (R Z7789 u40 40) u104 104),(R u84 Z2699 84),(R u84 Z2699 84)⟩,(R Z4067 u93 93)⟩,⟨⟨(R u92 Z591 92),(R (R Z5335 u90 90) u93 93),(R u92 Z591 92),(R u92 Z591 92)⟩,⟨(R Z1814 u100 100),Z6768,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u121 (R u107 Z3058 107) 121),(R Z4399 u93 93)⟩,⟨⟨Z809,(R (R Z5419 u93 93) u100 100),Z809,Z809⟩,⟨(R u107 Z2222 107),Z6879,(R u107 Z2222 107),(R u107 Z2222 107)⟩,Z3470,Z4744⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4969 u93 93),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1221 84),Z5598,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2560,(R (R Z7372 u40 40) u104 104),Z2560,Z2560⟩,Z3830⟩,⟨⟨(R u65 Z427 65),(R (R Z5223 u93 93) u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1606,(R Z5783 u117 117),Z1606,Z1606⟩,⟨Z2833,(R (R Z7844 u40 40) u104 104),Z2833,Z2833⟩,Z4232⟩,⟨⟨Z663,(R (R Z5352 u90 90) u100 100),Z663,Z663⟩,⟨(R Z1920 u117 117),Z6800,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R (R Z3234 u61 61) u64 64),Z4462⟩,⟨⟨(R u84 Z891 84),(R Z5453 u100 100),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z2257,Z6957,Z2257,Z2257⟩,Z3547,(R Z4788 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4841 u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u92 (R u84 Z1005 84) 92),(R (R Z5525 u93 93) u100 100),(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨(R Z2321 u61 61),Z7073,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3663⟩,⟨⟨Z290,(R Z4994 u100 100),Z290,Z290⟩,⟨(R Z1364 u28 28),(R (R Z5659 u100 100) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2633,(R (R Z7534 u40 40) u104 104),Z2633,Z2633⟩,Z3885⟩,⟨⟨Z499,(R Z5256 u100 100),Z499,Z499⟩,⟨Z1712,Z6722,Z1712,Z1712⟩,(R (R (R Z2928 u104 104) u118 118) u128 128),(R Z4294 u90 90)⟩,⟨⟨(R u71 Z733 71),(R Z5377 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u71 Z2019 71),Z6828,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3357,Z4562⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4866,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1076,(R Z5560 u93 93),Z1076,Z1076⟩,⟨Z2411,(R (R Z7163 u40 40) u104 104),Z2411,Z2411⟩,Z3739⟩,⟨⟨(R u71 Z327 71),Z5040,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u92 (R u84 Z1440 84) 92),(R (R Z5689 u100 100) u117 117),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨Z2668,Z7672,Z2668,Z2668⟩,Z4006⟩,⟨⟨Z561,(R Z5320 u90 90),Z561,Z561⟩,⟨(R Z1760 u100 100),Z6751,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u57 Z3019 57),Z4348⟩,⟨⟨Z783,(R (R Z5404 u90 90) u117 117),Z783,Z783⟩,⟨Z2164,Z6862,Z2164,Z2164⟩,Z3425,Z4684⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4946 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1172 71),(R Z5584 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2487,(R (R Z7267 u40 40) u104 104),Z2487,Z2487⟩,Z3782⟩,⟨⟨(R u71 Z365 71),(R Z5200 u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1560,Z5732,Z1560,Z1560⟩,⟨(R u84 Z2707 84),(R (R Z7803 u40 40) u104 104),(R u84 Z2707 84),(R u84 Z2707 84)⟩,Z4094⟩,⟨⟨Z620,(R (R Z5339 u90 90) u93 93),Z620,Z620⟩,⟨Z1826,Z6773,Z1826,Z1826⟩,(R (R Z3092 u58 58) u64 64),(R (R Z4407 u93 93) u117 117)⟩,⟨⟨(R u1 Z823 1),(R Z5424 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u107 Z2233 107),(R (R Z6896 u40 40) u104 104),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3489,Z4749⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4974 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1227 84),Z5610,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R Z2586 u54 54) u58 58),(R (R Z7418 u40 40) u104 104),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3837⟩,⟨⟨Z452,(R Z5228 u93 93),Z452,Z452⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5828 u117 117),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,Z2859,Z4248⟩,⟨⟨Z683,(R (R Z5357 u90 90) u100 100),Z683,Z683⟩,⟨Z1924,Z6806,Z1924,Z1924⟩,(R (R Z3260 u125 125) u128 128),(R Z4473 u100 100)⟩,⟨⟨(R u84 Z903 84),Z5502,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z2261,Z7012,Z2261,Z2261⟩,Z3564,(R Z4794 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4845 u100 100) u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u92 (R u84 Z1013 84) 92),(R (R Z5529 u93 93) u100 100),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨(R u126 (R u110 Z2380 110) 126),(R (R Z7077 u40 40) u104 104),(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,Z3672⟩,⟨⟨Z295,Z5002,Z295,Z295⟩,⟨(R u92 Z1373 92),(R Z5666 u100 100),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨Z2651,(R (R Z7557 u40 40) u104 104),Z2651,Z2651⟩,Z3947⟩,⟨⟨(R Z519 u43 43),Z5274,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1723,Z6728,Z1723,Z1723⟩,(R u57 Z2940 57),(R Z4304 u90 90)⟩,⟨⟨(R u71 Z742 71),(R Z5381 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z2083,(R (R Z6834 u40 40) u104 104),Z2083,Z2083⟩,Z3376,Z4585⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4921 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u30 Z1087 30),(R Z5566 u93 93),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u107 Z2433 107),Z7173,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3756⟩,⟨⟨(R u71 Z331 71),Z5048,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5693 u100 100),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2674,(R (R Z7713 u40 40) u104 104),Z2674,Z2674⟩,Z4026⟩,⟨⟨(R u92 Z578 92),(R Z5326 u90 90),(R u92 Z578 92),(R u92 Z578 92)⟩,⟨(R Z1764 u100 100),Z6757,(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u57 Z3031 57),Z4364⟩,⟨⟨Z797,(R (R Z5408 u90 90) u117 117),Z797,Z797⟩,⟨Z2177,Z6866,Z2177,Z2177⟩,Z3434,Z4704⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4950 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1197,(R Z5590 u100 100),Z1197,Z1197⟩,⟨(R u57 Z2509 57),(R (R Z7285 u40 40) u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3806⟩,⟨⟨(R u1 Z392 1),(R (R Z5204 u90 90) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1589,(R Z5770 u117 117),Z1589,Z1589⟩,⟨(R (R Z2740 u54 54) u61 61),Z7813,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4116⟩,⟨⟨(R Z646 u93 93),(R Z5344 u90 90),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1834,(R (R Z6788 u40 40) u104 104),Z1834,Z1834⟩,(R u92 Z3106 92),(R Z4419 u93 93)⟩,⟨⟨(R u65 Z851 65),(R Z5428 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u107 Z2239 107),Z6925,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3500,(R Z4772 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4978 u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 Z1239 57),Z5629,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2607 u118 118) u122 122),(R (R Z7463 u40 40) u104 104),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3859⟩,⟨⟨Z460,(R Z5232 u93 93),Z460,Z460⟩,⟨(R u1 Z1663 1),Z5852,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2873 u117 117),(R Z4262 u90 90)⟩,⟨⟨(R u110 Z696 110),(R (R Z5361 u90 90) u100 100),(R u110 Z696 110),(R u110 Z696 110)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z6812,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,Z3321,(R Z4484 u100 100)⟩,⟨⟨Z932,(R Z5511 u93 93),Z932,Z932⟩,⟨(R u107 Z2272 107),Z7045,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3613,(R Z4798 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4824 u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z950 84),(R (R Z5517 u93 93) u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z2294 u100 100),Z7051,(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3645⟩,⟨⟨Z262,Z4985,Z262,Z262⟩,⟨(R (R Z1282 u90 90) u93 93),Z5644,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2613,(R (R Z7481 u40 40) u104 104),Z2613,Z2613⟩,Z3864⟩,⟨⟨(R Z487 u90 90),(R Z5247 u100 100),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R u65 Z1692 65),Z6714,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2878,(R Z4273 u90 90)⟩,⟨⟨(R u7 Z714 7),(R Z5367 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u7 Z1990 7),Z6818,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3335,(R Z4496 u100 100)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4853,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1032,(R (R Z5538 u93 93) u117 117),Z1032,Z1032⟩,⟨(R u126 (R u110 Z2390 110) 126),(R (R Z7113 u40 40) u104 104),(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,Z3710⟩,⟨⟨(R u71 Z319 71),Z5015,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u92 Z1426 92),(R Z5671 u100 100),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨Z2660,Z7612,Z2660,Z2660⟩,Z3984⟩,⟨⟨Z547,Z5304,Z547,Z547⟩,⟨Z1731,Z6739,Z1731,Z1731⟩,(R u121 Z2956 121),(R Z4313 u93 93)⟩,⟨⟨(R u71 Z751 71),(R Z5395 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6852,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3386,Z4652⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4938 u90 90) u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5574 u93 93),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u107 Z2446 107),Z7199,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3762⟩,⟨⟨(R u7 Z336 7),Z5056,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5699 u100 100),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2693,(R (R Z7782 u40 40) u104 104),Z2693,Z2693⟩,(R Z4059 u90 90)⟩,⟨⟨(R u92 Z588 92),(R (R Z5332 u90 90) u93 93),(R u92 Z588 92),(R u92 Z588 92)⟩,⟨(R Z1791 u43 43),Z6764,(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u121 Z3055 121),(R Z4379 u93 93)⟩,⟨⟨Z806,(R Z5415 u90 90),Z806,Z806⟩,⟨(R u107 Z2219 107),(R (R Z6875 u40 40) u104 104),(R u107 Z2219 107),(R u107 Z2219 107)⟩,Z3446,(R Z4737 u93 93)⟩⟩,⟨⟨⟨Z159,(R Z4966 u93 93),Z159,Z159⟩,⟨(R u84 Z1215 84),(R Z5595 u100 100),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u121 Z2541 121),Z7305,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3827⟩,⟨⟨(R u65 Z421 65),(R Z5210 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1603 u93 93),(R Z5779 u117 117),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2827,(R (R Z7825 u40 40) u104 104),Z2827,Z2827⟩,Z4204⟩,⟨⟨Z653,(R Z5349 u90 90),Z653,Z653⟩,⟨Z1879,Z6795,Z1879,Z1879⟩,Z3231,Z4448⟩,⟨⟨(R Z885 u20 20),(R Z5448 u100 100),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z2254,(R (R Z6941 u40 40) u104 104),Z2254,Z2254⟩,Z3524,(R (R Z4785 u90 90) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4837,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u92 (R u84 Z1001 84) 92),(R (R Z5521 u93 93) u100 100),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z7063 u40 40) u104 104),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3653⟩,⟨⟨Z270,Z4990,Z270,Z270⟩,⟨Z1355,(R Z5655 u100 100),Z1355,Z1355⟩,⟨Z2623,Z7516,Z2623,Z2623⟩,Z3880⟩,⟨⟨(R Z492 u90 90),(R Z5253 u100 100),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R u65 Z1700 65),Z6718,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R (R Z2904 u40 40) u54 54) u64 64),(R Z4286 u90 90)⟩,⟨⟨(R u7 Z722 7),(R Z5372 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u7 Z1997 7),Z6823,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3351,Z4530⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4863,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1072 u117 117),(R Z5545 u93 93),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2401,Z7148,Z2401,Z2401⟩,Z3735⟩,⟨⟨(R u71 Z324 71),Z5020,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u92 (R u84 Z1437 84) 92),(R Z5685 u100 100),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨Z2664,(R (R Z7625 u40 40) u104 104),Z2664,Z2664⟩,Z3998⟩,⟨⟨Z553,(R Z5316 u90 90),Z553,Z553⟩,⟨Z1757,Z6746,Z1757,Z1757⟩,(R u121 Z2963 121),(R Z4324 u100 100)⟩,⟨⟨Z776,(R Z5400 u90 90),Z776,Z776⟩,⟨(R (R Z2159 u46 46) u58 58),Z6857,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3415,Z4668⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4942 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1167 71),(R Z5579 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z7243 u40 40) u104 104),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3776⟩,⟨⟨(R u7 Z342 7),(R (R Z5196 u90 90) u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1553,(R Z5713 u117 117),Z1553,Z1553⟩,⟨(R u84 Z2701 84),(R (R Z7790 u40 40) u104 104),(R u84 Z2701 84),(R u84 Z2701 84)⟩,(R Z4068 u93 93)⟩,⟨⟨Z594,(R (R (R Z5336 u90 90) u93 93) u117 117),Z594,Z594⟩,⟨Z1820,Z6770,Z1820,Z1820⟩,(R u121 Z3059 121),(R Z4400 u93 93)⟩,⟨⟨Z810,(R Z5420 u93 93),Z810,Z810⟩,⟨(R u107 Z2223 107),Z6886,(R u107 Z2223 107),(R u107 Z2223 107)⟩,Z3471,Z4745⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4971 u93 93),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1222,Z5602,Z1222,Z1222⟩,⟨Z2576,Z7373,Z2576,Z2576⟩,Z3831⟩,⟨⟨(R u65 Z430 65),(R Z5224 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u30 Z1608 30),(R Z5785 u117 117),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2836,(R (R Z7845 u40 40) u104 104),Z2836,Z2836⟩,Z4236⟩,⟨⟨(R u30 Z664 30),(R (R Z5353 u90 90) u100 100),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R Z1921 u117 117),(R (R Z6801 u40 40) u104 104),(R Z1921 u117 117),(R Z1921 u117 117)⟩,Z3257,Z4464⟩,⟨⟨(R u84 Z894 84),Z5472,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z2258,Z6980,Z2258,Z2258⟩,Z3548,(R Z4789 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4842 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u92 (R u84 Z1007 84) 92),(R (R Z5526 u93 93) u100 100),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨Z2336,Z7074,Z2336,Z2336⟩,Z3666⟩,⟨⟨Z292,(R Z4996 u100 100),Z292,Z292⟩,⟨(R Z1365 u28 28),(R Z5661 u100 100),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2634,Z7535,Z2634,Z2634⟩,Z3895⟩,⟨⟨Z514,Z5258,Z514,Z514⟩,⟨Z1715,Z6724,Z1715,Z1715⟩,(R (R Z2929 u104 104) u128 128),(R Z4295 u90 90)⟩,⟨⟨(R u71 Z736 71),(R (R Z5378 u90 90) u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u71 Z2021 71),Z6830,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3372,Z4570⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4867,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1077,(R (R Z5562 u93 93) u117 117),Z1077,Z1077⟩,⟨(R Z2423 u43 43),(R (R Z7164 u40 40) u104 104),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3752⟩,⟨⟨(R u71 Z328 71),Z5042,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u92 (R Z1443 u90 90) 92),(R Z5690 u100 100),(R u92 (R Z1443 u90 90) 92),(R u92 (R Z1443 u90 90) 92)⟩,⟨Z2669,Z7683,Z2669,Z2669⟩,Z4010⟩,⟨⟨(R Z572 u28 28),(R Z5321 u90 90),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R Z1761 u100 100),Z6752,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u57 Z3020 57),Z4352⟩,⟨⟨Z790,(R Z5405 u90 90),Z790,Z790⟩,⟨Z2166,Z6863,Z2166,Z2166⟩,Z3427,Z4688⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4947 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1174 71),(R Z5585 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u110 Z2493 110),(R (R Z7273 u40 40) u104 104),(R u110 Z2493 110),(R u110 Z2493 110)⟩,Z3787⟩,⟨⟨(R u71 Z368 71),(R Z5201 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1566,Z5741,Z1566,Z1566⟩,⟨(R u84 Z2710 84),(R (R Z7808 u40 40) u104 104),(R u84 Z2710 84),(R u84 Z2710 84)⟩,Z4102⟩,⟨⟨Z621,(R (R Z5340 u90 90) u100 100),Z621,Z621⟩,⟨Z1827,(R (R Z6774 u40 40) u104 104),Z1827,Z1827⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z4412 u93 93)⟩,⟨⟨(R u65 Z843 65),(R Z5425 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u107 Z2236 107),Z6899,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3491,(R Z4768 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4975 u93 93) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1228,Z5611,Z1228,Z1228⟩,⟨Z2589,(R (R Z7439 u40 40) u104 104),Z2589,Z2589⟩,Z3839⟩,⟨⟨Z453,(R Z5229 u93 93),Z453,Z453⟩,⟨(R u92 Z1638 92),Z5831,(R u92 Z1638 92),(R u92 Z1638 92)⟩,Z2860,(R Z4255 u90 90)⟩,⟨⟨(R u110 Z687 110),(R (R Z5358 u90 90) u100 100),(R u110 Z687 110),(R u110 Z687 110)⟩,⟨Z1931,Z6809,Z1931,Z1931⟩,(R (R Z3261 u125 125) u128 128),(R Z4474 u100 100)⟩,⟨⟨(R u84 Z906 84),Z5507,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z2262,(R (R Z7017 u40 40) u104 104),Z2262,Z2262⟩,Z3570,(R (R Z4795 u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4846 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u92 (R u84 Z1014 84) 92),(R (R Z5530 u93 93) u100 100),(R u92 (R u84 Z1014 84) 92),(R u92 (R u84 Z1014 84) 92)⟩,⟨(R u126 (R u110 Z2382 110) 126),Z7079,(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,Z3675⟩,⟨⟨Z296,Z5004,Z296,Z296⟩,⟨(R u92 Z1377 92),(R Z5667 u100 100),(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨Z2655,Z7577,Z2655,Z2655⟩,Z3955⟩,⟨⟨(R u107 Z535 107),Z5275,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1724,Z6730,Z1724,Z1724⟩,(R u57 Z2945 57),(R Z4306 u90 90)⟩,⟨⟨(R u71 Z745 71),(R Z5391 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u57 Z2089 57),Z6838,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3378,Z4587⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4923 u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1088,(R (R Z5568 u93 93) u117 117),Z1088,Z1088⟩,⟨Z2435,Z7179,Z2435,Z2435⟩,Z3757⟩,⟨⟨(R u71 Z332 71),Z5050,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z5694 u100 100) u117 117),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2677,Z7720,Z2677,Z2677⟩,Z4030⟩,⟨⟨(R u92 Z580 92),(R (R Z5327 u90 90) u93 93),(R u92 Z580 92),(R u92 Z580 92)⟩,⟨Z1768,Z6758,Z1768,Z1768⟩,(R u57 Z3033 57),(R Z4371 u93 93)⟩,⟨⟨Z798,(R Z5409 u90 90),Z798,Z798⟩,⟨(R u110 Z2180 110),Z6868,(R u110 Z2180 110),(R u110 Z2180 110)⟩,Z3437,Z4708⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4951 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1203 u20 20) u23 23),(R Z5591 u100 100),(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,⟨(R u57 Z2512 57),Z7290,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3808⟩,⟨⟨(R u1 Z398 1),(R Z5205 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1598,Z5771,Z1598,Z1598⟩,⟨(R (R Z2741 u54 54) u61 61),Z7814,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4192 u90 90)⟩,⟨⟨Z647,(R Z5345 u90 90),Z647,Z647⟩,⟨Z1838,Z6789,Z1838,Z1838⟩,(R u92 Z3107 92),(R Z4420 u93 93)⟩,⟨⟨(R u65 Z853 65),(R Z5443 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u107 Z2240 107),Z6930,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3501,Z4774⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4979 u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 Z1242 57),Z5632,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2608 u118 118) u122 122),Z7464,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3860⟩,⟨⟨Z461,(R Z5233 u93 93),Z461,Z461⟩,⟨(R u1 Z1672 1),Z5854,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2874 u117 117),(R Z4263 u90 90)⟩,⟨⟨(R Z699 u94 94),(R (R Z5362 u90 90) u100 100),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1957,(R (R Z6813 u40 40) u104 104),Z1957,Z1957⟩,Z3322,(R Z4486 u100 100)⟩,⟨⟨(R (R Z938 u20 20) u23 23),(R Z5513 u93 93),(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨(R u107 Z2274 107),Z7046,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3618,(R Z4813 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4826 u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z952 84),(R Z5518 u93 93),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2295,Z7053,Z2295,Z2295⟩,Z3647⟩,⟨⟨Z265,Z4986,Z265,Z265⟩,⟨(R u30 Z1305 30),(R Z5647 u117 117),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2618,Z7505,Z2618,Z2618⟩,Z3866⟩,⟨⟨Z488,(R Z5248 u100 100),Z488,Z488⟩,⟨(R u65 Z1694 65),Z6715,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2885,(R Z4275 u90 90)⟩,⟨⟨(R u7 Z716 7),(R (R Z5369 u90 90) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u7 Z1992 7),Z6820,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3337,(R (R Z4500 u100 100) u117 117)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4855 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1041,(R Z5539 u93 93),Z1041,Z1041⟩,⟨(R u126 (R u110 Z2391 110) 126),(R (R Z7123 u40 40) u104 104),(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,Z3712⟩,⟨⟨(R u71 Z320 71),Z5016,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u92 Z1427 92),(R Z5680 u100 100),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2661,(R (R Z7613 u40 40) u104 104),Z2661,Z2661⟩,(R Z3986 u90 90)⟩,⟨⟨Z548,(R (R Z5313 u90 90) u93 93),Z548,Z548⟩,⟨Z1744,Z6741,Z1744,Z1744⟩,(R u121 Z2957 121),(R Z4315 u93 93)⟩,⟨⟨Z758,(R Z5397 u90 90),Z758,Z758⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6853,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3388,Z4654⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4939 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5575 u93 93),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2451,Z7208,Z2451,Z2451⟩,Z3763⟩,⟨⟨(R u7 Z337 7),(R Z5193 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5700 u100 100),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2694,(R (R Z7787 u40 40) u104 104),Z2694,Z2694⟩,(R Z4060 u90 90)⟩,⟨⟨(R u92 Z589 92),(R (R Z5333 u90 90) u93 93),(R u92 Z589 92),(R u92 Z589 92)⟩,⟨(R u107 Z1805 107),Z6766,(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u121 (R u107 Z3056 107) 121),(R Z4391 u93 93)⟩,⟨⟨Z807,(R Z5416 u90 90),Z807,Z807⟩,⟨(R u107 Z2220 107),(R (R Z6876 u40 40) u104 104),(R u107 Z2220 107),(R u107 Z2220 107)⟩,Z3447,(R Z4739 u100 100)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4967 u93 93) u100 100),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1217,(R Z5596 u100 100),Z1217,Z1217⟩,⟨(R u121 Z2542 121),(R (R Z7365 u40 40) u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3828⟩,⟨⟨(R u65 Z422 65),Z5221,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1604,Z5780,Z1604,Z1604⟩,⟨Z2828,(R (R Z7833 u40 40) u104 104),Z2828,Z2828⟩,(R Z4207 u100 100)⟩,⟨⟨Z654,(R Z5350 u90 90),Z654,Z654⟩,⟨Z1893,Z6797,Z1893,Z1893⟩,(R (R Z3232 u61 61) u64 64),Z4450⟩,⟨⟨(R Z887 u20 20),(R (R Z5450 u100 100) u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2255,Z6944,Z2255,Z2255⟩,Z3545,(R Z4786 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4838 u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1002 84),(R (R Z5522 u93 93) u100 100),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7066,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3656⟩,⟨⟨Z271,(R Z4991 u100 100),Z271,Z271⟩,⟨Z1358,(R Z5657 u100 100),Z1358,Z1358⟩,⟨Z2629,Z7520,Z2629,Z2629⟩,Z3881⟩,⟨⟨Z493,(R (R Z5254 u100 100) u117 117),Z493,Z493⟩,⟨(R u65 Z1701 65),Z6719,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R (R Z2925 u104 104) u118 118) u128 128),(R Z4291 u90 90)⟩,⟨⟨(R u7 Z723 7),(R Z5375 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u71 Z2016 71),(R (R Z6824 u40 40) u104 104),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3352,Z4532⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4864 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5547 u93 93) u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2404,(R (R Z7153 u40 40) u104 104),Z2404,Z2404⟩,Z3737⟩,⟨⟨(R u71 Z325 71),Z5033,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u92 (R u84 Z1438 84) 92),(R Z5687 u100 100),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨Z2666,Z7641,Z2666,Z2666⟩,(R Z4002 u100 100)⟩,⟨⟨Z557,(R Z5317 u90 90),Z557,Z557⟩,⟨Z1758,Z6748,Z1758,Z1758⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4342⟩,⟨⟨Z777,(R Z5401 u90 90),Z777,Z777⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z6858 u40 40) u104 104),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3418,Z4670⟩⟩,⟨⟨⟨Z88,(R Z4944 u90 90),Z88,Z88⟩,⟨(R u71 Z1169 71),(R (R Z5581 u93 93) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2479 u40 40) u64 64),(R (R Z7260 u40 40) u104 104),(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,Z3778⟩,⟨⟨(R u71 Z361 71),(R Z5197 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1554,Z5715,Z1554,Z1554⟩,⟨Z2703,Z7793,Z2703,Z2703⟩,Z4072⟩,⟨⟨Z599,(R (R Z5337 u90 90) u93 93),Z599,Z599⟩,⟨Z1821,Z6771,Z1821,Z1821⟩,(R u121 (R u107 Z3060 107) 121),(R Z4403 u93 93)⟩,⟨⟨(R u1 Z814 1),(R Z5421 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u107 Z2224 107),Z6894,(R u107 Z2224 107),(R u107 Z2224 107)⟩,Z3472,Z4746⟩⟩,⟨⟨⟨Z194,(R Z4972 u93 93),Z194,Z194⟩,⟨Z1223,Z5605,Z1223,Z1223⟩,⟨(R (R Z2581 u54 54) u58 58),(R (R Z7390 u40 40) u104 104),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3833⟩,⟨⟨(R u65 Z431 65),(R Z5225 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1614,Z5787,Z1614,Z1614⟩,⟨(R Z2848 u23 23),(R (R Z7846 u40 40) u104 104),(R Z2848 u23 23),(R Z2848 u23 23)⟩,Z4243⟩,⟨⟨(R u30 Z669 30),(R (R Z5355 u90 90) u100 100),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R Z1922 u117 117),Z6803,(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R (R Z3258 u125 125) u128 128),(R Z4470 u100 100)⟩,⟨⟨Z897,Z5493,Z897,Z897⟩,⟨Z2259,Z6990,Z2259,Z2259⟩,Z3550,(R Z4792 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4843 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u92 (R u84 Z1010 84) 92),(R (R Z5527 u93 93) u100 100),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R Z2347 u125 125),Z7075,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3668⟩,⟨⟨Z293,(R Z4997 u100 100),Z293,Z293⟩,⟨(R u92 Z1370 92),(R Z5664 u100 100),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2635,(R (R Z7541 u40 40) u104 104),Z2635,Z2635⟩,Z3899⟩,⟨⟨(R Z515 u43 43),(R Z5264 u117 117),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1718,Z6725,Z1718,Z1718⟩,(R (R (R Z2930 u104 104) u118 118) u128 128),(R Z4296 u90 90)⟩,⟨⟨(R u71 Z739 71),(R Z5379 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u71 Z2022 71),Z6832,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3373,Z4582⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4883,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1079,(R Z5563 u93 93),Z1079,Z1079⟩,⟨(R Z2427 u43 43),(R (R Z7165 u40 40) u104 104),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3753⟩,⟨⟨(R u71 Z329 71),Z5044,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1461,(R Z5691 u100 100),Z1461,Z1461⟩,⟨Z2671,(R (R Z7707 u40 40) u104 104),Z2671,Z2671⟩,Z4012⟩,⟨⟨(R u92 Z575 92),(R Z5322 u90 90),(R u92 Z575 92),(R u92 Z575 92)⟩,⟨(R Z1762 u100 100),Z6755,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u57 Z3022 57),Z4360⟩,⟨⟨Z794,(R Z5406 u90 90),Z794,Z794⟩,⟨(R u110 Z2173 110),(R (R Z6864 u40 40) u104 104),(R u110 Z2173 110),(R u110 Z2173 110)⟩,Z3428,(R Z4696 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4948 u90 90) u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1175 71),(R Z5587 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2505 u104 104) u128 128),Z7275,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,Z3803⟩,⟨⟨(R Z386 u104 104),(R Z5202 u90 90),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1586,Z5746,Z1586,Z1586⟩,⟨(R Z2713 u100 100),(R (R Z7809 u40 40) u104 104),(R Z2713 u100 100),(R Z2713 u100 100)⟩,(R Z4105 u117 117)⟩,⟨⟨Z623,(R Z5341 u90 90),Z623,Z623⟩,⟨Z1828,Z6776,Z1828,Z1828⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z4415 u93 93)⟩,⟨⟨(R u65 Z845 65),(R Z5426 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u107 Z2237 107),(R (R Z6912 u40 40) u104 104),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3495,(R Z4770 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4976 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1232,Z5615,Z1232,Z1232⟩,⟨Z2590,(R (R Z7456 u40 40) u104 104),Z2590,Z2590⟩,Z3854⟩,⟨⟨Z456,(R Z5230 u93 93),Z456,Z456⟩,⟨(R u92 Z1649 92),(R Z5839 u117 117),(R u92 Z1649 92),(R u92 Z1649 92)⟩,Z2868,(R (R Z4259 u90 90) u93 93)⟩,⟨⟨Z689,(R (R (R Z5359 u90 90) u100 100) u117 117),Z689,Z689⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6810,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,Z3317,(R Z4475 u100 100)⟩,⟨⟨(R Z915 u90 90),(R (R Z5509 u93 93) u100 100),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u107 Z2269 107),(R (R Z7027 u40 40) u104 104),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3572,(R Z4796 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4847 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u92 (R u84 Z1016 84) 92),(R (R Z5531 u93 93) u100 100),(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨(R u126 (R u110 Z2384 110) 126),Z7080,(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,Z3677⟩,⟨⟨(R u7 Z310 7),Z5006,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1379,(R (R Z5668 u100 100) u117 117),Z1379,Z1379⟩,⟨Z2656,(R (R Z7600 u40 40) u104 104),Z2656,Z2656⟩,Z3966⟩,⟨⟨(R u107 Z538 107),Z5276,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1726,Z6731,Z1726,Z1726⟩,(R u57 Z2947 57),(R Z4307 u90 90)⟩,⟨⟨(R u71 Z746 71),(R Z5392 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u57 Z2102 57),Z6849,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3382,Z4628⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4924,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1123 u94 94),(R Z5569 u93 93),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2437,Z7185,Z2437,Z2437⟩,Z3758⟩,⟨⟨(R u71 Z333 71),(R Z5051 u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5695 u100 100),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2678,(R (R Z7723 u40 40) u104 104),Z2678,Z2678⟩,Z4038⟩,⟨⟨(R u92 Z582 92),(R (R (R Z5328 u90 90) u93 93) u100 100),(R u92 Z582 92),(R u92 Z582 92)⟩,⟨Z1771,(R (R Z6759 u40 40) u104 104),Z1771,Z1771⟩,(R u121 Z3045 121),(R Z4372 u93 93)⟩,⟨⟨Z800,(R Z5410 u90 90),Z800,Z800⟩,⟨(R Z2186 u122 122),(R (R Z6869 u40 40) u104 104),(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3439,(R Z4716 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4952 u93 93),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1205 u20 20) u23 23),(R Z5592 u100 100),(R (R Z1205 u20 20) u23 23),(R (R Z1205 u20 20) u23 23)⟩,⟨(R u57 Z2515 57),Z7299,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3823⟩,⟨⟨(R u1 Z401 1),(R Z5206 u90 90),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1600 u93 93),Z5772,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7822,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4196⟩,⟨⟨(R Z649 u93 93),(R Z5346 u90 90),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R Z1839 u40 40),Z6790,(R Z1839 u40 40),(R Z1839 u40 40)⟩,(R u92 Z3117 92),(R Z4422 u100 100)⟩,⟨⟨(R u65 Z854 65),(R Z5444 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u107 Z2241 107),Z6938,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3503,Z4781⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4980,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 Z1248 57),Z5635,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2610 u122 122),(R (R Z7469 u40 40) u104 104),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3861⟩,⟨⟨Z462,(R Z5234 u93 93),Z462,Z462⟩,⟨(R u1 Z1674 1),Z5855,(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R Z2875 u117 117),(R (R Z4266 u90 90) u100 100)⟩,⟨⟨(R u7 Z707 7),(R Z5363 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u110 Z1968 110),Z6814,(R u110 Z1968 110),(R u110 Z1968 110)⟩,Z3326,(R Z4490 u100 100)⟩,⟨⟨(R (R Z940 u20 20) u23 23),(R Z5514 u93 93),(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨(R u107 Z2275 107),(R (R Z7048 u40 40) u104 104),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3620,(R Z4819 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4828,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z969,(R Z5519 u93 93),Z969,Z969⟩,⟨Z2310,Z7060,Z2310,Z2310⟩,Z3649⟩,⟨⟨Z268,Z4988,Z268,Z268⟩,⟨(R (R Z1312 u28 28) u58 58),Z5651,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2619,Z7506,Z2619,Z2619⟩,Z3868⟩,⟨⟨(R Z489 u90 90),(R Z5250 u100 100),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨(R u65 Z1695 65),Z6716,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R (R Z2899 u40 40) u54 54) u64 64),(R Z4276 u90 90)⟩,⟨⟨(R u7 Z719 7),(R Z5370 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u7 Z1995 7),Z6821,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3339,(R Z4504 u100 100)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4861,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1044 u23 23),(R Z5541 u93 93),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u126 (R u110 Z2393 110) 126),(R (R Z7140 u40 40) u104 104),(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,Z3713⟩,⟨⟨(R u71 Z321 71),Z5018,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u92 (R u84 Z1428 84) 92),(R Z5681 u100 100),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨Z2662,Z7622,Z2662,Z2662⟩,(R Z3988 u90 90)⟩,⟨⟨Z550,(R Z5314 u90 90),Z550,Z550⟩,⟨Z1746,(R (R Z6743 u40 40) u104 104),Z1746,Z1746⟩,(R u121 Z2961 121),(R Z4316 u93 93)⟩,⟨⟨Z770,(R Z5398 u90 90),Z770,Z770⟩,⟨Z2136,Z6855,Z2136,Z2136⟩,Z3390,Z4662⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4940 u90 90) u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1163 71),(R Z5576 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2454,(R (R Z7210 u40 40) u104 104),Z2454,Z2454⟩,Z3764⟩,⟨⟨(R u7 Z339 7),(R (R Z5194 u90 90) u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z5703 u100 100) u117 117),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u84 Z2696 84),(R (R Z7788 u40 40) u104 104),(R u84 Z2696 84),(R u84 Z2696 84)⟩,(R Z4065 u93 93)⟩,⟨⟨Z590,(R (R Z5334 u90 90) u93 93),Z590,Z590⟩,⟨(R u107 Z1808 107),Z6767,(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u121 Z3057 121),(R Z4396 u93 93)⟩,⟨⟨Z808,(R Z5418 u93 93),Z808,Z808⟩,⟨(R u107 Z2221 107),(R (R Z6877 u40 40) u104 104),(R u107 Z2221 107),(R u107 Z2221 107)⟩,Z3469,Z4741⟩⟩,⟨⟨⟨Z163,(R Z4968 u93 93),Z163,Z163⟩,⟨(R u84 Z1219 84),(R Z5597 u100 100),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 Z2547 121),Z7367,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3829⟩,⟨⟨(R u65 Z424 65),(R Z5222 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1605 u93 93),Z5782,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2830,(R (R Z7835 u40 40) u104 104),Z2830,Z2830⟩,(R Z4208 u100 100)⟩,⟨⟨Z657,(R Z5351 u90 90),Z657,Z657⟩,⟨Z1897,Z6799,Z1897,Z1897⟩,(R (R Z3233 u61 61) u64 64),Z4452⟩,⟨⟨(R Z888 u20 20),(R Z5452 u100 100),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z2256,Z6953,Z2256,Z2256⟩,Z3546,(R (R Z4787 u90 90) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4839 u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u92 (R u84 Z1004 84) 92),(R (R Z5524 u93 93) u100 100),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7069,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3658⟩,⟨⟨Z287,(R Z4992 u100 100),Z287,Z287⟩,⟨Z1361,(R Z5658 u100 100),Z1361,Z1361⟩,⟨Z2632,Z7532,Z2632,Z2632⟩,Z3882⟩,⟨⟨Z496,(R Z5255 u100 100),Z496,Z496⟩,⟨(R u65 Z1704 65),Z6720,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2926 u118 118) u128 128),(R Z4292 u90 90)⟩,⟨⟨(R u7 Z725 7),(R Z5376 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u71 Z2018 71),Z6826,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3353,Z4548⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4865,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5549 u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2409,(R (R Z7158 u40 40) u104 104),Z2409,Z2409⟩,Z3738⟩,⟨⟨(R u71 Z326 71),(R Z5038 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u92 Z1439 92),(R Z5688 u100 100),(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨Z2667,Z7661,Z2667,Z2667⟩,(R Z4004 u100 100)⟩,⟨⟨Z559,(R Z5319 u90 90),Z559,Z559⟩,⟨(R Z1759 u100 100),Z6749,(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z3018,Z4347⟩,⟨⟨Z779,(R Z5402 u90 90),Z779,Z779⟩,⟨(R (R Z2162 u46 46) u58 58),Z6859,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3422,Z4676⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4945 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1171 71),(R (R Z5582 u93 93) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z7262,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3780⟩,⟨⟨(R u71 Z362 71),(R Z5198 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1557,(R Z5728 u117 117),Z1557,Z1557⟩,⟨(R u84 Z2705 84),(R (R Z7798 u40 40) u104 104),(R u84 Z2705 84),(R u84 Z2705 84)⟩,Z4084⟩,⟨⟨Z609,(R (R Z5338 u90 90) u93 93),Z609,Z609⟩,⟨Z1822,Z6772,Z1822,Z1822⟩,Z3071,(R Z4404 u93 93)⟩,⟨⟨(R u1 Z817 1),(R Z5423 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u107 Z2225 107),Z6895,(R u107 Z2225 107),(R u107 Z2225 107)⟩,Z3488,Z4748⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4973 u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1226 84),Z5607,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R Z2582 u54 54) u58 58),(R (R Z7406 u40 40) u104 104),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3835⟩,⟨⟨Z440,(R Z5227 u93 93),Z440,Z440⟩,⟨(R u30 Z1620 30),Z5817,(R u30 Z1620 30),(R u30 Z1620 30)⟩,Z2856,Z4244⟩,⟨⟨(R u110 Z682 110),(R (R Z5356 u90 90) u100 100),(R u110 Z682 110),(R u110 Z682 110)⟩,⟨(R Z1923 u117 117),Z6805,(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R (R Z3259 u125 125) u128 128),(R Z4472 u100 100)⟩,⟨⟨(R u84 Z902 84),Z5494,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z2260,(R (R Z7011 u40 40) u104 104),Z2260,Z2260⟩,Z3563,(R Z4793 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4844 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u92 (R u84 Z1011 84) 92),(R (R (R Z5528 u93 93) u100 100) u117 117),(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨(R u126 (R u110 Z2377 110) 126),Z7076,(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,Z3670⟩,⟨⟨Z294,(R Z4999 u100 100),Z294,Z294⟩,⟨(R u92 Z1372 92),(R Z5665 u100 100),(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨Z2645,(R (R Z7547 u40 40) u104 104),Z2645,Z2645⟩,Z3915⟩,⟨⟨(R Z518 u43 43),Z5267,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1720,(R (R Z6726 u40 40) u104 104),Z1720,Z1720⟩,(R u57 Z2939 57),(R Z4303 u90 90)⟩,⟨⟨(R u71 Z740 71),(R Z5380 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u71 Z2023 71),Z6833,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3375,Z4584⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4887,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1082,(R Z5564 u93 93),Z1082,Z1082⟩,⟨(R u107 Z2428 107),(R (R Z7166 u40 40) u104 104),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3754⟩,⟨⟨(R u71 Z330 71),Z5046,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5692 u100 100),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2672,Z7708,Z2672,Z2672⟩,Z4022⟩,⟨⟨Z577,(R Z5324 u90 90),Z577,Z577⟩,⟨Z1763,Z6756,Z1763,Z1763⟩,(R u57 Z3029 57),Z4362⟩,⟨⟨Z796,(R Z5407 u90 90),Z796,Z796⟩,⟨(R u110 Z2175 110),Z6865,(R u110 Z2175 110),(R u110 Z2175 110)⟩,Z3430,Z4702⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4949 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1182,(R Z5588 u100 100),Z1182,Z1182⟩,⟨Z2507,(R (R Z7283 u40 40) u104 104),Z2507,Z2507⟩,Z3805⟩,⟨⟨(R u1 Z389 1),(R Z5203 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1588,Z5768,Z1588,Z1588⟩,⟨Z2735,(R (R Z7810 u40 40) u104 104),Z2735,Z2735⟩,Z4114⟩,⟨⟨Z625,(R Z5342 u90 90),Z625,Z625⟩,⟨Z1833,Z6786,Z1833,Z1833⟩,(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z4416 u93 93)⟩,⟨⟨(R u65 Z849 65),(R (R Z5427 u93 93) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u107 Z2238 107),Z6924,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3498,Z4771⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4977 u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1235,Z5626,Z1235,Z1235⟩,⟨Z2602,Z7459,Z2602,Z2602⟩,Z3858⟩,⟨⟨Z459,(R (R Z5231 u93 93) u117 117),Z459,Z459⟩,⟨(R (R Z1656 u94 94) u128 128),Z5850,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,(R Z2872 u117 117),(R (R Z4260 u90 90) u93 93)⟩,⟨⟨(R u110 Z693 110),(R (R Z5360 u90 90) u100 100),(R u110 Z693 110),(R u110 Z693 110)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z6811,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,Z3319,(R Z4476 u100 100)⟩,⟨⟨Z917,(R Z5510 u93 93),Z917,Z917⟩,⟨(R u107 Z2271 107),Z7037,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3579,(R Z4797 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4848 u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1019 84),(R Z5532 u93 93),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u126 (R u110 Z2386 110) 126),(R (R Z7090 u40 40) u104 104),(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,Z3707⟩,⟨⟨(R (R u7 Z317 7) u23 23),Z5011,(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨Z1393,(R Z5669 u100 100),Z1393,Z1393⟩,⟨Z2658,Z7601,Z2658,Z2658⟩,Z3974⟩,⟨⟨Z540,Z5297,Z540,Z540⟩,⟨Z1728,Z6732,Z1728,Z1728⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4308 u90 90)⟩,⟨⟨(R u71 Z748 71),(R (R Z5393 u90 90) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6850,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3384,Z4644⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4934,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5570 u93 93),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u107 Z2439 107),(R (R Z7197 u40 40) u104 104),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3759⟩,⟨⟨Z334,(R Z5053 u117 117),Z334,Z334⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5696 u100 100),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2680,(R (R Z7771 u40 40) u104 104),Z2680,Z2680⟩,Z4042⟩,⟨⟨(R u92 Z584 92),(R (R Z5329 u90 90) u93 93),(R u92 Z584 92),(R u92 Z584 92)⟩,⟨(R Z1787 u43 43),Z6760,(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u121 Z3046 121),(R (R Z4374 u93 93) u100 100)⟩,⟨⟨Z804,(R Z5411 u90 90),Z804,Z804⟩,⟨(R u107 Z2216 107),Z6871,(R u107 Z2216 107),(R u107 Z2216 107)⟩,Z3443,Z4724⟩⟩,⟨⟨⟨Z141,Z4963,Z141,Z141⟩,⟨(R u84 Z1209 84),(R Z5593 u100 100),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u57 Z2518 57),Z7300,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3824⟩,⟨⟨(R u1 Z402 1),(R Z5207 u90 90),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1601 u93 93),Z5773,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2825,(R (R Z7823 u40 40) u104 104),Z2825,Z2825⟩,(R Z4199 u93 93)⟩,⟨⟨(R Z651 u93 93),(R Z5347 u90 90),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1843 u40 40),Z6793,(R Z1843 u40 40),(R Z1843 u40 40)⟩,(R (R Z3118 u122 122) u128 128),(R Z4424 u100 100)⟩,⟨⟨(R u65 Z856 65),(R Z5446 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2242,Z6939,Z2242,Z2242⟩,Z3505,Z4782⟩⟩,⟨⟨⟨Z247,Z4981,Z247,Z247⟩,⟨(R u121 Z1276 121),Z5636,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2611 u118 118) u122 122),(R (R Z7474 u40 40) u104 104),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3862⟩,⟨⟨Z465,Z5245,Z465,Z465⟩,⟨(R u1 Z1675 1),Z5860,(R u1 Z1675 1),(R u1 Z1675 1)⟩,Z2876,(R (R Z4267 u90 90) u100 100)⟩,⟨⟨(R u7 Z710 7),(R Z5365 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1973 u104 104) u118 118),Z6815,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,Z3327,(R Z4492 u100 100)⟩,⟨⟨(R (R Z942 u20 20) u23 23),(R Z5515 u93 93),(R (R Z942 u20 20) u23 23),(R (R Z942 u20 20) u23 23)⟩,⟨(R u107 Z2278 107),Z7049,(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3642,(R Z4820 u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18530 ok18530)
