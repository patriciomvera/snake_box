import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s33447 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 98965106786356) (lf 7453340371076686266388) (lf 155653)) (node (lf 88255274414891845003001860) (lf 1008892086894460956) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 44535388921869) (lf 1032292) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826438324327) (lf 1130525563267301412) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 92919001325701) (lf 119852807815179) (lf 91270471270436) (lf 92919001325701)) (node (lf 8633913990596238000266) (lf 963862685945610280) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 121510599237843) (lf 1053958868151468104) (lf 121510599237843) (lf 121510599237843)) (node (lf 2056413) (lf 5682227753418909384712) (lf 2056413) (lf 2056413))) (node (node (lf 10403111059) (lf 1080990363466727526) (lf 7969930278730879074340) (lf 10403111059)) (node (lf 12148162708) (lf 8634058105779951190060) (lf 12148162708) (lf 12148162708)) (node (lf 121510733439179) (lf 8634085150467459645526) (lf 121510733439179) (lf 121510733439179)) (node (lf 3506485) (lf 7231889363602151653384) (lf 3506485) (lf 3506485))) (node (node (lf 50031738707987) (lf 963853889852588056) (lf 7969930296323065118788) (lf 50031738707987)) (node (lf 116561924366530) (lf 12483067962) (lf 116561924366530) (lf 116561924366530)) (node (lf 1892455) (lf 1130494775330652172) (lf 1892455) (lf 1892455)) (node (lf 3473779) (lf 104463000387596) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1597575) (lf 1105992) (lf 7010456384819777716246) (lf 1597575)) (node (lf 1035920284480454790) (lf 774711501595705384) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 990904631520952460) (lf 8633995063081749282874) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7584210993) (lf 1130511270018580522) (lf 7584210993) (lf 7584210993))) (node (node (lf 24740152582149) (lf 1053954470104891403) (lf 118759067680816) (lf 24740152582149)) (node (lf 96768634470540) (lf 8855473075661373751336) (lf 96768634470540) (lf 96768634470540)) (node (lf 103367511432038939215151126) (lf 126450683117640) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3178761) (lf 6272568599774962565128) (lf 3178761) (lf 3178761))) (node (node (lf 86321931657349) (lf 756688306993168408) (lf 7453367402570055188518) (lf 86321931657349)) (node (lf 1414162721943142426) (lf 102266661453876) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101304989) (lf 1053962166686482522) (lf 15101304989) (lf 15101304989)) (node (lf 3211591) (lf 8560145008904202862600) (lf 3211591) (lf 3211591))) (node (node (lf 156132597514260) (lf 7895963154052764991516) (lf 8781623065464292442182) (lf 156132597514260)) (node (lf 1035945575395639430) (lf 13690830920) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9076870068535266394310) (lf 1130511268542185492) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 756688309341978648) (lf 7453250294686092181516) (lf 756688309341978648) (lf 756688309341978648)))) (node (node (node (lf 2483200005) (lf 15435874315) (lf 7453340372176197894166) (lf 2483200005)) (node (lf 7046832169) (lf 117659019165736) (lf 7046832169) (lf 7046832169)) (node (lf 62128917192777) (lf 1080966173606936634) (lf 62128917192777) (lf 62128917192777)) (node (lf 132506722107568) (lf 1130511271360757822) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 253969) (lf 981902375571374166) (lf 111063962566726) (lf 253969)) (node (lf 62126769446953) (lf 123156845821996) (lf 62126769446953) (lf 62126769446953)) (node (lf 9076798002144061472918) (lf 1053954470105088076) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3227927) (lf 91268592222216) (lf 3227927) (lf 3227927))) (node (node (lf 10256524826167014998022) (lf 105563317338136) (lf 8781695105466144456742) (lf 10256524826167014998022)) (node (lf 105565935583390) (lf 954862082686779444) (lf 105565935583390) (lf 105565935583390)) (node (lf 123710025162911) (lf 8855491120846208843872) (lf 123710025162911) (lf 123710025162911)) (node (lf 3473749) (lf 8560199052099731406856) (lf 3473749) (lf 3473749))) (node (node (lf 6375596059) (lf 8855247889082935050268) (lf 6375596059) (lf 6375596059)) (node (lf 57730333745221) (lf 128656551526476) (lf 57730333745221) (lf 57730333745221)) (node (lf 16175145129) (lf 16845586458) (lf 16175145129) (lf 16175145129)) (node (lf 83571944226840) (lf 7674737324360576057356) (lf 83571944226840) (lf 83571944226840)))) (node (node (node (lf 1122439) (lf 981886979388424203) (lf 107762474844186) (lf 1122439)) (node (lf 1044931881915957384) (lf 954855485617012776) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 6107619411) (lf 8855491103254022799424) (lf 6107619411) (lf 6107619411)) (node (lf 2023543) (lf 1130525565549002822) (lf 2023543) (lf 2023543))) (node (node (lf 5435957257) (lf 1053962168901124186) (lf 7305658340891777351716) (lf 5435957257)) (node (lf 1080969475564863632) (lf 7896125292435443646508) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 15101272279) (lf 1053958868151599188) (lf 15101272279) (lf 15101272279)) (node (lf 3260709) (lf 7674584199774221926408) (lf 3260709) (lf 3260709))) (node (node (lf 1677893641) (lf 981868287690866712) (lf 8191237178713918963774) (lf 1677893641)) (node (lf 14161584323) (lf 1053941275965554740) (lf 14161584323) (lf 14161584323)) (node (lf 123709958095064) (lf 1130493675550572552) (lf 123709958095064) (lf 123709958095064)) (node (lf 3440993) (lf 7453160222693544607756) (lf 3440993) (lf 3440993))) (node (node (lf 11476967587) (lf 864776897073512476) (lf 11476967587) (lf 11476967587)) (node (lf 99739700883462732043010058) (lf 131955757547606) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 925803) (lf 16845766704) (lf 925803) (lf 925803)) (node (lf 85768618082315) (lf 91269397528596) (lf 85768618082315) (lf 85768618082315))))) (node (node (node (node (lf 286739) (lf 954862082686615563) (lf 8191237155624174780436) (lf 286739)) (node (lf 99517145063557) (lf 85770363502620) (lf 99517145063557) (lf 99517145063557)) (node (lf 114912724082885) (lf 131957099724906) (lf 114912724082885) (lf 114912724082885)) (node (lf 110620845065368920025317422) (lf 1130500274633703462) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 756688309476966532) (lf 126452897726536) (lf 107763280150566) (lf 756688309476966532)) (node (lf 26941055131661) (lf 8634058103580927934504) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510599237781) (lf 1008923970718318664) (lf 121510599237781) (lf 121510599237781)) (node (lf 1720444884563640382) (lf 7453115184498247565320) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 14161240211) (lf 1080992562758418538) (lf 8191120071929467584550) (lf 14161240211)) (node (lf 4362510361) (lf 8855446056262632734764) (lf 4362510361) (lf 4362510361)) (node (lf 120410684874907) (lf 1080981565830103126) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277113) (lf 8781415865796572561416) (lf 3277113) (lf 3277113))) (node (node (lf 85232590957989897410068490) (lf 1008889886126374936) (lf 8560262135479863541828) (lf 85232590957989897410068490)) (node (lf 1630279) (lf 12483280954) (lf 1630279) (lf 1630279)) (node (lf 61029808136231) (lf 1130511268005314572) (lf 61029808136231) (lf 61029808136231)) (node (lf 3187075) (lf 114358605185036) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335443) (lf 13691347020) (lf 104463671476246) (lf 1335443)) (node (lf 2751782949) (lf 98967321215016) (lf 2751782949) (lf 2751782949)) (node (lf 6376005711) (lf 8265123232001670463546) (lf 6376005711) (lf 6376005711)) (node (lf 7584161873) (lf 1130522265135022122) (lf 7584161873) (lf 7584161873))) (node (node (lf 81000834017446539126980612) (lf 112158642372619) (lf 108864402407486) (lf 81000834017446539126980612)) (node (lf 3288719399) (lf 98967589650476) (lf 3288719399) (lf 3288719399)) (node (lf 119311441748119) (lf 1053968763756265544) (lf 119311441748119) (lf 119311441748119)) (node (lf 3178765) (lf 7674521149379438624776) (lf 3178765) (lf 3178765))) (node (node (lf 117108257235077) (lf 94568200896536) (lf 7674737338654227218470) (lf 117108257235077)) (node (lf 1126004372998078634) (lf 116560312827956) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 8265136760400524181660) (lf 8855473103149164445786) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3342663) (lf 7969876220142187741192) (lf 3342663) (lf 3342663))) (node (node (lf 86322065875085) (lf 756690507761254428) (lf 8191291228506517274698) (lf 86322065875085)) (node (lf 48933166964805) (lf 15033172040) (lf 48933166964805) (lf 48933166964805)) (node (lf 1908841) (lf 1130488178931875862) (lf 1908841) (lf 1908841)) (node (lf 10200743947) (lf 7674638245168773726220) (lf 10200743947) (lf 10200743947)))) (node (node (node (lf 11074084997) (lf 16107233392) (lf 7674728322658879438870) (lf 11074084997)) (node (lf 92919941079177) (lf 126455112319016) (lf 92919941079177) (lf 92919941079177)) (node (lf 101553901350691461298487312) (lf 8634031095177303195712) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1666396739890462770) (lf 1130522266477199422) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 81605370723245044590002182) (lf 117656804687958) (lf 127556637229126) (lf 81605370723245044590002182)) (node (lf 97318390276241) (lf 131952938975276) (lf 97318390276241) (lf 97318390276241)) (node (lf 48934106603593) (lf 8855491109851092566092) (lf 48934106603593) (lf 48934106603593)) (node (lf 3195163) (lf 111059801817096) (lf 3195163) (lf 3195163))) (node (node (lf 118208171548823) (lf 117657945423896) (lf 8191210149419573297200) (lf 118208171548823)) (node (lf 4362592305) (lf 918833286741590068) (lf 4362592305) (lf 4362592305)) (node (lf 123160269373598) (lf 1080990361923141732) (lf 123160269373598) (lf 123160269373598)) (node (lf 3424599) (lf 8560226073697495678984) (lf 3424599) (lf 3424599))) (node (node (lf 10671579287) (lf 116558702215196) (lf 10671579287) (lf 10671579287)) (node (lf 48933703852041) (lf 119860995244116) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449960491) (lf 1130500273828397082) (lf 7449960491) (lf 7449960491)) (node (lf 756690508633669660) (lf 8781541968785162420236) (lf 756690508633669660) (lf 756690508633669660)))) (node (node (node (lf 1122313) (lf 1035930178205564986) (lf 118757591285786) (lf 1122313)) (node (lf 58827831877675) (lf 1080956277062434856) (lf 58827831877675) (lf 58827831877675)) (node (lf 14295916691) (lf 963882476215304264) (lf 14295916691) (lf 14295916691)) (node (lf 2023655) (lf 1130522267282505802) (lf 2023655) (lf 2023655))) (node (node (lf 14026940557) (lf 123154362826848) (lf 8560036937906308562980) (lf 14026940557)) (node (lf 12550840499) (lf 8855355984270085161004) (lf 12550840499) (lf 12550840499)) (node (lf 123709622493337) (lf 8855473099850629562452) (lf 123709622493337) (lf 123709622493337)) (node (lf 3309863) (lf 8781388844198808289288) (lf 3309863) (lf 3309863))) (node (node (lf 119307280507029) (lf 1080947480969412632) (lf 8191246185913173721150) (lf 119307280507029)) (node (lf 15235342531) (lf 8855473082258443518004) (lf 15235342531) (lf 15235342531)) (node (lf 1859683) (lf 1130507969201946632) (lf 1859683) (lf 1859683)) (node (lf 3457381) (lf 84671790792716) (lf 3457381) (lf 3457381))) (node (node (lf 12013854883) (lf 1008892084880998428) (lf 12013854883) (lf 12013854883)) (node (lf 120410282221763) (lf 126458467762266) (lf 120410282221763) (lf 120410282221763)) (node (lf 925797) (lf 16845979722) (lf 925797) (lf 925797)) (node (lf 954855489039663144) (lf 108861583835156) (lf 954855489039663144) (lf 954855489039663144))))) (node (node (node (node (lf 1106053) (lf 98962757812235) (lf 8560181044298291658772) (lf 1106053)) (node (lf 810740302977712260) (lf 1053928083168247836) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 121509793849485) (lf 7527136375461634375738) (lf 121509793849485) (lf 121509793849485)) (node (lf 132507192090855) (lf 1130514568285077542) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 221195) (lf 954875276826345483) (lf 118758396592166) (lf 221195)) (node (lf 26941055082509) (lf 8634085125178692206632) (lf 26941055082509) (lf 26941055082509)) (node (lf 990910679573217428) (lf 1008926169741606984) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3195139) (lf 81372987424776) (lf 3195139) (lf 3195139))) (node (node (lf 46732801155093) (lf 702645109585575960) (lf 7969786164642314584102) (lf 46732801155093)) (node (lf 171528109326360) (lf 1080958476085919788) (lf 171528109326360) (lf 171528109326360)) (node (lf 9224362949183415074970) (lf 8855491115348650704982) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3506491) (lf 8560081958509419560968) (lf 3506491) (lf 3506491))) (node (node (lf 120409073901723) (lf 1053925882802765848) (lf 8191264204709729747014) (lf 120409073901723)) (node (lf 56630687899719) (lf 117660629778496) (lf 56630687899719) (lf 56630687899719)) (node (lf 128108608643239) (lf 1130531059214909452) (lf 128108608643239) (lf 128108608643239)) (node (lf 3383707) (lf 6272640659568023879692) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1089541) (lf 14630469643) (lf 114359276273686) (lf 1089541)) (node (lf 2751782921) (lf 810740298614734888) (lf 2751782921) (lf 2751782921)) (node (lf 7449731147) (lf 981886981804605498) (lf 7449731147) (lf 7449731147)) (node (lf 132507192074449) (lf 1130507971886301232) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 112711552835717) (lf 981901273039798283) (lf 122058542137406) (lf 112711552835717)) (node (lf 7449468971) (lf 8633886968994110799916) (lf 7449468971) (lf 7449468971)) (node (lf 119311441649815) (lf 128651317035080) (lf 119311441649815) (lf 119311441649815)) (node (lf 3162383) (lf 84671522357256) (lf 3162383) (lf 3162383))) (node (node (lf 117110136283269) (lf 774702705502683160) (lf 8191264187117543702566) (lf 117110136283269)) (node (lf 69823350956091) (lf 12080414772) (lf 69823350956091) (lf 69823350956091)) (node (lf 53332690001999) (lf 1080983765792981082) (lf 53332690001999) (lf 53332690001999)) (node (lf 3293515) (lf 7453376393276635529224) (lf 3293515) (lf 3293515))) (node (node (lf 86321998758028) (lf 8043555121041219354652) (lf 8560262142076933308496) (lf 86321998758028)) (node (lf 57729796874311) (lf 16107044936) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129454243913) (lf 1130500273559961622) (lf 62129454243913) (lf 62129454243913)) (node (lf 918817891967762443) (lf 7305793435686459179020) (lf 918817891967762443) (lf 918817891967762443)))) (node (node (node (lf 13221601413) (lf 1032203) (lf 7674755344256643710998) (lf 13221601413)) (node (lf 128104447402121) (lf 837761898123837480) (lf 128104447402121) (lf 128104447402121)) (node (lf 132505178579089) (lf 981890280339488832) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023603) (lf 1130512371275055172) (lf 2023603) (lf 2023603))) (node (node (lf 1302667) (lf 1080981567373705302) (lf 118761215164496) (lf 1302667)) (node (lf 132503030833297) (lf 8633913990591875072044) (lf 132503030833297) (lf 132503030833297)) (node (lf 48934106505241) (lf 963886875201421396) (lf 48934106505241) (lf 48934106505241)) (node (lf 3375389) (lf 127552476479496) (lf 3375389) (lf 3375389))) (node (node (lf 963857191877664902) (lf 126454038577176) (lf 7969930285327948841008) (lf 963857191877664902)) (node (lf 12953567408) (lf 8855392017465150701620) (lf 12953567408) (lf 12953567408)) (node (lf 53332690018385) (lf 131949851967588) (lf 53332690018385) (lf 53332690018385)) (node (lf 3391835) (lf 8560289124092278980616) (lf 3391835) (lf 3391835))) (node (node (lf 14966579351) (lf 126454307012636) (lf 14966579351) (lf 14966579351)) (node (lf 99135164195684672269221896) (lf 128657088397396) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 131407411962059) (lf 1130514567479771162) (lf 131407411962059) (lf 131407411962059)) (node (lf 85766739034123) (lf 8560226075896518934540) (lf 85766739034123) (lf 85766739034123)))) (node (node (node (lf 40134926082057) (lf 102263910547514) (lf 7453340374375221149722) (lf 40134926082057)) (node (lf 90068884532267570048622602) (lf 918826689671823400) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14698569923) (lf 1035940071326974024) (lf 14698569923) (lf 14698569923)) (node (lf 16510681304) (lf 1130525566220091472) (lf 16510681304) (lf 16510681304))) (node (node (lf 1204243) (lf 123153758814219) (lf 8191210142822503530532) (lf 1204243)) (node (lf 12550824083) (lf 8855392013067104190508) (lf 12550824083) (lf 12550824083)) (node (lf 1794139) (lf 1080980467258097748) (lf 1794139) (lf 1794139)) (node (lf 3260715) (lf 7231871349203642138632) (lf 3260715) (lf 3260715))) (node (node (lf 118757524684948) (lf 8855355973274968883224) (lf 8191327250706466537534) (lf 118757524684948)) (node (lf 1613893) (lf 1080962875072053300) (lf 1613893) (lf 1613893)) (node (lf 15504007363) (lf 1130517864806744072) (lf 15504007363) (lf 15504007363)) (node (lf 3506539) (lf 7010456379322219577356) (lf 3506539) (lf 3506539))) (node (node (lf 8338730055520019054755) (lf 954848889621086236) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 981896882577490058) (lf 15033204832) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 827437) (lf 16846225512) (lf 827437) (lf 827437)) (node (lf 1035920282332479528) (lf 122055723565076) (lf 1035920282332479528) (lf 1035920282332479528))))) (node (node (node (node (lf 1597573) (lf 12483387450) (lf 8781587009179482718228) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 7527046293573482151976) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121509793800333) (lf 1008908577555415098) (lf 121509793800333) (lf 121509793800333)) (node (lf 16108085478) (lf 1130531060959739942) (lf 16108085478) (lf 16108085478))) (node (node (lf 1269899) (lf 981896878281670732) (lf 111062083518506) (lf 1269899)) (node (lf 95119232770189) (lf 1053934678895788072) (lf 95119232770189) (lf 95119232770189)) (node (lf 1761367) (lf 123152013983816) (lf 1761367) (lf 1761367)) (node (lf 3293443) (lf 7674512142180183867400) (lf 3293443) (lf 3293443))) (node (node (lf 99516071190675) (lf 6641584554839210524696) (lf 7305766428382346068006) (lf 99516071190675)) (node (lf 34638576050203) (lf 1035922480751755308) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832853197) (lf 8486511200076538052698) (lf 14832853197) (lf 14832853197)) (node (lf 3350935) (lf 7453340364479616499720) (lf 3350935) (lf 3350935))) (node (node (lf 8043618171440365453450) (lf 1080947481909264408) (lf 8560226107782356140102) (lf 8043618171440365453450)) (node (lf 98531217821735768159698950) (lf 126456722931776) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805324288199) (lf 1130494775867523092) (lf 135805324288199) (lf 135805324288199)) (node (lf 3506559) (lf 8560036924712169029644) (lf 3506559) (lf 3506559)))) (node (node (node (lf 4630585349) (lf 1106020) (lf 7453223278585886048278) (lf 4630585349)) (node (lf 26940786647049) (lf 105564391079976) (lf 26940786647049) (lf 26940786647049)) (node (lf 1712209) (lf 8855473085556978401338) (lf 1712209) (lf 1712209)) (node (lf 132507124957392) (lf 1130517867491098672) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 7527046280383705464964) (lf 1035944471588290644) (lf 118760409858116) (lf 7527046280383705464964)) (node (lf 1450033) (lf 112161729380396) (lf 1450033) (lf 1450033)) (node (lf 9076798002144061571270) (lf 8043744298613848326220) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3293455) (lf 7674539163777948139528) (lf 3293455) (lf 3293455))) (node (node (lf 7822230218758660702340) (lf 7527082313574408159256) (lf 8560226090190170095654) (lf 7822230218758660702340)) (node (lf 11732696719620923834398) (lf 12080627764) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 69825364451407) (lf 123153758847072) (lf 69825364451407) (lf 69825364451407)) (node (lf 3342673) (lf 8560181037701221892104) (lf 3342673) (lf 3342673))) (node (node (lf 120956816359564) (lf 98966515908636) (lf 8781695136252470034526) (lf 120956816359564)) (node (lf 57729259986953) (lf 119860458373196) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129453998121) (lf 1130514567211335702) (lf 62129453998121) (lf 62129453998121)) (node (lf 981868290710913048) (lf 8191237151226128269324) (lf 981868290710913048) (lf 981868290710913048)))) (node (node (node (lf 73735) (lf 918836587893719098) (lf 8781650060673777647638) (lf 73735)) (node (lf 128104984289417) (lf 7896071247040891846696) (lf 128104984289417) (lf 128104984289417)) (node (lf 131956429430928) (lf 1053947873035321408) (lf 131956429430928) (lf 131956429430928)) (node (lf 1859795) (lf 1130534361507938372) (lf 1859795) (lf 1859795))) (node (node (lf 1140957193) (lf 1035947770123173978) (lf 122060286967896) (lf 1140957193)) (node (lf 132504104607889) (lf 94564711465004) (lf 132504104607889) (lf 132504104607889)) (node (lf 53332287234073) (lf 981901275455766612) (lf 53332287234073) (lf 53332287234073)) (node (lf 3522845) (lf 6493992579054663139336) (lf 3522845) (lf 3522845))) (node (node (lf 1677910037) (lf 864774696171208728) (lf 8781695110963702595632) (lf 1677910037)) (node (lf 5033730115) (lf 8634058110177997701172) (lf 5033730115) (lf 5033730115)) (node (lf 123710025212121) (lf 1130480481410842632) (lf 123710025212121) (lf 123710025212121)) (node (lf 3277151) (lf 7453151215494289850380) (lf 3277151) (lf 3277151))) (node (node (lf 2617548835) (lf 7527109337371195686940) (lf 2617548835) (lf 2617548835)) (node (lf 50032947060803) (lf 123159664394326) (lf 50032947060803) (lf 50032947060803)) (node (lf 1126030764498763946) (lf 1130534358689366042) (lf 1126030764498763946) (lf 1126030764498763946)) (node (lf 954848888546885643) (lf 82473304375316) (lf 954848888546885643) (lf 954848888546885643)))) (node (node (node (lf 79791760605869319544422404) (lf 1008911876090232843) (lf 7969885237237047148570) (lf 79791760605869319544422404)) (node (lf 129205167022243) (lf 8486457129393218813992) (lf 129205167022243) (lf 129205167022243)) (node (lf 1531272257522515988) (lf 963886874261880904) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1900760) (lf 1130531064717836382) (lf 1900760) (lf 1900760))) (node (node (lf 10134659219) (lf 131950455947364) (lf 7453376408669798318116) (lf 10134659219)) (node (lf 3557072917) (lf 8855401020266358947884) (lf 3557072917) (lf 3557072917)) (node (lf 1558297154224209946) (lf 8855419057754612645974) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3244337) (lf 7969741112153366380552) (lf 3244337) (lf 3244337))) (node (node (lf 32437539397651) (lf 8855392002071987912728) (lf 8191246189211708604484) (lf 32437539397651)) (node (lf 55531042086981) (lf 116560715481146) (lf 55531042086981) (lf 55531042086981)) (node (lf 1053968771877191842) (lf 1130484879725854732) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3482023) (lf 8559982881516640485388) (lf 3482023) (lf 3482023))) (node (node (lf 55528894308389) (lf 8855401011470265925660) (lf 55528894308389) (lf 55528894308389)) (node (lf 1053962173196812426) (lf 15033417824) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 69826572574827) (lf 1130500274499485732) (lf 69826572574827) (lf 69826572574827)) (node (lf 954857688062918700) (lf 7305703368091958116372) (lf 954857688062918700) (lf 954857688062918700)))))) (node (node (node (node (node (lf 286725) (lf 98960878764043) (lf 7305793440084505690132) (lf 286725)) (node (lf 99517145063587) (lf 1035913683048103964) (lf 99517145063587) (lf 99517145063587)) (node (lf 42336231399437) (lf 128658296356966) (lf 42336231399437) (lf 42336231399437)) (node (lf 61030076833871) (lf 1130531060825522212) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 6198790635083801870468) (lf 123154362794056) (lf 111061680865316) (lf 6198790635083801870468)) (node (lf 1053944578863022218) (lf 8634040089182418419752) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 119311307530389) (lf 1080980466318344264) (lf 119311307530389) (lf 119311307530389)) (node (lf 2048220) (lf 76974940848136) (lf 2048220) (lf 2048220))) (node (node (lf 12013723795) (lf 126452897923174) (lf 8191291207615796346916) (lf 12013723795)) (node (lf 99517749035156) (lf 981879285223211052) (lf 99517749035156) (lf 99517749035156)) (node (lf 121510733373595) (lf 8855446079352376918102) (lf 121510733373595) (lf 121510733373595)) (node (lf 3522869) (lf 7305676339897124077576) (lf 3522869) (lf 3522869))) (node (node (lf 85231410240267290920763402) (lf 963853891597418520) (lf 8191291225207982391364) (lf 85231410240267290920763402)) (node (lf 112163408068740) (lf 126456320278586) (lf 112163408068740) (lf 112163408068740)) (node (lf 61029942616135) (lf 1130496974353940492) (lf 61029942616135) (lf 61029942616135)) (node (lf 3506547) (lf 107761535320076) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1204363) (lf 1138760) (lf 8191048005539336503318) (lf 1204363)) (node (lf 126455112851590) (lf 8486276985408123666472) (lf 126455112851590) (lf 126455112851590)) (node (lf 990906280989720716) (lf 954865384040333370) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 62129856913489) (lf 1130512369530224682) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 42334217805837) (lf 1080976069815566412) (lf 122057602613296) (lf 42334217805837)) (node (lf 95119165653132) (lf 1035920281728499752) (lf 95119165653132) (lf 95119165653132)) (node (lf 103367511405016791359471638) (lf 128649974808648) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3227913) (lf 7231799291609604079624) (lf 3227913) (lf 3227913))) (node (node (lf 99516339658901) (lf 8633832914803465977880) (lf 7674728331454972461094) (lf 99516339658901)) (node (lf 105015911276715) (lf 105565196386356) (lf 105015911276715) (lf 105015911276715)) (node (lf 14832804045) (lf 1080983764853358682) (lf 14832804045) (lf 14832804045)) (node (lf 3227975) (lf 7305793433487435923464) (lf 3227975) (lf 3227975))) (node (node (lf 156132597514252) (lf 8264898035527627112476) (lf 8560289158177139441734) (lf 156132597514252)) (node (lf 126458200121478) (lf 14227767368) (lf 126458200121478) (lf 126458200121478)) (node (lf 9076870068535266394278) (lf 1130512368053829652) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 774702707851493400) (lf 7674611223571009454092) (lf 774702707851493400) (lf 774702707851493400)))) (node (node (node (lf 4630814725) (lf 15436177510) (lf 8191210135125922136086) (lf 4630814725)) (node (lf 57727649128457) (lf 119858042454056) (lf 57727649128457) (lf 57727649128457)) (node (lf 53331750363153) (lf 1053947873035092032) (lf 53331750363153) (lf 53331750363153)) (node (lf 974899) (lf 1130512370872401982) (lf 974899) (lf 974899))) (node (node (lf 385041) (lf 981902372551442443) (lf 114362497499206) (lf 385041)) (node (lf 91882494582086001678942224) (lf 11543543852) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9076798001593970114710) (lf 1080976068271964236) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3277079) (lf 104462731952136) (lf 3277079) (lf 3277079))) (node (node (lf 84023517438318590189256710) (lf 10201137176) (lf 8560172049193664806954) (lf 84023517438318590189256710)) (node (lf 12886466718) (lf 98962757976116) (lf 12886466718) (lf 12886466718)) (node (lf 122610245099679) (lf 1053965466563592288) (lf 122610245099679) (lf 122610245099679)) (node (lf 3490133) (lf 8781559980984648679432) (lf 3490133) (lf 3490133))) (node (node (lf 4228112407) (lf 102265050841116) (lf 4228112407) (lf 4228112407)) (node (lf 48933166948361) (lf 131955086458956) (lf 48933166948361) (lf 48933166948361)) (node (lf 131957033582760) (lf 1130493676758532122) (lf 131957033582760) (lf 131957033582760)) (node (lf 1035911486239457304) (lf 7969885229540465754124) (lf 1035911486239457304) (lf 1035911486239457304)))) (node (node (node (lf 1237127) (lf 981886982677020730) (lf 108861986488346) (lf 1237127)) (node (lf 1044931881915941000) (lf 963862685005971496) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 14430150867) (lf 1053947874377547840) (lf 14430150867) (lf 14430150867)) (node (lf 8523800679) (lf 1130531063107223622) (lf 8523800679) (lf 8523800679))) (node (node (lf 5436219409) (lf 119855828156506) (lf 7453232293481722200100) (lf 5436219409)) (node (lf 1080969475564830864) (lf 918828888695078956) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 123709622509721) (lf 1080980466318475348) (lf 123709622509721) (lf 123709622509721)) (node (lf 3162407) (lf 7969732104954111623176) (lf 3162407) (lf 3162407))) (node (node (lf 5972893717) (lf 1008889885857742872) (lf 8560172060188781084734) (lf 5972893717)) (node (lf 15235326147) (lf 1080962874132430900) (lf 15235326147) (lf 15235326147)) (node (lf 123709958095056) (lf 1130494775062216712) (lf 123709958095056) (lf 123709958095056)) (node (lf 3490145) (lf 7674521151578461880332) (lf 3490145) (lf 3490145))) (node (node (lf 12013838499) (lf 8633941003393546321948) (lf 12013838499) (lf 12013838499)) (node (lf 99740291179273090748661770) (lf 14362329174) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 876645) (lf 16845881406) (lf 876645) (lf 876645)) (node (lf 85770362912779) (lf 96766955749396) (lf 85770362912779) (lf 85770362912779))))) (node (node (node (node (lf 548883) (lf 963869285364187188) (lf 8781532965983954173972) (lf 548883)) (node (lf 99517413499013) (lf 8634112140179386712092) (lf 99517413499013) (lf 99517413499013)) (node (lf 121510062301387) (lf 15704506474) (lf 121510062301387) (lf 121510062301387)) (node (lf 110621361578709332567638062) (lf 1130507971215212582) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 756688309946753158) (lf 131950455947336) (lf 108862791794726) (lf 756688309946753158)) (node (lf 3288703019) (lf 981877086199955496) (lf 3288703019) (lf 3288703019)) (node (lf 119311307415701) (lf 1035945568885194824) (lf 119311307415701) (lf 119311307415701)) (node (lf 1720444884563509310) (lf 7674476113383164837896) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1220629) (lf 6198808653873847435288) (lf 8560054953404329705510) (lf 1220629)) (node (lf 3557105689) (lf 1008900882987483180) (lf 3557105689) (lf 3557105689)) (node (lf 9224371956933029675210) (lf 117656200708182) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3309881) (lf 7231916385199915925512) (lf 3309881) (lf 3309881))) (node (node (lf 102815008792731) (lf 8855446045267516456984) (lf 8560289157077627813956) (lf 102815008792731)) (node (lf 47833655337027) (lf 12885491776) (lf 47833655337027) (lf 47833655337027)) (node (lf 108203214782563847118798918) (lf 1130512367516958732) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3219847) (lf 118756651761676) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597587) (lf 14228185172) (lf 107762206408726) (lf 1597587)) (node (lf 22542605918217) (lf 7527082322370501181480) (lf 22542605918217) (lf 22542605918217)) (node (lf 7449747535) (lf 8486484160886587736122) (lf 7449747535) (lf 7449747535)) (node (lf 7583965233) (lf 1130525563669954602) (lf 7583965233) (lf 7583965233))) (node (node (lf 112710479126669) (lf 112159515197516) (lf 111063425695806) (lf 112710479126669)) (node (lf 4228259887) (lf 7822230229749414133804) (lf 4228259887) (lf 4228259887)) (node (lf 122610110881991) (lf 1080990361923141704) (lf 122610110881991) (lf 122610110881991)) (node (lf 3195149) (lf 7969669054559328321544) (lf 3195149) (lf 3195149))) (node (node (lf 117110136316053) (lf 774702703623634968) (lf 7969885243834116915238) (lf 117110136316053)) (node (lf 1126004372998078618) (lf 117659824472116) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1826911) (lf 1035947769519194202) (lf 1826911) (lf 1826911)) (node (lf 3408201) (lf 8191237149027105013768) (lf 3408201) (lf 3408201))) (node (node (lf 121506572230805) (lf 6641602571436743295004) (lf 8560226109981379395658) (lf 121506572230805)) (node (lf 57729259987013) (lf 819272) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129454243941) (lf 16845553686) (lf 62129454243941) (lf 62129454243941)) (node (lf 10201686040) (lf 7305766414088694906892) (lf 10201686040) (lf 10201686040)))) (node (node (node (lf 13221568645) (lf 16107044875) (lf 7674737329858134196246) (lf 13221568645)) (node (lf 128104447402149) (lf 128654135607336) (lf 128104447402149) (lf 128104447402149)) (node (lf 101553901350691461298454544) (lf 8855401031261475225664) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2056439) (lf 1130525565012131902) (lf 2056439) (lf 2056439))) (node (node (lf 1187979) (lf 1035945571099918422) (lf 114362765934666) (lf 1187979)) (node (lf 132503030833321) (lf 11543756844) (lf 132503030833321) (lf 132503030833321)) (node (lf 48934106603545) (lf 1053954471447314508) (lf 48934106603545) (lf 48934106603545)) (node (lf 3244315) (lf 114358336749576) (lf 3244315) (lf 3244315))) (node (node (lf 711652314142883974) (lf 119856968712216) (lf 7305793455477668479024) (lf 711652314142883974)) (node (lf 12953567408) (lf 8486421107193269551156) (lf 12953567408) (lf 12953567408)) (node (lf 123160269340830) (lf 126452293746788) (lf 123160269340830) (lf 123160269340830)) (node (lf 3473751) (lf 8781587002582412951560) (lf 3473751) (lf 3473751))) (node (node (lf 12819095707) (lf 117658213859356) (lf 12819095707) (lf 12819095707)) (node (lf 57729796874249) (lf 123159530176596) (lf 57729796874249) (lf 57729796874249)) (node (lf 7181262891) (lf 1130507970409906202) (lf 7181262891) (lf 7181262891)) (node (lf 810733703893778460) (lf 7969903243938975268876) (lf 810733703893778460) (lf 810733703893778460)))) (node (node (node (lf 13745036271621) (lf 1053944576715079738) (lf 7453223280784909303834) (lf 13745036271621)) (node (lf 58827831894059) (lf 92367433039912) (lf 58827831894059) (lf 58827831894059)) (node (lf 14698602707) (lf 981896874993221704) (lf 14698602707) (lf 14698602707)) (node (lf 2023639) (lf 1130525565817438282) (lf 2023639) (lf 2023639))) (node (node (lf 11879456905) (lf 1035951068658057312) (lf 8781397866791225835556) (lf 11879456905)) (node (lf 12148170915) (lf 7896161321232462676012) (lf 12148170915) (lf 12148170915)) (node (lf 14564368537) (lf 1035944470984310868) (lf 14564368537) (lf 14564368537)) (node (lf 3162411) (lf 6272640657369000624136) (lf 3162411) (lf 3162411))) (node (node (lf 119307280507017) (lf 8265060162915189489688) (lf 8560181067388035842110) (lf 119307280507017)) (node (lf 14161633475) (lf 1035926878798266420) (lf 14161633475) (lf 14161633475)) (node (lf 6913040483) (lf 1130511267736879112) (lf 6913040483) (lf 6913040483)) (node (lf 3506533) (lf 6051225687487578062860) (lf 3506533) (lf 3506533))) (node (node (lf 15235080355) (lf 1035913683047874588) (lf 15235080355) (lf 15235080355)) (node (lf 129206375243971) (lf 128657491050586) (lf 129206375243971) (lf 129206375243971)) (node (lf 925773) (lf 16846028880) (lf 925773) (lf 925773)) (node (lf 963862688294420520) (lf 111060607123476) (lf 963862688294420520) (lf 963862688294420520))))) (node (node (node (node (lf 1138821) (lf 98964502642699) (lf 7969930269934786052116) (lf 1138821)) (node (lf 810742502000967812) (lf 1080949680932519964) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 121510062301381) (lf 8633941019886220738618) (lf 121510062301381) (lf 121510062301381)) (node (lf 131957436268774) (lf 1130517866820010022) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 352267) (lf 963882479503720524) (lf 127554489745446) (lf 352267)) (node (lf 3020201997) (lf 8855446054063609479208) (lf 3020201997) (lf 3020201997)) (node (lf 972894631594852500) (lf 119853479051336) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3227907) (lf 6051198663690790535176) (lf 3227907) (lf 3227907))) (node (node (lf 46732801187861) (lf 702645111464624152) (lf 8191147093527231856678) (lf 46732801187861)) (node (lf 171528109228056) (lf 94566456524844) (lf 171528109228056) (lf 171528109228056)) (node (lf 9224371956382669815962) (lf 1053959969005453398) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3522875) (lf 8781442887394336833544) (lf 3522875) (lf 3522875))) (node (node (lf 6862900449933387776138) (lf 1080947480969642008) (lf 8560199086184591867974) (lf 6862900449933387776138)) (node (lf 98530627489893313900199942) (lf 119859653066816) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135805726957799) (lf 1130534357749841932) (lf 135805726957799) (lf 135805726957799)) (node (lf 3408255) (lf 7305658327697637818380) (lf 3408255) (lf 3408255)))) (node (node (node (lf 872488965) (lf 14630871130) (lf 118757322850326) (lf 872488965)) (node (lf 7046766631) (lf 8855247895680004816936) (lf 7046766631) (lf 7046766631)) (node (lf 6375989319) (lf 1008908579568877626) (lf 6375989319) (lf 6375989319)) (node (lf 132507192074417) (lf 1130511270421233712) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 112711552966797) (lf 1008922873824018516) (lf 130854635290686) (lf 112711552966797)) (node (lf 4228243495) (lf 810742499382820908) (lf 4228243495) (lf 4228243495)) (node (lf 135804250415255) (lf 131949851967560) (lf 135804250415255) (lf 135804250415255)) (node (lf 3211535) (lf 6125012661583527231496) (lf 3211535) (lf 3211535))) (node (node (lf 6641530511650192507012) (lf 8855211858086892765208) (lf 8560199068592405823526) (lf 6641530511650192507012)) (node (lf 69823216705567) (lf 126455917625396) (lf 69823216705567) (lf 69823216705567)) (node (lf 69825498701911) (lf 1035951066443448416) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178833) (lf 7674737322161552801800) (lf 3178833) (lf 3178833))) (node (node (lf 120956816408724) (lf 774704904525938716) (lf 8560289163674697580624) (lf 120956816408724)) (node (lf 44535120453641) (lf 1032264) (lf 44535120453641) (lf 44535120453641)) (node (lf 57731273269289) (lf 1130507970141470742) (lf 57731273269289) (lf 57731273269289)) (node (lf 954846692946640920) (lf 7453367388276404027404) (lf 954846692946640920) (lf 954846692946640920)))) (node (node (node (lf 11074183301) (lf 1138814) (lf 7969930271034297679894) (lf 11074183301)) (node (lf 97318121808009) (lf 864783492264230952) (lf 97318121808009) (lf 97318121808009)) (node (lf 131956429430988) (lf 1008911876358930496) (lf 131956429430988) (lf 131956429430988)) (node (lf 2056419) (lf 1130517868833275972) (lf 2056419) (lf 2056419))) (node (node (lf 1302663) (lf 117656804900950) (lf 122059750096976) (lf 1302663)) (node (lf 106114751733905) (lf 837764097147093036) (lf 106114751733905) (lf 106114751733905)) (node (lf 53332287332425) (lf 8634040113371674230868) (lf 53332287332425) (lf 53332287332425)) (node (lf 3391773) (lf 130851011411976) (lf 3391773) (lf 3391773))) (node (node (lf 963857191810515078) (lf 128653061865496) (lf 8191291214212866113584) (lf 963857191810515078)) (node (lf 1581232) (lf 963869283015376948) (lf 1581232) (lf 1581232)) (node (lf 1585320401457315920) (lf 1053968765098475622) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3440987) (lf 8781650052977196253192) (lf 3440987) (lf 3440987))) (node (node (lf 14966841503) (lf 128653330300956) (lf 14966841503) (lf 14966841503)) (node (lf 99135754527523827993837576) (lf 131955623329876) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 131407411765419) (lf 1130517866014703642) (lf 131407411765419) (lf 131407411765419)) (node (lf 85771235688476) (lf 8191327223218675843084) (lf 85771235688476) (lf 85771235688476)))) (node (node (node (lf 79790579942186610048679940) (lf 918839882200645643) (lf 8191210137324945391642) (lf 79790579942186610048679940)) (node (lf 90068884532267569981440010) (lf 8855355982071061905448) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14698569875) (lf 1053954470104891464) (lf 14698569875) (lf 14698569875)) (node (lf 2015464) (lf 1130531063778312272) (lf 2015464) (lf 2015464))) (node (node (lf 1543675923) (lf 126452897726564) (lf 7305793448880598712356) (lf 1543675923)) (node (lf 1482805) (lf 954857687458938924) (lf 1482805) (lf 1482805)) (node (lf 52232909840411) (lf 981902373222563926) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309867) (lf 7305658325498614562824) (lf 3309867) (lf 3309867))) (node (node (lf 118757524684936) (lf 7896161310237346398232) (lf 8781650082664010203198) (lf 118757524684936)) (node (lf 46734412161093) (lf 105565599039546) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504007331) (lf 1130522262853320712) (lf 15504007331) (lf 15504007331)) (node (lf 3285391) (lf 7231817308207136849932) (lf 3285391) (lf 3285391))) (node (node (lf 1351717) (lf 8855392004271011168284) (lf 1351717) (lf 1351717)) (node (lf 1053954476615417994) (lf 126458870415456) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 630829) (lf 16846274670) (lf 630829) (lf 630829)) (node (lf 1080956278606266408) (lf 7231862348601457147924) (lf 1080956278606266408) (lf 1080956278606266408))))) (node (node (node (node (lf 1138823) (lf 12886007872) (lf 8191327227616722354196) (lf 1138823)) (node (lf 10847144907794660253702) (lf 7822194198753371848744) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 990906280989769924) (lf 1035930175722291258) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16040935654) (lf 1130534359494672422) (lf 16040935654) (lf 16040935654))) (node (node (lf 1400971) (lf 1008918473160097803) (lf 108863462883376) (lf 1400971)) (node (lf 97318390243469) (lf 1080956277062664232) (lf 97318390243469) (lf 97318390243469)) (node (lf 48934106488855) (lf 1035951066443415624) (lf 48934106488855) (lf 48934106488855)) (node (lf 3318163) (lf 7969660047360073564168) (lf 3318163) (lf 3318163))) (node (node (lf 117108257235091) (lf 92369177608216) (lf 8191210143922015158310) (lf 117108257235091)) (node (lf 1414164371814629418) (lf 8855491092258906521644) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14832853149) (lf 8634085152666482901082) (lf 14832853149) (lf 14832853149)) (node (lf 3547567) (lf 7674701293364533772296) (lf 3547567) (lf 3547567))) (node (node (lf 8043618172539877081226) (lf 6641584557038233780252) (lf 8781587036667273412678) (lf 8043618172539877081226)) (node (lf 127008023044291) (lf 128655746220096) (lf 127008023044291) (lf 127008023044291)) (node (lf 128108608413863) (lf 1130496974890811412) (lf 128108608413863) (lf 128108608413863)) (node (lf 702645113813434392) (lf 7010528436916257636364) (lf 702645113813434392) (lf 702645113813434392)))) (node (node (node (lf 1409392645) (lf 819211) (lf 7231871356900223533078) (lf 1409392645)) (node (lf 2751766537) (lf 11274879016) (lf 2751766537) (lf 2751766537)) (node (lf 53331750395977) (lf 1035930177333149754) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507124957360) (lf 1130525564072607792) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 7527046286980976582794) (lf 1053958868151468043) (lf 122058944790596) (lf 7527046286980976582794)) (node (lf 35737416605737) (lf 116559775957036) (lf 35737416605737) (lf 35737416605737)) (node (lf 8191327264458147414166) (lf 963882478899740748) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3326223) (lf 7969687068957837836296) (lf 3326223) (lf 3326223))) (node (node (lf 7822230220957683957892) (lf 810731502521712664) (lf 8191327237512327004198) (lf 7822230220957683957892)) (node (lf 11732696719070832476190) (lf 864790091213045812) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 105785658228184424664121374) (lf 8634112177562782056544) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3375445) (lf 8781541966586139164680) (lf 3375445) (lf 3375445))) (node (node (lf 1302559) (lf 810733699665920028) (lf 1302559) (lf 1302559)) (node (lf 48933703852101) (lf 123158993305676) (lf 48933703852101) (lf 48933703852101)) (node (lf 16175145191) (lf 1130517865746268182) (lf 16175145191) (lf 16175145191)) (node (lf 981868287690473483) (lf 8560172032700990390284) (lf 981868287690473483) (lf 981868287690473483)))) (node (node (node (lf 188423) (lf 954865381221548043) (lf 90170288537626) (lf 188423)) (node (lf 792726454291169416) (lf 864783494143279144) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1728595) (lf 105561572802624) (lf 1728595) (lf 1728595)) (node (lf 1859763) (lf 1130514570432561222) (lf 1859763) (lf 1859763))) (node (node (lf 3288473613) (lf 1035947770391609434) (lf 127557845188696) (lf 3288473613)) (node (lf 864788446778294416) (lf 1053936877918814252) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 123709622509781) (lf 8486511196778003169364) (lf 123709622509781) (lf 123709622509781)) (node (lf 3178789) (lf 7231862342004387381256) (lf 3178789) (lf 3178789))) (node (node (lf 1677910025) (lf 918817891968155672) (lf 7305793463174249873470) (lf 1677910025)) (node (lf 5033746499) (lf 1008905279289163828) (lf 5033746499) (lf 5033746499)) (node (lf 123710025179345) (lf 1130484879457419272) (lf 123710025179345) (lf 123710025179345)) (node (lf 3318163) (lf 6272568601973985820684) (lf 3318163) (lf 3318163))) (node (node (lf 2885984291) (lf 8043618171436002656284) (lf 2885984291) (lf 2885984291)) (node (lf 58829979623499) (lf 14362116182) (lf 58829979623499) (lf 58829979623499)) (node (lf 1126030764498567338) (lf 16845668388) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 963856087935844363) (lf 7674521155976508391444) (lf 963856087935844363) (lf 963856087935844363)))) (node (node (node (lf 79791760605869320014209030) (lf 105559827677195) (lf 7969930273233320935450) (lf 79791760605869320014209030)) (node (lf 837764100167843978) (lf 954855488435683368) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 12544182333624451366932) (lf 1008922871206674504) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2056427) (lf 1130534363252768862) (lf 2056427) (lf 2056427))) (node (node (lf 10403094675) (lf 131948912345099) (lf 7674737337554715590692) (lf 10403094675)) (node (lf 1387137825643986964) (lf 963864886713696300) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1558295504352788506) (lf 981902374967394390) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3309873) (lf 8191102041038283653128) (lf 3309873) (lf 3309873))) (node (node (lf 50029725442067) (lf 954846692342661144) (lf 8560181070686570725444) (lf 50029725442067)) (node (lf 97926681079912863791333380) (lf 117660227125306) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778806341) (lf 1130488178260787212) (lf 6778806341) (lf 6778806341)) (node (lf 3359091) (lf 8781343810401557757964) (lf 3359091) (lf 3359091))) (node (node (lf 55528894341157) (lf 1008892085149630492) (lf 55528894341157) (lf 55528894341157)) (node (lf 1679437) (lf 15435874404) (lf 1679437) (lf 1679437)) (node (lf 62129856929871) (lf 1130507971080994852) (lf 62129856929871) (lf 62129856929871)) (node (lf 963864887317676076) (lf 7674638249566820237332) (lf 963864887317676076) (lf 963864887317676076)))))) (node (node (node (node (node (lf 548869) (lf 918833285130780683) (lf 7674728321559367811092) (lf 548869)) (node (lf 99517413499043) (lf 1053928081826021404) (lf 99517413499043) (lf 99517413499043)) (node (lf 5436448837) (lf 131956831289446) (lf 5436448837) (lf 5436448837)) (node (lf 69826438324303) (lf 1130534359360454692) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 684626317392527492) (lf 123151745351691) (lf 122056797306916) (lf 684626317392527492)) (node (lf 1417261) (lf 8855401018067335692328) (lf 1417261) (lf 1417261)) (node (lf 121510330785989) (lf 116556688949320) (lf 121510330785989) (lf 121510330785989)) (node (lf 69826438225983) (lf 7231754255613330292744) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14161207443) (lf 126452293746699) (lf 8191327236412815376420) (lf 14161207443)) (node (lf 12148048020) (lf 1008900881242652716) (lf 12148048020) (lf 12148048020)) (node (lf 122610245066907) (lf 1035945568885309526) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178809) (lf 7674611221371986198536) (lf 3178809) (lf 3178809))) (node (node (lf 85232590831888008332066826) (lf 8265123213309972791320) (lf 8560226106682844512324) (lf 85232590831888008332066826)) (node (lf 116561454579844) (lf 128655343566906) (lf 116561454579844) (lf 116561454579844)) (node (lf 61029942616103) (lf 1130500272888872972) (lf 61029942616103) (lf 61029942616103)) (node (lf 3252619) (lf 108861046964236) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1335435) (lf 13691314252) (lf 91269531746326) (lf 1335435)) (node (lf 126455045701766) (lf 8633850937998068514856) (lf 126455045701766) (lf 126455045701766)) (node (lf 5436465227) (lf 8043744288718243676218) (lf 5436465227) (lf 5436465227)) (node (lf 62129856913457) (lf 1130514568553513002) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 80999653353768227677749252) (lf 1080976068271767563) (lf 130853695766576) (lf 80999653353768227677749252)) (node (lf 96768634421388) (lf 8855491090059883266088) (lf 96768634421388) (lf 96768634421388)) (node (lf 103367511432038939215052822) (lf 131948912345160) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3260681) (lf 7305586267904576503816) (lf 3260681) (lf 3260681))) (node (node (lf 117108525703317) (lf 756688308737998872) (lf 7969876236634862157862) (lf 117108525703317)) (node (lf 105015911276699) (lf 12080185396) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832803997) (lf 119855223963738) (lf 14832803997) (lf 14832803997)) (node (lf 3260743) (lf 7453367386077380771848) (lf 3260743) (lf 3260743))) (node (node (lf 1279038238836817932) (lf 756690506016423964) (lf 8781650087062056714310) (lf 1279038238836817932)) (node (lf 1035945575395639430) (lf 14362001480) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9076843046387410583718) (lf 1130514567077117972) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 810731504870522904) (lf 8191120057635816423436) (lf 810731504870522904) (lf 810731504870522904)))) (node (node (node (lf 9463472261) (lf 15704342539) (lf 7305793441184017317910) (lf 9463472261)) (node (lf 7046766601) (lf 123156577386536) (lf 7046766601) (lf 7046766601)) (node (lf 101553310987325458780586000) (lf 918839883811356736) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 811059) (lf 1130514569895690302) (lf 811059) (lf 811059))) (node (node (lf 385055) (lf 1008923973335646294) (lf 118760544075846) (lf 385055)) (node (lf 91882494649641645491159056) (lf 126455380754476) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1777753) (lf 112158642569292) (lf 1777753) (lf 1777753)) (node (lf 3293463) (lf 107761266884616) (lf 3293463) (lf 3293463))) (node (node (lf 10256777031044749778950) (lf 112160387203096) (lf 8560181056392919564330) (lf 10256777031044749778950)) (node (lf 12819316894) (lf 1053941275965325364) (lf 12819316894) (lf 12819316894)) (node (lf 123160269373654) (lf 1080987064327864416) (lf 123160269373654) (lf 123160269373654)) (node (lf 3539285) (lf 7969930263337716285448) (lf 3539285) (lf 3539285))) (node (node (lf 6375596055) (lf 105563585773596) (lf 6375596055) (lf 6375596055)) (node (lf 57729259970569) (lf 13691240524) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925227) (lf 1130494776270176282) (lf 1925227) (lf 1925227)) (node (lf 1080947482513244184) (lf 8191246158425383026700) (lf 1080947482513244184) (lf 1080947482513244184)))) (node (node (node (lf 1368199) (lf 1008908580441292858) (lf 111061009776666) (lf 1368199)) (node (lf 1400875) (lf 1008898681950765096) (lf 1400875) (lf 1400875)) (node (lf 14698586323) (lf 1080969472141819968) (lf 14698586323) (lf 14698586323)) (node (lf 8523800663) (lf 1130534361642156102) (lf 8523800663) (lf 8523800663))) (node (node (lf 9731940489) (lf 119855223881739) (lf 7674593222366639472676) (lf 9731940489)) (node (lf 1466419) (lf 8486421102795223040044) (lf 1466419) (lf 1466419)) (node (lf 14564384921) (lf 116556689080404) (lf 14564384921) (lf 14564384921)) (node (lf 3227943) (lf 8191093033839028895752) (lf 3227943) (lf 3227943))) (node (node (lf 5972893705) (lf 83569595187224) (lf 7674737351848366751806) (lf 5972893705)) (node (lf 13624729795) (lf 98964503035956) (lf 13624729795) (lf 13624729795)) (node (lf 123709958062288) (lf 1130496974085505032) (lf 123709958062288) (lf 123709958062288)) (node (lf 3514795) (lf 8191029985643268849676) (lf 3514795) (lf 3514795))) (node (node (lf 15235063971) (lf 954848888547246108) (lf 15235063971) (lf 15235063971)) (node (lf 99740291233317385855918090) (lf 123159932829786) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 876621) (lf 16845930564) (lf 876621) (lf 876621)) (node (lf 11275395112) (lf 104463537258516) (lf 11275395112) (lf 11275395112))))) (node (node (node (node (lf 548899) (lf 963869282075574283) (lf 7674737328758622568468) (lf 548899)) (node (lf 810742502202319010) (lf 8855473069064303984668) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 114912724082829) (lf 16107159664) (lf 114912724082829) (lf 114912724082829)) (node (lf 110621361578709332299202606) (lf 1130511269750145062) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1138699) (lf 9060728904) (lf 111061815083046) (lf 1138699)) (node (lf 24741897609229) (lf 1008898682219397160) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510330671253) (lf 1053959967663112264) (lf 121510330671253) (lf 121510330671253)) (node (lf 3162371) (lf 7969624018563054534664) (lf 3162371) (lf 3162371))) (node (node (lf 29139004497941) (lf 6346382606463792283672) (lf 7231916401692590342182) (lf 29139004497941)) (node (lf 4362412057) (lf 1035922479141126188) (lf 4362412057) (lf 4362412057)) (node (lf 9224371956933029675162) (lf 8634112172065223917654) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3359035) (lf 7305703361494888349704) (lf 3359035) (lf 3359035))) (node (node (lf 120407194837147) (lf 1008889887871205400) (lf 8781695121958818873412) (lf 120407194837147)) (node (lf 56629748359235) (lf 112163071557696) (lf 56629748359235) (lf 56629748359235)) (node (lf 108203214755541699262988326) (lf 1130517865075179532) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3416479) (lf 6272631652368769122316) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597603) (lf 14228217940) (lf 108861718052886) (lf 1597603)) (node (lf 3288670247) (lf 7822230227550390878248) (lf 3288670247) (lf 3288670247)) (node (lf 5302214727) (lf 8634058113476532584506) (lf 5302214727) (lf 5302214727)) (node (lf 62129454063665) (lf 1130531061228175402) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 112711552868493) (lf 963886877550231636) (lf 114361960628286) (lf 112711552868493)) (node (lf 3154468903) (lf 8264952087519248678956) (lf 3154468903) (lf 3154468903)) (node (lf 122610110881943) (lf 126452293746760) (lf 122610110881943) (lf 122610110881943)) (node (lf 3244301) (lf 8191029983444245594120) (lf 3244301) (lf 3244301))) (node (node (lf 99516339626117) (lf 7527046284777389129752) (lf 8191246172719034187814) (lf 99516339626117)) (node (lf 1126002723126591642) (lf 119858847760436) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 53332690034775) (lf 8855491117547673960538) (lf 53332690034775) (lf 53332690034775)) (node (lf 3457353) (lf 8560172030501967134728) (lf 3457353) (lf 3457353))) (node (node (lf 121506572230797) (lf 7822194192156302082076) (lf 8191327257303536304202) (lf 121506572230797)) (node (lf 40136939708425) (lf 15435874376) (lf 40136939708425) (lf 40136939708425)) (node (lf 57731273498697) (lf 1130494776001740822) (lf 57731273498697) (lf 57731273498697)) (node (lf 83571943997464) (lf 7453340366678639755276) (lf 83571943997464) (lf 83571943997464)))) (node (node (node (lf 10000375941) (lf 16107266160) (lf 7969885235038023893014) (lf 10000375941)) (node (lf 97318121824393) (lf 131952670539816) (lf 97318121824393) (lf 97318121824393)) (node (lf 132506252353741) (lf 981890278594658368) (lf 132506252353741) (lf 132506252353741)) (node (lf 2023651) (lf 1130531062570352702) (lf 2023651) (lf 2023651))) (node (node (lf 1187975) (lf 1035945568885194763) (lf 118760812511306) (lf 1187975)) (node (lf 106114751766673) (lf 837764093523214380) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332287348809) (lf 8043744303011894837332) (lf 53332287348809) (lf 53332287348809)) (node (lf 3277083) (lf 118756383326216) (lf 3277083) (lf 3277083))) (node (node (lf 7895918115861830975622) (lf 123155503644696) (lf 7969876242132420296752) (lf 7895918115861830975622)) (node (lf 12953567408) (lf 8855355988668131672116) (lf 12953567408) (lf 12953567408)) (node (lf 122610177982622) (lf 1080992560946430052) (lf 122610177982622) (lf 122610177982622)) (node (lf 3490135) (lf 8191327221019652587528) (lf 3490135) (lf 3490135))) (node (node (lf 14966579355) (lf 123155772080156) (lf 14966579355) (lf 14966579355)) (node (lf 57730333745161) (lf 14227898452) (lf 57730333745161) (lf 57730333745161)) (node (lf 61030076604459) (lf 1130511268944838682) (lf 61030076604459) (lf 61030076604459)) (node (lf 810733698323546123) (lf 8560199054298754662412) (lf 810733698323546123) (lf 810733698323546123)))) (node (node (node (lf 40133852274697) (lf 102263642112058) (lf 7231871359099246788634) (lf 40133852274697)) (node (lf 90067113590792198824411146) (lf 7822338313941447966760) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14430134467) (lf 1008918473160097864) (lf 14430134467) (lf 14430134467)) (node (lf 16577781975) (lf 1130531063375659082) (lf 16577781975) (lf 16577781975))) (node (node (lf 14026940553) (lf 1080987064931844192) (lf 8560081973902582349860) (lf 14026940553)) (node (lf 12148170899) (lf 954857685714108460) (lf 12148170899) (lf 12148170899)) (node (lf 15101272217) (lf 8855491114249139077204) (lf 15101272217) (lf 15101272217)) (node (lf 3195179) (lf 6494001586253917896712) (lf 3195179) (lf 3195179))) (node (node (lf 119307280490633) (lf 918817893578801176) (lf 8191291221909447508030) (lf 119307280490633)) (node (lf 15235375299) (lf 8855491096656953032756) (lf 15235375299) (lf 15235375299)) (node (lf 7181492323) (lf 1130512367248523272) (lf 7181492323) (lf 7181492323)) (node (lf 3539301) (lf 6125012663782550487052) (lf 3539301) (lf 3539301))) (node (node (lf 12013887651) (lf 1053928081825792028) (lf 12013887651) (lf 12013887651)) (node (lf 129207314784459) (lf 131956025983066) (lf 129207314784459) (lf 129207314784459)) (node (lf 925741) (lf 16846094424) (lf 925741) (lf 925741)) (node (lf 1008898684568207400) (lf 114359142055956) (lf 1008898684568207400) (lf 1008898684568207400))))) (node (node (node (node (lf 1204357) (lf 12482723847) (lf 8191291198819703324692) (lf 1204357)) (node (lf 810742502202318980) (lf 6641602578033813061672) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 114912724033677) (lf 864793391492759610) (lf 114912724033677) (lf 114912724033677)) (node (lf 131957436268774) (lf 1130522264866586662) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 614411) (lf 963882476215304203) (lf 130853024677926) (lf 614411)) (node (lf 97318390292645) (lf 1008898683964227624) (lf 97318390292645) (lf 97318390292645)) (node (lf 990909030104334484) (lf 1053962166686400584) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3252619) (lf 7231790284410349322248) (lf 3252619) (lf 3252619))) (node (node (lf 83417800140907063963435012) (lf 8633778871607937433624) (lf 8560081975002093977638) (lf 83417800140907063963435012)) (node (lf 1405158271601672216) (lf 8634112148975479734316) (lf 1405158271601672216) (lf 1405158271601672216)) (node (lf 15101305051) (lf 1080981566769725526) (lf 15101305051) (lf 15101305051)) (node (lf 3244351) (lf 7231979435594699227144) (lf 3244351) (lf 3244351))) (node (node (lf 8043492070650799079562) (lf 83571340247064) (lf 7969930297422576746566) (lf 8043492070650799079562)) (node (lf 98531217785703672605851654) (lf 123158187999296) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407277777095) (lf 16845537300) (lf 131407277777095) (lf 131407277777095)) (node (lf 3441023) (lf 7453232280287582666764) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1409359877) (lf 15033491552) (lf 122055857782806) (lf 1409359877)) (node (lf 57727112241161) (lf 810740300359565352) (lf 57727112241161) (lf 57727112241161)) (node (lf 7449731143) (lf 102263037919290) (lf 7449731143) (lf 7449731143)) (node (lf 132507191877809) (lf 1130512369932877872) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 6346382602072256233604) (lf 116557293060180) (lf 108864805060676) (lf 6346382602072256233604)) (node (lf 7449468967) (lf 105564659515436) (lf 7449468967) (lf 7449468967)) (node (lf 135804653068487) (lf 954875277900152908) (lf 135804653068487) (lf 135804653068487)) (node (lf 3244303) (lf 6272586614173472079880) (lf 3244303) (lf 3244303))) (node (node (lf 7822122132367603810436) (lf 98966247473176) (lf 7969930279830390702118) (lf 7822122132367603810436)) (node (lf 11732417495893935505438) (lf 128654940913716) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 53332690001951) (lf 1053965465221365856) (lf 53332690001951) (lf 53332690001951)) (node (lf 3211601) (lf 7969885227341442498568) (lf 3211601) (lf 3211601))) (node (node (lf 120956816408716) (lf 8486276978811053899804) (lf 8781650092559614853200) (lf 120956816408716)) (node (lf 57730333745223) (lf 116561923440716) (lf 57730333745223) (lf 57730333745223)) (node (lf 62129454227529) (lf 1130511268676403222) (lf 62129454227529) (lf 62129454227529)) (node (lf 954846689523597323) (lf 7674728317161321299980) (lf 954846689523597323) (lf 954846689523597323)))) (node (node (node (lf 13221666949) (lf 102259413696523) (lf 8191291199919214952470) (lf 13221666949)) (node (lf 128104984289445) (lf 7527136365566029725736) (lf 128104984289445) (lf 128104984289445)) (node (lf 123159329734800) (lf 8634085138372831739968) (lf 123159329734800) (lf 123159329734800)) (node (lf 2056403) (lf 1130522266879852612) (lf 2056403) (lf 2056403))) (node (node (lf 86871083401350) (lf 117656200593419) (lf 127557308317776) (lf 86871083401350)) (node (lf 132504104607913) (lf 7896071249239915102252) (lf 132504104607913) (lf 132504104607913)) (node (lf 53332287332377) (lf 963886876946251860) (lf 53332287332377) (lf 53332287332377)) (node (lf 3440925) (lf 6125057697579801018376) (lf 3440925) (lf 3440925))) (node (node (lf 1253401) (lf 131951596797976) (lf 8560226095687728234544) (lf 1253401)) (node (lf 1597507) (lf 8855401024664405458996) (lf 1597507) (lf 1597507)) (node (lf 193520556818520) (lf 1080990362862747750) (lf 193520556818520) (lf 193520556818520)) (node (lf 3490139) (lf 8781695088973470040072) (lf 3490139) (lf 3490139))) (node (node (lf 999903581552459926) (lf 131951865233436) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 99135754527527676485861384) (lf 14228111444) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 129207851638955) (lf 1130525562596212762) (lf 129207851638955) (lf 129207851638955)) (node (lf 918820090991050763) (lf 8781650055176219508748) (lf 918820090991050763) (lf 918820090991050763)))) (node (node (node (lf 79791760533807327459983364) (lf 963875879145439243) (lf 7674728324857902694426) (lf 79791760533807327459983364)) (node (lf 102815948431523) (lf 7896161319033439420456) (lf 102815948431523) (lf 102815948431523)) (node (lf 8043744303020015894674) (lf 1080976068271767624) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2015448) (lf 1130534362313244752) (lf 2015448) (lf 2015448))) (node (node (lf 1812111379) (lf 128649974808587) (lf 7453367401470543560740) (lf 1812111379)) (node (lf 3557187621) (lf 8043744281021662281772) (lf 3557187621) (lf 3557187621)) (node (lf 1558297154224275530) (lf 8486484176279750525014) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3178801) (lf 7453232278088559411208) (lf 3178801) (lf 3178801))) (node (node (lf 118757524668552) (lf 8265096191712208519192) (lf 7674737355146901635140) (lf 118757524668552)) (node (lf 55530505183301) (lf 12482838586) (lf 55530505183301) (lf 55530505183301)) (node (lf 15772442819) (lf 1130525561388253192) (lf 15772442819) (lf 15772442819)) (node (lf 3309935) (lf 7453178237092054122508) (lf 3309935) (lf 3309935))) (node (node (lf 29140078370853) (lf 963856088875843612) (lf 29140078370853) (lf 29140078370853)) (node (lf 1053962173263995018) (lf 128657893703776) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 1957999) (lf 1130494776941264932) (lf 1957999) (lf 1957999)) (node (lf 11543085067) (lf 7969732111551181389844) (lf 11543085067) (lf 11543085067))))) (node (node (node (node (lf 1204359) (lf 12885426187) (lf 8781650059574266019860) (lf 1204359)) (node (lf 10847144907794593103878) (lf 7895981175048344272936) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 936861435992506508) (lf 1080966172667084858) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1974385) (lf 1130500274902138922) (lf 1974385) (lf 1974385))) (node (node (lf 1663115) (lf 112159246549068) (lf 111062486171696) (lf 1663115)) (node (lf 792728653582860428) (lf 92367433269288) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 52232641372183) (lf 1053965465221333064) (lf 52232641372183) (lf 52232641372183)) (node (lf 3350935) (lf 8191020976244990836744) (lf 3350935) (lf 3350935))) (node (node (lf 99516339626131) (lf 756688305114120216) (lf 8560145025396877279270) (lf 99516339626131)) (node (lf 1414164371814629402) (lf 1053936879261270060) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101305045) (lf 8855446081551400173658) (lf 15101305045) (lf 15101305045)) (node (lf 3178821) (lf 7969849198544423469064) (lf 3178821) (lf 3178821))) (node (node (lf 1286173) (lf 92369446043676) (lf 8191327255104513048646) (lf 1286173)) (node (lf 117661100425350) (lf 131954281152576) (lf 117661100425350) (lf 117661100425350)) (node (lf 135805726941383) (lf 1130500273425743892) (lf 135805726941383) (lf 135805726941383)) (node (lf 702645106632753163) (lf 7231889365801174908940) (lf 702645106632753163) (lf 702645106632753163)))) (node (node (node (lf 2483134469) (lf 1138788) (lf 8191102048734865047574) (lf 2483134469)) (node (lf 7046766629) (lf 112161460944936) (lf 7046766629) (lf 7046766629)) (node (lf 62127843418185) (lf 8855491099955487916090) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507124760752) (lf 1130531061630828592) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 7527046286980775231620) (lf 1080980467862077524) (lf 127556503011396) (lf 7527046286980775231620)) (node (lf 62125695672361) (lf 117659287601196) (lf 62125695672361) (lf 62125695672361)) (node (lf 9076798002144061571222) (lf 981896877409255500) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3178773) (lf 8559982879317617229832) (lf 3178773) (lf 3178773))) (node (node (lf 7822230220957885309060) (lf 8855247886883911794712) (lf 8560289140584953397286) (lf 7822230220957885309060)) (node (lf 106115691405471) (lf 8486367063997741006900) (lf 106115691405471) (lf 106115691405471)) (node (lf 105785658223678075989245982) (lf 8855473106447699329120) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3391829) (lf 7674755336560062316552) (lf 3391829) (lf 3391829))) (node (node (lf 2080595991) (lf 810733701544968220) (lf 2080595991) (lf 2080595991)) (node (lf 57729796874309) (lf 13691027532) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789404841) (lf 1130525562327777302) (lf 132506789404841) (lf 132506789404841)) (node (lf 1008889888475185176) (lf 8781532961585907662860) (lf 1008889888475185176) (lf 1008889888475185176)))) (node (node (node (lf 319495) (lf 963872580610506763) (lf 91269800181786) (lf 319495)) (node (lf 1044931881915957412) (lf 864783495888109608) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 5839167571) (lf 8634112159970596012096) (lf 5839167571) (lf 5839167571)) (node (lf 1728691) (lf 1130517868967493702) (lf 1728691) (lf 1728691))) (node (node (lf 5435957261) (lf 1053962168632688730) (lf 6272640672762163413028) (lf 5435957261)) (node (lf 1080969475564863656) (lf 1080958476085690412) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 14564384981) (lf 8634085149367948017748) (lf 14564384981) (lf 14564384981)) (node (lf 3195173) (lf 7305649318299359805448) (lf 3195173) (lf 3195173))) (node (node (lf 48929945346057) (lf 954846689523990552) (lf 7674728344649111994430) (lf 48929945346057)) (node (lf 13356277955) (lf 8634085131775761973300) (lf 13356277955) (lf 13356277955)) (node (lf 123709890961617) (lf 1130488177992351752) (lf 123709890961617) (lf 123709890961617)) (node (lf 3375457) (lf 7010438364923710062604) (lf 3375457) (lf 3375457))) (node (node (lf 2886000675) (lf 8633913981795782049820) (lf 2886000675) (lf 2886000675)) (node (lf 58829979639883) (lf 126458199326806) (lf 58829979639883) (lf 58829979639883)) (node (lf 1126029114627145898) (lf 16845684774) (lf 1126029114627145898) (lf 1126029114627145898)) (node (lf 981870486713761803) (lf 7453178241490100633620) (lf 981870486713761803) (lf 981870486713761803)))) (node (node (node (lf 84122371432581) (lf 117656804573256) (lf 8560226083593100328986) (lf 84122371432581)) (node (lf 1053936882281627786) (lf 8043744278822639026216) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1531270608053633044) (lf 116554944118856) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2056411) (lf 1130534363923857512) (lf 2056411) (lf 2056411))) (node (node (lf 12013707411) (lf 131950724382820) (lf 7969885242734605287460) (lf 12013707411)) (node (lf 99517816152213) (lf 8265123224305089069100) (lf 99517816152213) (lf 99517816152213)) (node (lf 12765570287405265141786) (lf 1008923970986836054) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3375413) (lf 8560036922513145774088) (lf 3375413) (lf 3375413))) (node (node (lf 50031738724379) (lf 8043744270026546003992) (lf 7674755369545411149892) (lf 50031738724379)) (node (lf 117111747289283) (lf 119859250413626) (lf 117111747289283) (lf 117111747289283)) (node (lf 6778560549) (lf 16845471756) (lf 6778560549) (lf 6778560549)) (node (lf 3391859) (lf 90169349013516) (lf 3391859) (lf 3391859))) (node (node (lf 88253503491431971867082756) (lf 8634085118581622439964) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 44535388921925) (lf 15704342628) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856929839) (lf 1130512369127571492) (lf 62129856929839) (lf 62129856929839)) (node (lf 1035922481355735084) (lf 7969786154746709934100) (lf 1035922481355735084) (lf 1035922481355735084)))))) (node (node (node (node (node (lf 286731) (lf 954862086109429812) (lf 7969876226739257507860) (lf 286731)) (node (lf 99517413531813) (lf 1080949679992897564) (lf 99517413531813) (lf 99517413531813)) (node (lf 44535388872717) (lf 15436071014) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438324271) (lf 1130496976098770982) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 756683911430455428) (lf 9060515912) (lf 93469628776486) (lf 756683911430455428)) (node (lf 26941055131685) (lf 963862687690440744) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510599237829) (lf 981902372551442504) (lf 121510599237829) (lf 121510599237829)) (node (lf 1720444884563640414) (lf 7305541231908302716936) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 12013756563) (lf 1080992560946429963) (lf 8560289139485441769508) (lf 12013756563)) (node (lf 4362510377) (lf 8634085127377715462188) (lf 4362510377) (lf 4362510377)) (node (lf 122610245001371) (lf 1053959967663226966) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211577) (lf 8560054936911655288840) (lf 3211577) (lf 3211577))) (node (node (lf 85232590957989897477251082) (lf 981868290106933272) (lf 8191327254005001420868) (lf 85232590957989897477251082)) (node (lf 116561924366468) (lf 131953878499386) (lf 116561924366468) (lf 116561924366468)) (node (lf 57731273252903) (lf 1130507969470382092) (lf 57731273252903) (lf 57731273252903)) (node (lf 3449251) (lf 111060070252556) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597579) (lf 13690830859) (lf 96767089967126) (lf 1597579)) (node (lf 1384489) (lf 774711503340535848) (lf 1384489) (lf 1384489)) (node (lf 5436465223) (lf 8855401027962940342330) (lf 5436465223) (lf 5436465223)) (node (lf 62129856716849) (lf 1130517867088445482) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 81000833945388945089052676) (lf 112159246762060) (lf 107764890763326) (lf 81000833945388945089052676)) (node (lf 3288719403) (lf 1080956278002286632) (lf 3288719403) (lf 3288719403)) (node (lf 119311441748167) (lf 8456536136) (lf 119311441748167) (lf 119311441748167)) (node (lf 3293449) (lf 7453160220494521352200) (lf 3293449) (lf 3293449))) (node (node (lf 99516071190661) (lf 6641602569237720039448) (lf 8191237165519779430438) (lf 99516071190661)) (node (lf 105015911211163) (lf 112162266251316) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832738461) (lf 8634112174264247173210) (lf 14832738461) (lf 14832738461)) (node (lf 3293511) (lf 7674728314962298044424) (lf 3293511) (lf 3293511))) (node (node (lf 156132597465100) (lf 8633832917002489233436) (lf 8781695123058330501190) (lf 156132597465100)) (node (lf 44535120453701) (lf 14630469704) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076870067985174806694) (lf 1130534358286712852) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 10201653272) (lf 8560054939110678544396) (lf 10201653272) (lf 10201653272)))) (node (node (node (lf 10000343173) (lf 15704612970) (lf 7453367393773962166294) (lf 10000343173)) (node (lf 97318121824421) (lf 11275108392) (lf 97318121824421) (lf 97318121824421)) (node (lf 101553901283135817486237712) (lf 8855355995265201438784) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 679987) (lf 1130517868430622782) (lf 679987) (lf 679987))) (node (node (lf 647199) (lf 1008923970718318603) (lf 122059079008326) (lf 647199)) (node (lf 106114751766697) (lf 128654404042796) (lf 106114751766697) (lf 106114751766697)) (node (lf 53332287348821) (lf 8855473095452583051340) (lf 53332287348821) (lf 53332287348821)) (node (lf 3162395) (lf 108860778528776) (lf 3162395) (lf 3162395))) (node (node (lf 10256777031044682629126) (lf 116558433779736) (lf 8781541985277836836906) (lf 10256777031044682629126)) (node (lf 1581121) (lf 7822338320538517733428) (lf 1581121) (lf 1581121)) (node (lf 1008928926708973726) (lf 1053968763756265572) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3359063) (lf 8191291192222633558024) (lf 3359063) (lf 3359063))) (node (node (lf 6375858207) (lf 10469572636) (lf 6375858207) (lf 6375858207)) (node (lf 57730333810761) (lf 117661971955796) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449960523) (lf 1130496975293464602) (lf 7449960523) (lf 7449960523)) (node (lf 83571944439832) (lf 8560181039900245147660) (lf 83571944439832) (lf 83571944439832)))) (node (node (node (lf 1630343) (lf 102261292744715) (lf 114359544709146) (lf 1630343)) (node (lf 58827026571307) (lf 92365688209448) (lf 58827026571307) (lf 58827026571307)) (node (lf 14295916739) (lf 954875276826345544) (lf 14295916739) (lf 14295916739)) (node (lf 7986798679) (lf 1130517869235929162) (lf 7986798679) (lf 7986798679))) (node (node (lf 11879456909) (lf 119856096591962) (lf 8191102056431446442020) (lf 11879456909)) (node (lf 3959857203) (lf 8633995055385167888428) (lf 3959857203) (lf 3959857203)) (node (lf 15101272277) (lf 8634112170965712289876) (lf 15101272277) (lf 15101272277)) (node (lf 3260711) (lf 8560027915313891016712) (lf 3260711) (lf 3260711))) (node (node (lf 84122774184073) (lf 1053925882802536472) (lf 7969885257028256448574) (lf 84122774184073)) (node (lf 14161600707) (lf 8634112153373526245428) (lf 14161600707) (lf 14161600707)) (node (lf 123709823844560) (lf 1130500272620437512) (lf 123709823844560) (lf 123709823844560)) (node (lf 3375461) (lf 8781325796003048243212) (lf 3375461) (lf 3375461))) (node (node (lf 11476983971) (lf 981870486714122268) (lf 11476983971) (lf 11476983971)) (node (lf 99740291233317385788735498) (lf 14630551642) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 876589) (lf 16845946950) (lf 876589) (lf 876589)) (node (lf 92368037019688) (lf 107762072190996) (lf 92368037019688) (lf 92368037019688))))) (node (node (node (node (lf 77978150488493595035746308) (lf 981883680853491723) (lf 7969885233938512265236) (lf 77978150488493595035746308)) (node (lf 774711505958748292) (lf 8855491083462813499420) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 112713566560397) (lf 864793387868880954) (lf 112713566560397) (lf 112713566560397)) (node (lf 110621361574202983892762670) (lf 1130512369261789222) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 106507) (lf 8456306699) (lf 114360350015526) (lf 106507)) (node (lf 3020251149) (lf 8486511172588747358248) (lf 3020251149) (lf 3020251149)) (node (lf 990910679573217476) (lf 117656200593480) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3187075) (lf 5534689829625983565832) (lf 3187075) (lf 3187075))) (node (node (lf 46731190542357) (lf 85772107743256) (lf 7305703377987562766374) (lf 46731190542357)) (node (lf 1405158271601672216) (lf 1053936877919043628) (lf 1405158271601672216) (lf 1405158271601672216)) (node (lf 9224371956933029609626) (lf 1035945570495938646) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3391803) (lf 7969786148149640167432) (lf 3391803) (lf 3391803))) (node (node (lf 120409073885339) (lf 1035911484024848408) (lf 7674755370644922777670) (lf 120409073885339)) (node (lf 56630151028807) (lf 116561118134336) (lf 56630151028807) (lf 56630151028807)) (node (lf 128108608643271) (lf 1130525561656688652) (lf 128108608643271) (lf 128108608643271)) (node (lf 3359103) (lf 7453223273088327909388) (lf 3359103) (lf 3359103)))) (node (node (node (lf 7158066364012550996100) (lf 14362402902) (lf 111060741341206) (lf 7158066364012550996100)) (node (lf 26940786663433) (lf 8264952085320225423400) (lf 26940786663433) (lf 26940786663433)) (node (lf 6375989323) (lf 8855419042361449857082) (lf 6375989323) (lf 6375989323)) (node (lf 13577312605488242360368) (lf 1130534359763107882) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 112710479093893) (lf 963886874261880843) (lf 118760007204926) (lf 112710479093893)) (node (lf 4228243499) (lf 810742497637990444) (lf 4228243499) (lf 4228243499)) (node (lf 135804250415303) (lf 1080992560946430024) (lf 135804250415303) (lf 135804250415303)) (node (lf 3293453) (lf 8559964864919107715080) (lf 3293453) (lf 3293453))) (node (node (lf 117110136348821) (lf 7822194189957278826520) (lf 8560181054193896308774) (lf 117110136348821)) (node (lf 1564735) (lf 123157382692916) (lf 1564735) (lf 1564735)) (node (lf 69825498701915) (lf 1053962168028708954) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195211) (lf 8781532959386884407304) (lf 3195211) (lf 3195211))) (node (node (lf 121506572181645) (lf 7895981168451274506268) (lf 8191327260602071187536) (lf 121506572181645)) (node (lf 48933703852103) (lf 15704342600) (lf 48933703852103) (lf 48933703852103)) (node (lf 57731273498665) (lf 1130496975025029142) (lf 57731273498665) (lf 57731273498665)) (node (lf 918817895927611416) (lf 8191210129628363997196) (lf 918817895927611416) (lf 918817895927611416)))) (node (node (node (lf 11074117765) (lf 1106046) (lf 8191246163922941165590) (lf 11074117765)) (node (lf 128104984289447) (lf 11275321384) (lf 128104984289447) (lf 128104984289447)) (node (lf 123709085556881) (lf 8634058116775067467840) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023635) (lf 1130534361105285182) (lf 2023635) (lf 2023635))) (node (node (lf 1302673) (lf 1053959967663112203) (lf 127556905664586) (lf 1302673)) (node (lf 132504104607917) (lf 8043618180232095678508) (lf 132504104607917) (lf 132504104607917)) (node (lf 53332287348761) (lf 8265105231896812109908) (lf 53332287348761) (lf 53332287348761)) (node (lf 3293467) (lf 122054918258696) (lf 3293467) (lf 3293467))) (node (node (lf 963853893275631750) (lf 10201366552) (lf 7969885249331675054128) (lf 963853893275631750)) (node (lf 1581246) (lf 954862083760619572) (lf 1581246) (lf 1581246)) (node (lf 1843297) (lf 128651317035108) (lf 1843297) (lf 1843297)) (node (lf 3359067) (lf 8560262102494514708488) (lf 3359067) (lf 3359067))) (node (node (lf 12819095703) (lf 10469802012) (lf 12819095703) (lf 12819095703)) (node (lf 99135754527527676485877828) (lf 126458065109076) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 13355938164155175485482) (lf 1130512368456482842) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 10469212171) (lf 8781559983183671934988) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 40134926016521) (lf 102263037575179) (lf 7305658335394219212826) (lf 40134926016521)) (node (lf 90068884478223274941366282) (lf 8265060171711282511912) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14430134419) (lf 112156897542216) (lf 14430134419) (lf 14430134419)) (node (lf 16577798361) (lf 1130534361910591562) (lf 16577798361) (lf 16577798361))) (node (node (lf 14027202705) (lf 123154363039840) (lf 7453340379872779288612) (lf 14027202705)) (node (lf 12550824099) (lf 8486457131592242069548) (lf 12550824099) (lf 12550824099)) (node (lf 1008925627905638552) (lf 1053958869493825620) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3244331) (lf 7010510420318724866056) (lf 3244331) (lf 3244331))) (node (node (lf 84122707067016) (lf 8633995044390051610648) (lf 8560226103384309628990) (lf 84122707067016)) (node (lf 8338874188302428700867) (lf 1053941277307781172) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15772475619) (lf 1130514566271811592) (lf 15772475619) (lf 15772475619)) (node (lf 3457383) (lf 6272586616372495335436) (lf 3457383) (lf 3457383))) (node (node (lf 15235113123) (lf 85770363273244) (lf 15235113123) (lf 15235113123)) (node (lf 129207314768067) (lf 14630764634) (lf 129207314768067) (lf 129207314768067)) (node (lf 827469) (lf 16846143582) (lf 827469) (lf 827469)) (node (lf 92368037249064) (lf 118757188632596) (lf 92368037249064) (lf 92368037249064))))) (node (node (node (node (lf 1335429) (lf 12482723851) (lf 8560226080294565445652) (lf 1335429)) (node (lf 10846892702916925472774) (lf 94569274638376) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 121510062301325) (lf 981886979388538938) (lf 121510062301325) (lf 121510062301325)) (node (lf 16108085482) (lf 1130525563401519142) (lf 16108085482) (lf 16108085482))) (node (node (lf 1155211) (lf 981896874993221643) (lf 104465013653546) (lf 1155211)) (node (lf 97318390292621) (lf 1035920280117870632) (lf 97318390292621) (lf 97318390292621)) (node (lf 990910679573102740) (lf 119855223881800) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3260675) (lf 7305577260705321746440) (lf 3260675) (lf 3260675))) (node (node (lf 86321931657363) (lf 8855139800492854706200) (lf 7231979452087373643814) (lf 86321931657363)) (node (lf 1531963) (lf 8855473077860397006892) (lf 1531963) (lf 1531963)) (node (lf 14832853205) (lf 1008926170010091610) (lf 14832853205) (lf 14832853205)) (node (lf 3277119) (lf 7305766411889671651336) (lf 3277119) (lf 3277119))) (node (node (lf 8043618172539944263818) (lf 8634112137980363456536) (lf 8191291226307494019142) (lf 8043618172539944263818)) (node (lf 98531217821735768226848774) (lf 12885721152) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407277777063) (lf 1130493676355878932) (lf 131407277777063) (lf 131407277777063)) (node (lf 3473791) (lf 8191102043237306908684) (lf 3473791) (lf 3473791)))) (node (node (node (lf 2483101701) (lf 15033171979) (lf 127553416003606) (lf 2483101701)) (node (lf 3288670245) (lf 102265856147496) (lf 3288670245) (lf 3288670245)) (node (lf 7449862223) (lf 8634112156672061128762) (lf 7449862223) (lf 7449862223)) (node (lf 132506789224625) (lf 1130514568956166192) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 7526974222789667537028) (lf 116554944118795) (lf 114362363281476) (lf 7526974222789667537028)) (node (lf 7449600047) (lf 11543314476) (lf 7449600047) (lf 7449600047)) (node (lf 122609976533143) (lf 8855392030659290234956) (lf 122609976533143) (lf 122609976533143)) (node (lf 3260687) (lf 7231817306008113594376) (lf 3260687) (lf 3260687))) (node (node (lf 7822230220957885309074) (lf 810731500642664472) (lf 8191291208715307974694) (lf 7822230220957885309074)) (node (lf 96114251527134608856825886) (lf 131953475846196) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 69825364451415) (lf 1080987063388242016) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244369) (lf 8191246156226359771144) (lf 3244369) (lf 3244369))) (node (node (lf 990878240020267148) (lf 8633850931400998748188) (lf 8781650096957661364312) (lf 990878240020267148)) (node (lf 48933166964745) (lf 117661435084876) (lf 48933166964745) (lf 48933166964745)) (node (lf 57731139051561) (lf 1130512368188047382) (lf 57731139051561) (lf 57731139051561)) (node (lf 963853892201398296) (lf 7969876222341210996748) (lf 963853892201398296) (lf 963853892201398296)))) (node (node (node (lf 13221798021) (lf 918836583665713163) (lf 8191327228716233981974) (lf 13221798021)) (node (lf 128104447385737) (lf 7822284270745919422504) (lf 128104447385737) (lf 128104447385737)) (node (lf 131955422757008) (lf 1035933474257403968) (lf 131955422757008) (lf 131955422757008)) (node (lf 2056371) (lf 1130525565414785092) (lf 2056371) (lf 2056371))) (node (node (lf 1187857) (lf 119853479051275) (lf 130855843250256) (lf 1187857)) (node (lf 132503030800529) (lf 954857684640268332) (lf 132503030800529) (lf 132503030800529)) (node (lf 48933972287513) (lf 8265123246295321624660) (lf 48933972287513) (lf 48933972287513)) (node (lf 3490077) (lf 6272631650169745866760) (lf 3490077) (lf 3490077))) (node (node (lf 13745439023113) (lf 10201579544) (lf 8560289146082511536176) (lf 13745439023113)) (node (lf 4765294659) (lf 963869284760207412) (lf 4765294659) (lf 4765294659)) (node (lf 193520556769360) (lf 1080992561886003306) (lf 193520556769360) (lf 193520556769360)) (node (lf 3539291) (lf 81373255860236) (lf 3539291) (lf 3539291))) (node (node (lf 1335331) (lf 10470015004) (lf 1335331) (lf 1335331)) (node (lf 1663051) (lf 119861129461846) (lf 1663051) (lf 1663051)) (node (lf 1126030764498763978) (lf 1130531060154433562) (lf 1126030764498763978) (lf 1126030764498763978)) (node (lf 954848891969896476) (lf 8781695091172493295628) (lf 954848891969896476) (lf 954848891969896476)))) (node (node (node (lf 79791760605864921497911300) (lf 981890277923356683) (lf 8560172040397571784730) (lf 79791760605864921497911300)) (node (lf 129205167038635) (lf 954855486690852904) (lf 129205167038635) (lf 129205167038635)) (node (lf 1531272257522516036) (lf 112158642372680) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 16510681304) (lf 1130534362850115672) (lf 16510681304) (lf 16510681304))) (node (node (lf 1812127763) (lf 128652189450340) (lf 7969876235535350530084) (lf 1812127763)) (node (lf 3557187605) (lf 963864884968865836) (lf 3557187605) (lf 3557187605)) (node (lf 1558297154224275482) (lf 8634058128869695373398) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3211569) (lf 7674593206973476683784) (lf 3211569) (lf 3211569))) (node (node (lf 1269787) (lf 954846690597830680) (lf 7969885260326791331908) (lf 1269787)) (node (lf 55531042054213) (lf 112162668904506) (lf 55531042054213) (lf 55531042054213)) (node (lf 15772442787) (lf 1130534357481406472) (lf 15772442787) (lf 15772442787)) (node (lf 3457393) (lf 8191048000041778364428) (lf 3457393) (lf 3457393))) (node (node (lf 55528357437477) (lf 8634040082585348653084) (lf 55528357437477) (lf 55528357437477)) (node (lf 8634058123378647646346) (lf 131956428636256) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 62129856929895) (lf 1130496975964553252) (lf 62129856929895) (lf 62129856929895)) (node (lf 94567060275244) (lf 7231916391796985692180) (lf 94567060275244) (lf 94567060275244))))) (node (node (node (node (lf 1335431) (lf 12886040640) (lf 8781695095570539806740) (lf 1335431)) (node (lf 92370185240710) (lf 8264916056523206393896) (lf 92370185240710) (lf 92370185240710)) (node (lf 990906280989769868) (lf 102263037689914) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 7584211025) (lf 1130507971483648042) (lf 7584211025) (lf 7584211025))) (node (node (lf 1155085) (lf 112156897542155) (lf 114361021104176) (lf 1155085)) (node (lf 96768634470564) (lf 8634112146776456478760) (lf 96768634470564) (lf 96768634470564)) (node (lf 103367511432038939215151174) (lf 123153758814280) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3482023) (lf 82472499068936) (lf 3482023) (lf 3482023))) (node (node (lf 117110136283283) (lf 7822176175558769311768) (lf 7305793449980110340134) (lf 117110136283283)) (node (lf 1414164371814563866) (lf 1080958477025542188) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15101305037) (lf 1008926171754922074) (lf 15101305037) (lf 15101305037)) (node (lf 3162439) (lf 8191210127429340741640) (lf 3162439) (lf 3162439))) (node (node (lf 15944730714125) (lf 7822176177757792567324) (lf 8560262136579375169606) (lf 15944730714125)) (node (lf 126457193447558) (lf 12885934144) (lf 126457193447558) (lf 126457193447558)) (node (lf 131407143297191) (lf 1130507970007253012) (lf 131407143297191) (lf 131407143297191)) (node (lf 702645114081869848) (lf 7305676342096147333132) (lf 702645114081869848) (lf 702645114081869848)))) (node (node (node (lf 4630618117) (lf 15436144742) (lf 8560036930209727168534) (lf 4630618117)) (node (lf 3288670217) (lf 116559507521576) (lf 3288670217) (lf 3288670217)) (node (lf 62128917192781) (lf 1053944575842664506) (lf 62128917192781) (lf 62128917192781)) (node (lf 1085498367650955440) (lf 1130534360165761072) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 139275) (lf 116556688949259) (lf 130855037943876) (lf 139275)) (node (lf 62126769446957) (lf 119858310889516) (lf 62126769446957) (lf 62126769446957)) (node (lf 9076770979996205891734) (lf 1035940071327170636) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3162391) (lf 90169080578056) (lf 3162391) (lf 3162391))) (node (node (lf 1237015) (lf 102264782405656) (lf 8781650069469870669862) (lf 1237015)) (node (lf 12886466746) (lf 918833285130944564) (lf 12886466746) (lf 12886466746)) (node (lf 123710025195679) (lf 1035951068054077536) (lf 123710025195679) (lf 123710025195679)) (node (lf 3424597) (lf 8191264170624869285896) (lf 3424597) (lf 3424597))) (node (node (lf 4228112411) (lf 8486313007608072929308) (lf 4228112411) (lf 4228112411)) (node (lf 44535120437257) (lf 126457528238156) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257833) (lf 1130534358420930582) (lf 15638257833) (lf 15638257833)) (node (lf 1008889885857349643) (lf 7453376395475658784780) (lf 1008889885857349643) (lf 1008889885857349643)))) (node (node (node (lf 581639) (lf 981886982408585274) (lf 104463939911706) (lf 581639)) (node (lf 1044928033423917192) (lf 918826688061177896) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 6107603027) (lf 8855473088855513284672) (lf 6107603027) (lf 6107603027)) (node (lf 1126035161941164210) (lf 1130522267014070342) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 3288473609) (lf 1053962166686400523) (lf 6494001601647080685604) (lf 3288473609)) (node (lf 1080961228892078224) (lf 94566456295468) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 119311441764505) (lf 1008922873220038740) (lf 119311441764505) (lf 119311441764505)) (node (lf 3227941) (lf 7453223270889304653832) (lf 3227941) (lf 3227941))) (node (node (lf 5972893719) (lf 963853888912949272) (lf 7969876249829001691198) (lf 5972893719)) (node (lf 13624713411) (lf 1035926877187637300) (lf 13624713411) (lf 13624713411)) (node (lf 1013431976714764496) (lf 16845438984) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3408225) (lf 7231799293808627335180) (lf 3408225) (lf 3408225))) (node (node (lf 11208532131) (lf 8265006121918684200988) (lf 11208532131) (lf 11208532131)) (node (lf 58829979607107) (lf 128657222615126) (lf 58829979607107) (lf 58829979607107)) (node (lf 9224444022773874507946) (lf 16845717546) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 1008892084880637963) (lf 90169885884436) (lf 1008892084880637963) (lf 1008892084880637963)))) (node (node (node (lf 92918464454789) (lf 119855827861576) (lf 8191327230915257237530) (lf 92918464454789)) (node (lf 1053944578930204810) (lf 8265105207707556298792) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1531272257522401300) (lf 1035944469373550664) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2056379) (lf 5534653800828964536328) (lf 2056379) (lf 2056379))) (node (node (lf 14161191059) (lf 9060728932) (lf 8191246171619522560036) (lf 14161191059)) (node (lf 12148162724) (lf 981879283478380588) (lf 12148162724) (lf 12148162724)) (node (lf 122610379350171) (lf 8486511197877514797142) (lf 122610379350171) (lf 122610379350171)) (node (lf 3391797) (lf 8781397851398063046664) (lf 3391797) (lf 3391797))) (node (node (lf 50031738740763) (lf 8265105198911463276568) (lf 8560199085085080240196) (lf 50031738740763)) (node (lf 117111747289221) (lf 123157785346106) (lf 117111747289221) (lf 117111747289221)) (node (lf 13134550210374361710628) (lf 1130493675819008012) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3424627) (lf 91268860657676) (lf 3424627) (lf 3424627))) (node (node (lf 88255274378863047984037892) (lf 8855446047466539712540) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5436448843) (lf 16107044964) (lf 5436448843) (lf 5436448843)) (node (lf 69826572574823) (lf 1130514568150859812) (lf 69826572574823) (lf 69826572574823)) (node (lf 12080701492) (lf 8781442893991406600212) (lf 12080701492) (lf 12080701492)))))))
set_option maxRecDepth 524288 in
private def p33447 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4cf46f1534387f239129a0c67b0cfe0a0a99fc2831c3d4cf699e9339868e19ec33f933917094cf61a693358cf619fc99a533b89b6124299ad33918254c96386933526363722386d3250e194ce633d8c0b06622e6a386c34f0cf62e6c99b867b0e1a0cc4605470d8c964cdc995867d0cf62fac32b864b05fe37ec59a82f905ea0c2418e89530e1a19d42758791098a2f4439d922ca64f4c9c99bc67b0cfe2e1299ac67f03964952999c6650a661a2a998c1cf06894cb672284311c9d085604c8214a653072c1a25327a64e0cbc994833126594cbe1278672a65b19ec1a78b9aa657095433953298cf6302a993d3251bc549c60e492708353026433e867f0351367e04c867d0cfe00cc01a8d871b3e06a607d81a903314c966e09323839649e2990c1571b294c7e6e385cd1ba14c768ec8d5ca6370ae495653198ca6192c33d861b0c2e16f42d253178cfe0cfa98ac04701114c4e11c8df4a623039496d530f81f64a32934c0cf01a249a2982cd951b82067c6be529581924a5437646eb8f121baa97bd30525ee360a986c67d0cf638949038e22a61719f433d83f5081a0fec01980a6a6131e14372530782ae0502982c291051237da351c7850d454c0e33e867b1ade481c6b652f380ba08bc979530180b6032495c8146a5ff19f424c849d0a9a385a97ec7910e194bee2c285891cc54be61af8422881b19f433d809d240e0fd46c5840d1cb9317e06f8d5e98bb19ec62e8c5f0bfe318a97bc2871afd4bd633d8c0b181217fc60152f3806a01ca978ce110b12396a977c67f0cfa34c4620826902fe49be93782c2a5db19f433d8dc51ba216249038dcea5d739749638e70a5d317fc2fb8d2ea5cf013c05a52e5a5264b6a971c78b0dd94ade95b86e4a5c3017496652df8d621e2435452dd81b60a4416152db812e011405a49bf936a26fc0fd8a02a5b319fc33d8c3b0bf230da949c0630d024a4c96bc681008a011c0db52b5886210d472d469d8e521a6e064869d0d751a3e37186e90d1e1a6c350872725691a5606486b10d6a1a3c34a86a10e464ad695a8076a5ab03241ca86b50f0a1c8a969c6e90eb61c9a968c05d00be383a967c1d705054b360ee8218a4ff025c33e867b24fd4b2e1ad849d07314b1e33e92c6a59300a414152c7896e1532962ce37240e38d2961c5cd06b613cc1f35271813249c2960d2071cc14afe03980010281478e02491e28def1aac3c586f6a57b011c04152bb813a0352632d2b9019131863c286c098bf19ec6328c610c02317a95cc6c1256f1e1435a52b5800a0e52959c5cd1b714ac604880931b8d4abe3c486bea4db01cc064926d0d414ab633f8353067d4aae33f867b03ce0a0a954c227043d4a0e94186e2a54f06f40a052a580c20212951c7890dc54a8633f9254a53f0184041529d848e087a94dc09b03c20a0a8f0c3fb0cfa19ec903840f081a399472c8e7500be109c1ab83a7252e39ec2a4854d0a9e12648f052998f121c7a94bc42700be070406486b10d6a1a3c34a87330e4611142968392a52b1e2c35952938366059c04252918cfe19f4947c099032d4a360e5924ea5171b0c944c7730dcd4a1e0a08073250b1afc941c7890d414a0633f867b013609fa93fc40d07e949f604e83f8a4f71a6c37452798cfe0d1293bc6e901921a6c35c52718cfe19f493842158cfe19ec13f420d841a005c10a5275813249c2939c1dd042d49c6080819aa4df032437a926d8f121ac2935c25506a549a602680b4a4cf19f433d8433085e499673292071cdd498e33f80d30689498633f925f819e0d1292ec06524b7077c10f525780c2495a044c0610111496632586728eef122c09c469f8d3e1dda92bc67f010e033c075925586a60d02929c04b23a949460728086a49f19fc33e924d8132066a925c523091d492626e867483d707a40f5865ea48f0b54320524582fa068237fc78d0dfd490e3338391093d49069198554a47f47f4017523d8e7e11e291dc66b09ca19d291cc123246f0ba418052358aa648ce39e878d0ebd137e23184df0a4a0494248523185d248be0958300a45b117c23c522b8a321a0a8cdc5ff0722466a3bfc77f0c9148a6228863ca44f1b5439fc7870e7d1d3e3a787910da148962dd92238cd219ca910c7550eca1c4290fc73b243b1e443a7521b8b7619c290cc49f242f1cec3a3c7910e8d485616c80d48af300a40158578a42714641f6841aa42313248a6c45d08ed3ede7db82912299078e0f181e10659483e196920d8136078413e520b80c203ac1298082a4130d941f85207813a0d941fc5205826600a4108432d8cfe0cb2901c7730d8548061cf858f0b32197a8ffc2e905fd47f60f181e50cbd47ee033839ca3f3027433d83f8a3ef19ac2a251f581fe11d28f9c51f083d47c63348676a3df109422451ed81f204d28f5c51f084547a62e191e78cd219d28f2c06101d6094c04351e380c2095c04351e1872611148efc71f0f121cca260c119040a00ba1f8c09d07e112ee260864f0975477622c91db819e15228eccd6f09e635d28e6c09d06be47328ebc06706ba0e7a8eac06123a703b404351d180c20e7a8e7c06101da02128e6c40907e1472e32a91c98a4e1a0a8e3c1e704f5471628f8682a387167c8df478f8f221e3a8e0c109032917f62338469005d17ee2fd85fd019146fe0f38224a37b14b48ddc46109e9) (ReplayFast.packedGroup 6 0x6ec9cdc15b0bf54e6633e867b086210d49c252cba7020cbc33d835124ce4b2c5cd5381828a3702035c06b1bc54a262e68e1e98bb0ad402c80df01921ac435a87890f0a1bd437282c5043218742fb858118b901ae62f8def1bba19ec118931700d60aa415682b51bc2377c6f99281059e185a035c14500d637026cbc2831bbd317e0e98de28efb4e041a393171bc51b3e3c6877d0c9101ae02c80f7251237a4279842f012206ec0698069257e1ba43ad86b90d321b1436780c926c6051c0c28c5f00d6126424e819d1bce365c0ec839d06aa003a944c1bb01a219f433d867f240e0fe46f3802d093a0a0c0a38ddf0d860ab49449272a7030d1c6ee813f028a0cbc9c493391b824b2c0ea534b866228da965c091056604fc0dd80cf00b201a4965934b26c61b0c3b986e70de24afc113822f045637849b982db03ba0c6497cc28504d94b2e07b80910376033c02c867d2596379c97c8deb0ab6151424c81470d861dcc37392bf044e08bc11a8de11be24cfe31b82e2a5f306ec06780590cfa03841d9842701924c0435886b509321e243c285450e661b942a792bf0896089c117861d05c63782965c0910376016433e867b240e12ac6f4854507ba0f6c2a7855b1bd6038406486b10d6a1e243c287330d821b94222936300e24afa933c67d1725367e142926898cb0164115803700e50cd618c83348e4b19ec30d85bb0c2d1afe068867b0cfe075c0ee933e8d5b12642a785448d57160430d43399c5e4db470241458672377433d936f2732099c0a284370866499c9c0861a84cf024c6ef4145a6de377c9bf815b04ce4dfc0e581bb00b205140008d9f02820abc632414584ce4e649bf81cb0376034c06880590cfa19ec33f8145033200a401580f107f2050435f86c30f121dcc35086b70e4a01cc0648227055e0ac41108e451c9e16042cf92cb1c85099e0348c5f01b21aac6f0414580d2099c97c81cb04ce4e340ce81bb00b203243568145051237829c6c2af054e38c2133c1cb0376016413386ab0d5a03241578de28d5b4dfc0dd80590d6a1e14360814101e606a66be81a91b291aae0bb93270cf603846f58d7d24fe4e346f44267833a05dc99381cb0376016406c8145050a099c06486b10f121a840398227069e065a0a2c0d927324dfc0e581bb01a6016405286ad0d561e143c586c10d6605140648499093a0abc1588e431c9e167c1d15399839a37ba9cbc67b085a10c47308e7b272b167c30d53938b9a39aa9c8c033006a36040d48d98a71f0adc717538d8b9a4d1c6f953878c764e062cf8de6a6ff49c46d5536b875a0e52985c58104414b3e33d85970c350ce69388dab00d20ce496792f998be3782967c339259e08bc6f052cf839a49c40dd80d100b219f433f9381056617ec9b58d951bde06a407d8d7d0332023c0ce92bf0dd21d6c98552bf81a219ec33f9273042e4a1e9678dde8bf7016495f875b0dd2085c0048003250d0ce60e683390bf637ba95fc0590d4e1b1495f433986724e0415981bb00b203646be81a926ea36546ef815701e649cc94581408c0710dc93345fb86724e041598177264e06ec02c867b0c064be4527885126fe0b2c30b8c0d1be617dc2fd92b7a56e086a9bfc67f1712085456582691bbd4be60e686810cf61a142978df30c2e18d49c58deb0ac60f2c5d4460386724e0433e867b17de290c9c4868517260b5430b8df2867305dc99381cb044e08ac11a83390c0637ec9bf8e4c8c07033c113833905c608ac11a860302ee4c9c0e69373012607749c585cd25f24e1c9aa8e00a71737c43198df2a71319f433f8bef06622df297cc227045608d43018177264e0734067833905c64dcc0ee809301a21a0433e867b0b9a4e1c7358e7907ea0fe431b92f8a70f0acc0dd80590cfa19ec21b80c90d6a1e14372821d0b124e166f49383a40e379a19cc227045608d4301834727020ce49b9cddf26da376a301c0cf01b203846ed8df11afa37ac14d863705bd0ce61598177264e07340dd80590cf6180c3b98717067237bc6f8868526e637ca9c0c1cb1bc54dfe9b68e1f019e0344340867d0cf60b8c9aa86330c6e393c2e68e4507ea4be41fc4603855a0774049867b0d6e1b9c064821d0b02180c30d92671cf54df607b81bd01260c640c1936318c21b2a9bdd33918254a6e3ad86f29bf319ec33f8df9253638729bcd3791bb14db60f0936ca6f30c6471753778422078415047298d760e5c38c8728a6eb025c33d867f052e09fa9b9c6330c2d4b7e96f80c8a6e31acc064536f81364aaa9b6c67b0cfe026c14a8280a6d7055c6d5534ba69637b29b4c3190305365e06c8de11bb64b9c6be4d79806600d46cb8d7925ce36729b3c0cf05b54d9635186aca6c703dc0a0536188c214b427b535f8a5a34e20cbc0990d0219f433f82db019e039c0cb935da49e03ec0dc534d81321a0433e867f002a014c027934ca6171ae435780c9085210bc219930b1bd11c3e3c6870ea6b71dcc3785321a49e03ec93893211b554d660e58340a6af1bcc3ad86aea6ab039c14d82daa5cf025c073829b25cd1a6e34d8738a6a71bcc00793518eb61a629a7c015008a4d360dc8198a69736ac0ae8d5ea57b033c06992bca6930cbc1a7533b8d02195499d53478c6a185a9a2c4f70f261d463c68750a67b318437753258e9a1d943cc473d8f1a1cf2386c70d264a)) (q (ReplayFast.packedGroup 6 0x4ebc0ce86b10f121ccc06780d11b1237ac6be83b3016e4eae1fd8444a5f301ac9b7814525621aec96787150376016406486b30f161bb40be87290d6a1e149d493af02f60674360867d275607442a2849925f236ac6ca93b182ae050a97cc14500d64dbc9588d7d1bbe376c93481db25f14ebe6ef8ddb03b60a341364d8980d64dbc35d92cf0e2a051495881bb01a6015402693a31b114eae035936f0d764b3c1978715028a4ac40dd80d301a219f433d8df31bbe37bc9d192771bca0d7c1fc53a980d6034c94ec1df25391ce6035936f1bbe1aec39c93a1028a01ac9b792b10e2a06ec02c92cf01921acc3c586ed06324eac136828527524eb61ad8de8a7571aec0a2806b26de4ac438a81bb00b24b3c06486b10f121a8439480d303ae000c10f8227274e0ee403b53a98d7601ac1c48729019e034c329864b274a0ee49d382df044618dc2d053a7849e37c29d2c14500d64dbc95887150376016435d92cf01921ad43c287230d621e24350872901a60e542c08223044e091c03b80371bb54e8e02c80c90d6a1e1439186b10f121a8401c83ad06ae0e5403b8581044e088a9d0c06b26de05149c7d327263e3762985c5cd07cd4b3e157938e8e731c5435d814500d64dbc95881bb01a6034402c867d0cf60fd41fc84090e7238bc71082b70e32032239cc715028a01ac9b792b10376034c02c82af0192379438cc6b50f0a1c8c35887890d420d54016805900720eb403b8395044e4c2a38ac6bb086a37ca35dc7290cf6185c31a86bb084e37aa35dc7290cf6185c31a861d0c36160403592cf028a4dbc95881bb01a2016433e87150e3238b473982af0766032435d86b5088e1e141fd872307ea0e541ad8e6c8e331c5433d861b0b020514035936f01a2016433e83b90e320e541aa835b07f237a238cd2b103761c8c3c286b501920abc6ef46bb8cfa19ec39b87390f0a1c6439186bb072a03241aa835b055e4e061fc8e248e2b05146e087290cf6185c2fa82b90e2a4dcc9c08de2a72b056c0a15381877206ec02c81cf1b56056c12280f7093a01ec9428142a6e7317c6f7536b84e217cc1f153438cf64e5260ac2af0632002c006818907be09ca394cde10e520aac33d8c150c2e01ac96786410c36167c2c0814526de4ac40dd867f1b82377c6f88de70632090c1dc8695085a37a493f82a11afa0a24566469580b21a52394cc1500d619ec30d859f0b024b3c0a2936f256206ec02c8c5f1bbe378c6f88de71bde0a9c0e783b9086636ac064849d0e5130569568de326d601ac9b792ad066a051495881bb00b219ec33f8df32732032435a8dc11bbe0d443c28319182a304c39185cd26854dae95683491bc54d0e9cc80d100b219f433d86011bd2481c1fc8de706aa0d7c1ca83ad1bc94b2e9038e6aa58317349a152b5a56a39942168e6ea56f392c0e88db298bb49fc7224335a71a0aac70f406b9bba0cd46f7814500d6370229ed2b11b8e07743be406b98ba01ac33d853d0c36160430b81bb00b219f40488d97250e1df4217843327094a1e06f80e11bc218d46f54d9781a219ec33f81d703ba365a71ed2b7019137e671e85951c69317633d853d0c2e17d411782350e2b4e2c6f0406b80d6073c6ee82b31bc514f603581cf0a7a1afe35f82b5056e382a35fce1b0566393a29ecdf3259601ac0e78335028a19f433d853d1c2e392c6ea86bf1c560c6438a8431086a31469608e6a8e2b1afc71581dd028a375404881bb01a2016433e867b01921acc35a878b0f0a1bb439182730b9a39ac90383f91cc20d541af858926d6395a35fc1451baa02440dd80d301a2016433e867b0cfe0a0c01681d703c20fe47008e6b045610c43be85810b120e7c730453da59601ac0dd8059086e4dcc35f93810122032435a87850e461c546ee8c510a7a08bc1158df898a3034433d867f250d14f621b81bb00b2024406486b70ee61d6435887890dea073c1a8877d0b1214f43428c511bd213cc9c4453d8b0210dc0dd80d301a219ec33f8e451c86387c71884f3050609fc0168285074a0b0c24c85ff0a79314604884370cfa314462e84f31c6d1afe0a286bf1b814dce21b92cb028a06ec06880590cfa19ec9b993271b8a4e849588dc7263e03242e6920707f21ad49768dcf06aa0d7c3c28dcd0e464daa9d0c1450376034c06880590cf619fc141937526da00b40eb8d7b1b86023c115877d0b0216241cf8dcea6e710dc965806b039e06ec06980d100b219ec33f809101921ac435a86b70f121e143b986a10e461d6435f87151bba378c6f48ddf26e61a14279828318ca14f401481550932053a38ac0d100b219f433d867f07ae0fe4016835506be0a0c7108e070e2a4c3235fc437259606ec02c809101921ad43c287230d661e2c39786ed00d6073c068867d0cf61afc90383f906aa0d7c02c8ddd1bce379438ac58926d51afe0488437273e382c35f8e4509e6173438a539f8cf619fc34283190b9230fa93bc67d0cf619fc93b8de2a73b173461652cb80d6073c19a81450cfa19ec33f80df01b203846e08de31bde37cc6f08d7d1bd64dd493f8ddf24ef37a418c85cd09e630b23bed277043101ae0358daa8e2b09bc2f983e4866b01ac0e88daa80d706ec02c8ddd0efa01ac159823127024e7406c939f25964afc6be86e526ea1e146ef871506694e7e197813f028a07529cec2310566) (ReplayFast.packedGroup 6 0x4aac13f828303ae078495b929d265b185c06a8635258703a415252b78cfe026c33d8283005a19f41fc529d80b219ec7338e111bfe038421482b304564a5e30d85810ef94a1e18c8145871205146ef92778ca6192c33d809b2556185c30d86310b490516279806b0d0219f433d867f1bd202741fa83f907f600b41aa835f0846027c0a2817905061ca20bcc09101c20ecc94b41458cf619fc15580d50506039c70e406b8cf605140bc80df01b203840358dc91af6374c93f9347274137de33d8617268638d431a8e5c992b39ec24e8dbe98bb363c93f8e70985f364c93f8e749843392c7238d8709e63172394ce2b1b06389c279927f1c4909c670e86351c4d01ae0bc80e101b2037c035936f0cfa192c33d8de11bbe35f46f5927f1bd209c46f985cd0e520cbc9b984f3192a01bc9978a888e5305e406c8d7d01c237ac93f8de900d64dbc6ef82711be6173433e867b0cfe378c394831906b230b46f283d9082a3082394c17901b235f40708deb24fe37a4035936f1bbe09c46f985cd01be378406181452562034c6f19277063237bc0e88dab01ee1ca494e8dda8e53016401b81db26a609ca138c1790cf64a1c30b417980d6051433e867b02f209c46e7920726864e8238ac319031109c638a872903a609c40bc867d0cf619fc6fb8c2f1bce481c9968319186230b43028df2985f37dc38a806b02f21ca40e98c5f03a209c40a2936f256206ec02c867d0cf60324359878b0d921bb43978df31bce481c61780f7031235e618c8de2985f36cc6dc8c1526151ca6035936f0e2a4e5438a806b0e5205e4617827126de4adc0e78df3028a01ac9b792b10376016406486b30f161cbc138867d0cf637dc6bc92072586002c07b930b1b714b0e33d867d1af2481c6fb814500d64dbc95881bb00b2032435a87850d821acc3c5872f04e236ac6f4815b2616050c24c80d306aa0e7295bcddf1be6378c33e867b0cfe0c646f38c31185a481c959c685272549962e68c1526d5393e6de84f31b7133ee73d84f30e7109c60bc806b19f6074c62f82711af24d0c9324c5f98be0abc1588e432686393a62fd36f1c3e388c9a192ce84e309c467d81d103a605e40a2806b26de4ac40dd80590cfa19ec06486b30f161b2437692b7240e4d0c6fb8c5f0306002407b8273256636fa62fccfb1bee0c6462f52b79b6e388c72180f726d109c6138871524cb4e646f9427199f6074c035936f0e2a09c46dad2cf274909c667d871502fa06740bc814500d64dbc95881bb019e034402c867d0cf60324359878b0d921bb43978df71bce481c6f98c5f1bd230542e683e304e20fec0518285017635f26bcc1791bcd33ee6f781790cfa19ec2799384985f19f433d8c2f0c0639849cb92ca985f19ec30b93430c6a39842148e5c8e7319f433d92648e2b05e403586bba686379a303c67d0cf6390c725920709e639120c0d30d09e638aa0bcc14500d64dbc95881bb00b21aec38a81791bb2371c6bc82b1019105e633e81790cf619fc0c08c2d18624adc35d83890e52194c3258df30c0217e46158c2f19f6168407b8637182e0ecc6dd41818e72317c38a86bb028a01ac9b792b1037601649d192c301ee36d20bcc179256e1ce438a86bb028a01ac9b792b1037601640c093a901924e9c1c4867d0c9619ec32a84c30c0e37ca9d4d2b7028a01ac9b792b103761acc3c586c9030a03dc6d541818e2a1aec0a2806b26de4ac40dd805903024b0c9d1d3a301914e9e0e993a59c3e0ac472753a380d64dbc9cacdf30562377a961c6b50f0a1b0495b8739272936d695b871500d6034c068867d0cf636f42798db907f21c641af8db4a56f1ce438a86bb028a01ac9b792b10376016409f81cf256e387c72782b101921acc3c5872f27464b0c72253a3828a01ac9b792b10e2a06ec02c87390d76393c70f82b10192034c068867d0cf60fe438c835f1c8105e60be817919f74e8c0e986bb274637cc0e7838900d64dbc33e864b0cf6195426193a50c0f0ac46d78e2b093a33dc3038cfaa74b4e8c0e7806b0e721c540a2936f256206ec02c80c90d6a1e143609395837601649b98dab093a4e529d1cde30e731c5435d814500d64dbc95881bb00b24b3c06487391af14be606780d10d0219f433d80b50176006402883f90835368612786389af31c5435d806b028a034c068867d0cf64e841fc871906be373239cc06b26de377c6bc8739028a01ac9b792b10e2a06ec02c86bb259e0324359878b0dda1b2439480cf01a60c640c1800b001209b414293a507720ecc9d38e73044616ec16f4d8987f60fd26bcc14500d64dbc95887150376016435d92cf01921acc3c586ed0d92033c06980d1033a35e46c493051bbe0c649d18189001203d41368da1050a014405a4d899af2067439c814500d64dbc95887150376016435d92cf01921acc3c586ed0d921ca406780d11bee0c649d48189275e002c0048d8904da0a1405a93a5076636326fbc06b1b3f4dbc6ef4d79833a0514035936f25621c540dd80590d764b3c06486b30f161bb439482b902fa4ea49d792f9000600dc6bc8df71afe367c13652f98e720514035936f25621c540dd80590d764b3c06486b10f121a8434092f90ac607449d98deb1b5636541d9815700e94ece39c92f90a9e01ac9b7814525621aec96787150376016406486b30f161bb40be87292752))) (q (q (ReplayFast.packedGroup 6 0x481c301806b00b219fc06486b10d6a1adc3c487850ee61ccc39187170c1a1ca43428337185e30ec93f91cd252e0a846208ad3057e38cc60f83ad1c6930ee1a48e38985f19ec33f8c3f0cfa481c04e860300b210e431e8c410bee189c71a83b310db4d4c1cb83550a5a4eac1fb47298c060abc02c80c90d6e1dcc38b86b50f0a1c8c35887890e661aa433d867d240e399471f87291cb24e5a394c09d0cfa19ec61786f9851236249d1460d8c06016406486b90eb61dd435b87730e2e019433d867d240e01ac33f92870df21a1461f8337068e18342c085f704463684620460d80ca194c325867f0c1a30ec30e85a1272a093c073925b05460b7237cc06b250e180c02c80c90d621e2435080650cf619f49038e651cea0ecc37c8581044a088c0ef82271c0a00dc03b46f980b2032435a87850e46027433e867b26a60d541fc433ba72601ac19d80df01c21ca4307d2871bd50cee0c08145067637cc158867b0cfa4e4c903809d0c060704048805901921ac435a87890f0a1ccc9d493b3276a183c43691cd07f20d5438c86f88c1f180c04881c11be60ac402c80c90d721d6c3ba86b50f0a1c8c35887890e664bbc2c4932d0bc2183a977c4390c7a37cc158809100b219ec70486271aae08fc97753b58e460ac404e806b0cfa19ec2978e5910da473494b83f507f200841aa80d50df2113c30085ff1a814ece9568e42a753051430180910382060419d8df30562016406486b50f0a1c8c35887890e6619ec33e9393240e01ac943886d275e02440e082b100b203249d48ddca75f19ec33e92071cb2379a9d4cde70d721d6c3ba82b10b124782943c09d0cfa19ec943486d80d619fc1a28e46867705149c981810382024418c833b0d0a19fc33d8c3f0c9619f490386530b4e30ec2fb8c4100d64a5c31e86850cfe19ec61f864b0cfa481c32985a7187617dc620886d013a01ac34083f507f2035494b93a586be039c21147198b12377219dc33b01b20384617433b9c360774157867b0cfa481c04e860300b2032435886b30d6a1adc3c4878b0f0a1dcc35087330dda1c8c38b826d067638fc38c828906be364c20783f6867719ec33e92071cca0274301806b0676396473a928781de4a1c1fc4e5980b20ecc04e867d0cf614dc2978393088a0d541fd83f68303060495b93929aa719ec2fc85ff25b205f4505418183024b0c70f47298df649fc71c471980b2386c7328e3f1cb208bc01c83ad00ed06069c9809d028a180c0e0809100b219f433d87291aa601949b78181259e03249d291cd1c421c641fc53a78cfe307a9d2d36f1c4e0ecc30180910382016496780c90d721d6c3ba86b10f121ccc71786850cf647842c085831c5a4e9431e8e1d0c4e355c2f28446a74b01949d0c24f044547869d0860e8e530274035867b0cfe035c06c80e10e520a0c00f80d49aa7051419786bf0cf619f49c9809d0c06070404880590cfe032435887890d5247846a98283005a0fe29d1c0330151354e34281450c0602440e0832f0d7e016406486b90eb61dd4325867b0cfa4e4c90386530b4e060470385891aa64e862f0860ca3c30274048806b0cfa19ec33f8e2f04fe0a0c142802d03c20fdc70283fb23c200dc0548d92a72f0d2419b53958cf619fc61f86530c960b8c620824f0bee168461d539389e637a29c2c6a30ddd4dce04e867d0cf60fe4010932fa65e185a0a2c1451bdd4dae11a877c9b0b109402c835b1b094d4e02c8d8587660e5237dc0df01b2361237cc0590e461b941ca83ad1c1a38cc0ee822f04310b16399844684d70774117877c828b13cc0e0809100d6016433d867f028a09ac30b861b0c3a18d4318858102f24a5c7228e251c6e39b41a080df054e090c1a382c50df21bec3c2875b0dca1ae496680c91c2210cc9a18e5aa52f19f433d929684d70514135806b0d0219f433d9353013a481c1fa83f900420d7c06a842301ce158c9b5937327030ecc1d68e52a6e719fc60f852f18314d4e0a29352a58701ac93c414589e601ac33e867b028a185c6f49297813a0fe4010932e82f319ec33f809b0506007c96141458cfa19ec0a282af02f205141579372828b13cc0e080910cfa19ec94b8145013a00841fc532f8cfa19ec04e932f07e94b0e33d867f013609fc14180d503c24b0a0bcc09d240e0fd41fc83fb06aa379c0bc8deaa6e713cc0e0809100b219ec73380e10852032435886b50f121e1439987230dca185c30d861d0b024cb472d93430b2a3844736823525994cb621480e100b20ecc225852d072d4a761c98075093205540a6414589e607040489297256e051498652978cf619fc712809b25560a0c0eb81e1253909ae0bf826b00d619fc996867b0cfe0c6494b8e2b26d3007c00d828284d709ac035867d0cf6185c9b4809d07ea0fe4228928780420352135c67b26d2027433e83f50d020fe41af842306aa00841fd92b7240e4a1c03580d501ce02ac6ef936b04d6391c98d8e38a6d7181c98d8e34a6d34a1c9a9c4f326a54a1e279867d0cf619fc18c9287003e006c010828327014cb61a28e4aa52f0244035867b0cfe0c64715809b255609fc95b82831c2e39ac0eb81e1056638041159297265a39c294bc0590cf60384212929684d705f41d9817904d627b29a9c06b0cfe0d14722532f88a20352943c4f302fe0244035867b0cfe0c6494381810136) (ReplayFast.packedGroup 6 0xabc04881bf00b2032435a87850d821acc3c586ed0d621e2439983190a56192c33d86db03ba09cc1ed860b18ba1a546bf86130c3a47bc6c4855b0c6219c26c4d2eb1b7535fe02c85810efa08bc11a8df898bb39949638dbe8c1706fc048860a8d2b016406486b10f121ccc035867f0d2a30ec7328067103230ba61dc0590cf6185c30d86350c6616049b58e728d2b19f403585490a9e153433d91ef088a18741e486171cee12ac73245c982f60abc04881bf00b2032435a87850e461acc3c5872f0dda1b2418c814500d619f434a8ad30a9a152424c8c210b920e4a610c3b7076639a42ad8e668b931bb4048800d0b9209ca569c319055e06fc04892648eef186c2cb86408d2b1a546f446f98c2e186c356c6330b491a560bd82af012206fc02c80c90d6a1e1439186b30f161bb43648145182a1a5431346ab876e39da34ac06b00b219f41d98ad30725189e03580590cfa19ec2a6854909320e4c1cc83b70b02186c73a855b1ced07fe02c867d07660e4c356844482f706fc0a280910cfa19ec33f817b013a0fe401681ff050601ac1eb930d086a109c71793731c4d07fe33e809d0cf60fe4016867f050619f403585490a9e027433d83f906be0d541fa83fb07ae01649868e2103fe0eb438f87230f121e1439986b5088a03247139373259d05ee34a817b086237a20bdc695056e06fc0a2809100d6016433e80c90d6a1e1439186c102f64dbc71282391c464b1c6d7854d01ee1264255814302ba38a211cd36f06b607fe03580590cfa15342a4849907260edc1d9862682f71a5415b81bf028a1aac0bd8239028a06fc15b809100b2032435a87850d8207fc36dc06b00b219f470792c71b5a153407b84990956050c0ae8e1483ff0adc02c80c9013601ac340867d0cf619fc13f8283050a075c0f081ff0a9a15240bc860c83ff1ac43c486f50db60adc71a8dfd045e00dc0ff85e9058508e604d82b7012206fc02c80c90d6a1e14372867b0cfe0e2411c8e1125e21be471b423981220164064835b030208e470446919c2a156c709423981361acc3c586910d621e2436d86a10122016433d867f04fe0a0c14280170052075c0f08df5006e08e4007807303fa01dc07a815505e60edc1d68d991c2a1ddc706418186b6016406486b50f0a1c8c035867d184105ee04d809100b203240a2806b0cf619fc9b6937504fe0a0c142801f03ae05ec61781811cb530be340867d0a9a152406a84ab01de159a0c0c6b30f161a4435887890d52024402c8dfd1b1600dc0c0417b8122016406486b30f161a4435887890d5230bc01b8c3b1c2236041ad817a987701642c4822b0ef930be359878b0d221ac43c486a9012201646ff8d7f06b600cc0bdc17b01491aae15b8091037e016406486b50f0a1c8c035867d1c4a381c6178e23258e1aac6d74c2f80d6016433e835b184316241cc8ad38932153234ac1450d2a37ca355c54d01ee126498043398d6a1e143728e2f01364aac70d832f0d7e016419c822b03b2085a34ac1bf012201ac02c867d0cf615242a786ab26de4d0c30b861b1c462b4c30e85970d2a38b438f872307721e243c287330d6a112c06482ab04e11aae33e806b0a9a06fc30787170d562b4c96384ab10da381c7148e1d1b5e057411785fa95a72b4c72d8e23084a49dc72e4ad3871210b42138e2524ee399a38bc2ab05663822355c06b0c1e06fc04880590cf6032435a87850e461b9434a8ad30d561c5a569c67d0a9a12640df8091258e21b43058dae90db19ec30b861b0b2a05e4320471780b219ec33f8e0f1c4638d404d86f9850608bc0eb82188d2b19f4035854d0932016433d8de906b61aac1cc46279c4e156c714460f8cfa15342a486810ca6192c33d86170c3618d431985a50c1b12ac2b3460b81ee4c021ecc60b012206fc18c83d88c1703640708c5c87b339ec15883d90cf619f49038e61086a027402c80c90d621ad43c487850d521b94305860d1c76183c3138e7124fe1be46c746278cf619fc21c86270c7a31043008c3c8c1f016406486b50f0a1c8c359878b0dda1a541ca8227047200341ab8e0104da395c0ef8057050a083a306c67b0cfa481c1ec8e7b1cc210d4158805901921ac43c486b50f0a1c8c372860b00ca1acc3c586ed0e6601ac9438e710c1a4d4c2c08583274239e2306c2b1013a19f433d8355001a0fdc13983fb274e17e4223460b9cf60ac473080591c2e07742c4821c87b319ec33e92071cc20eb41d98e57239a39c20a2c1451bdd0cee70b8e7b0ca6192c33d867f1cc2169c19bc589186d06069d180a507b205ee0bd800e828b0514035939303020cec19b860b01b20384610860f2559182e0c0814527260cec19b8df30562027430181c10122016433e867b01921ac435a86b90f121e143ad86a90e661c8c3ba860d255a38c4303860b0df23082305ce590c4e1c5c305460d828a180c0c093930c1a37ca38bc09d00b219f433d83b30e2e17dc61747178766027402c867d0cf621b2306c06b01220704158860f0cf619f49038de700b2032435887890e661ad43c287230c1a027433e867b07661c5c5698c2f8896111c29683fb07260d541fb4ad38cf61ca62fb8cb08e2f016406486b10f121ccc35a87850e46183435c875b0eea4782306c06b275e183a19bc1c101220c64032809d00d60cdc06b80d4866f0abc132867b0cfa)) (q (ReplayFast.packedGroup 6 0xf84431818704da0fec051819d050a02ec6c941898d7e0514035867d0ca6192c33d867f0b4e37ec0c4858911b2349c6158d2b06321a142fc8e2b1c0634a20c4c6b30f161bb40a280910cfa19ec33f8339063207745668c2c830b01ac33d81ff0c2e019c31a8e031c26389c15981dd187500160028185084e10ac2128da10e7106160c48e0b000a0514048806b00b219f42a685491b4212642a786bf1be637d433e86530c9619ec1c483b3030a16242d3871f1a56349c3c485f90e66112a390c7210e331e2c3974189800a01ac0c484270856109430787388313001421c806b0d0219f42a685490c1e1afc3068188888b026c06a41898cfa01ac2a684990c1e02440df805901921ad43c28723030a1acc3c5872f0dda1b2435887890e661a842a4854f0cf6383c732860b1b6e12b472f83c9088a0fec0c48e5b0d6f02741fa4189828a02446fe84012616362c9ba8e22830b01641d98396800b10e40a2809100b219f433d87190a7606247258e0b1c86070403392071c8a1adc35f8df301921ac435986b50f121e2c3c286a10d921cbc360818506aa002c006800507920e741cf8e4909321604258877d1b6601c40a146b780d619ec30b861b0c66380c2c08e4d1c3e0f2c1568e328a7719f433d8429084a31420c4c719028a01ac6c886bf1bf6377433d867d240e02440df805901921acc3c5872f028a19fc0c48e050a760c646188e0d1be514ee35b87730eb21acc3c5872f037e0514048853b067138160338091037e016406486b50f0a1b941aa800d1b1f0e7c2c0821c83131acc3c586c90d621e2435081bf028a024402c8e091b1e0c640c480011c0938369858e149b1f19ec33e92070d661e2c397814501220ce47068d8e9bf719f4329864b0cf619fc7308e650b4e1a146958c311a5e238c2fb83191a62380c7114d91828a01ac33e867b0cfe07fc30b861b00ce481c31985811c0637ec6c88e191c0e0f2c7004d91837e0514048806b00b219f433f82b301921acc3c5872f1c660f2c7368e2d07c2100418c8d9110c6039c06a4e338462388602c80c90d621e24350807700061df26fdcdfb1bb9380e33d867f013609fc16880d49bf700340df809100b20acc064877d0d6608d4115878b1cda380c36486ed182a4db47164185a6160f8470f840126ea361a002c67b0cfa481c7228145012201643408355000a002c1ac8077030a3904115819d1bf6015c973841f070538563428e6a8a7710e4340867d1b1e1a1429d843b07c232f49869375083d363e7358e2b07c24dd42008d8e9c1b1a1464b4e098d621e243508059000a381611880769bfb06fc0488059000a305403b8e2304564db46fe4719828a024402c867d0ca6192c33d8389084e0ecc0ff86bf0b4e1c647258e0b1be607042c480c91a56349c35886b50bf21e243c287330e46112c29983968e330e240ff86bf084e024402c81bf0e320322700c319182d1c6621383b3071207fc35a87850e461ac43c48733028a19f433d8df30e3202741fa83f907f60d5422392e926a51c6621393ad0e324d4a1cbc38907260e5c1aa835b183a4bc47374dff80d64a826face43258e12ac6d98e4901ee06f40ae8dbb81924ae40a14da1887219f403585490a9a1a0430681fe9b1b0d541ad8c1d1ccd05160358145187b19fc1a28de29873039c6bf4aa1884e19ec30b861b0c3a16045504691886a0e2433e806b0a9a12642a480590d220d541ad8c1d25e230841cb4c1d8cfa47e2348c4350cfa01ac2a684990a9201641c98399076e16243484aa1872e477c225440d95422a943008aa682f705ec61f85ff187905ee33f92d9187105160a2806b0cf619fc0bd80d701be03640708de115a60c646be8097183a35fc2068de91bce019c3388df31b1317345c24c1d82f603640708d7d012e037c6f08ad30632035c0358d7f183a49fc6f54d7f80ca035260ec3890ca6192c33d867f03fe169c6f48df31bba173419b4ad39bbe4dd46be46f99b1a4dd471345c99c5e4dd46c941ff8ca6192c33d86f882f717240bd81fe959b179c13641ff8cf619f49c1417b83fe19f40a2806b0b9215240bd867b086a109c6f98acd0d5a4dcc3bbc7770c2d2b3604e867d0cf60fe41af802100d615241fa831904ca0cbc33f867115a649fc2ad844d05420d446f08c5d183a2b3415f8c0e98bb0edc1d68e5495a70abc02c8e131c72394c1178039075a01dc35087890dc649ca0ffc67d028a01ac2e485490a9e153424c809d0cf60fe41af835507ea0fec903817b055e06fc048805901921ac435a87890f0a1aa4399872303fe394401c86ad1c6a2b4c206828901512b4e1df84448d5b027433e867b07f20d7c01083f5250e035407391ea83ff01640ff8393076e0eb472a855b1ca517266f4817b0b920c641ee93368ce3194c325867b0c2e186c61786ac8b9305ec15781bf028a024403580590cfa032435986b50f161e1436486ed0e5e1b042e4867115a6396c9638db90a9a03dc24c84ab0286057473446718b9205ec1578091037e016406486b50f0a1b0435887890e660514035867d0a9a126436d86950ce2182c72d92c71b711a5633e806b0a92153c33d86170c361a542cb93868db719f4035854d093201647328c5d095603dc0a1815d1ced1a5615c867b1bee4d0c30b861d0c66112c1e58e628ce319f40a2806b0a92153c2a6849902f6) (q (ReplayFast.packedGroup 6 0x5e403581ff00ce485430146718cf6185c1c4867103fd1aae340867d0132025c04e8d7b083e22646e84671800a01940358d7f242a0b5c16881971b81183e24e93b08a7b0acc7034179800a01ac340867d0cfe05e429dc2351b9505e61cb800500d61a0433e867f02f20cce6e9823581324a440cd801d01f61aac06a4179800a01ac340867d0cfe05e411a93430d5a373a11ac67b072e1be430b86330c36160430782af04ca001499380590d0219f433f81ff240e14ec04c80971b8a37446eb841f084a0f6c11a885911560ccc29e453b8cf619f41cb86f903fe481c03381790c2e18cc30d85810c1e0abc049800500d6016433882710a76032435887890e661bec7088e6d079638ca37dc61d072e1be42fa8005264e0f6c22383cb271505e633d83970df2185c30e861b0b02183c1578093000a016433e842707662a8413880c902f21ac435a87890f0a1ccc391932d088e375473583fb01320fd237cc0e11bd51b6e01a81570d774aa4039460f872e001403586810cfa19fc307936f1b8e1ab604c9291033603ec6bf86ab81ce06e234ec3930c4f4a6435042c5800a01ac33e867b0cfe372c70f80990589183e307800500d619ec0ff861b0c2e019c1c485810b2a380c9868e271b8e381c7168095084a026415983cb185e09c4719460f81b2038437c42c5a592066a0bcc005264e0f6c0bc42718386071c6de92711ba905e604a83b300b219ec0a280c90b021ac430a87890c3a0b120a2c059012a1a746c24005a586183c0358145000a037c06c80e102f209c406b867d0cf6189c6c38df3012e49fc72285cd11ba035234ace0b1be619f4329864b0cf6169c72185891a4d189e33e806b000a035c33f81450c1e0c6443186268c1f001406f8de1000a036456942718cfa19ec33f8e391c8e39d437c8319047230b42e6827082f301ac3078397000a038406f81791c620c6433f81450cfa035c37d80970c4f217c06a460f800a038406c80df028a38e472386f9063219f433f8b7c800b00146ff8de3028a0014302c3510c074e2493344b78cfa19ec628417982f238e21f2c281050a49ba0bcc1791c390f8618c8b7c87b319f433d92c4867319ec3bb415d9c7612746d8400b8cfa19ec6988d2d0c0234a2002c14500d619f433d82b9000a0194005815d067237dc3018df3086209c407780d511ce1814470433982ba0e24216843304e24a1c1cb92b484e319f47388e670d5a15220aec67d084e10ac212853b0e7215249a186ad1cb5002e03588d900d619fc1a2800b07ca00149b7806505720514048806b00b237dc62f80c90d6a1e1436083d902ba0ce413843d99c8e37cc07792870d550ce633e867f0c1d09c633e8e2f1c3e389c34280ef07c108e633e867f06321a14618400b80d619fc1a283e5000a4dbc0a2809100d6016433e82711b6a032435986b50f161e143978723096e0ce400583d90a921ab411c8c2106b62b34313433981220164002936f07ca09c46da80c900ca0514035867d0cfe0ce4307c3191862218c34280d501de39d2138c2b900b219ec30b861b072e18cc13885811c8e363473982af07724b5225bce1f1c8e37cc9438acd1c890ce61f2800526de0514035867d0cf60ce47138685250e34bc2e38e2487cb01ac46c806b0cfe0d140028065028a024403580590cfa19ec60a8c5f01921ac435a87890f0a1ccc36083e50d2a05746f98e4b1c86481c617860f1c8905769b78065028a01ac33e867b0cfe1aec2a685490db61ab40ae8319185a218c2e68c2f1cb5057624c80591c4612dc2558daf1c5203dc0ae81428d7719f433d867f1cc238ac73d920706324e747354695a6861a5473043e5812201640028c1518be0324359878b0e5e4dbc0a2867d0cf61aec61283e48d771aec002400b8d6a1e1439186b30f161cbc364800526de0514048806b00b219f41ec854d0a92126435683930472002c38a43d9828a024473d8e2b07b22b347354aa1876601ac02c867d0a9a152424c854f15413096002936f028a19f433f8df30d0a30c418c8dde982b30546f148998802226260ac00526de0ecc0a2867d0cfe38046ef4acd86b64c2a46dcd2f1a3614cc67b43ff8cfa19fc6188c290a6630921f2ce1f1c8637cc9038e450b9a0ffc1f248d9837e30f211cc6b50f0a1c8c9b782391c491d660df81c11c950016035867f068a00120c2c2ad24e5001600281851c8e03bc0a2806b0cfa19ec1cb8df30896390c03392070d573914348c0d50c1f19f433d809b25122382225cdf31c1619f4329864b071216242d388d911b603521cbc67b268d0616002814500d619f433d8185072e183c6f98bef0c0a2faa1cbc67d0cf60e5c3018e7b086a10c49658dfa872f19f433d81ff0c2e481c31a8e71085e399a0c2c185000a06fc048805900d6183c35f80c90d6a1e1439186c1072e1a4433e854d0932182c6f392c71b550e5e33e806b0a9a12642a480591cea1b6c2ad86ab072d0626167827e830b06fc0028145012201ac33e81850312385c7098e1b0d0a03bc47183e191ce03520c4c1bf0122016400281850d7e03240a2867d0cf619fc0c48389240e0f842258319185a4acc618444b80ce01ac2258e711c5603bc222444b80ce0514035867d0d0a239c06a80ef1bd50f860df809100b20324359878b0e5e1bb436481450cfa19fc73a83390e7203bc18c81dd182a) (ReplayFast.packedGroup 6 0x14035867f000e0f646e78e0f01be49c40cd822f01f60fd2003c179028619ec33e809d00d619fc0038145833600ac1fc40078e2e05141eb800500b237646e48dc525da10d406f822f183a0d7c6e683ad1c421a3c0038218828b19ec33e9207000a01ac02c92b7183a00ac1af924f1b9a37246e78dc52562371c01c83ad01be08bc03b86a10f121ac437180c9259a109c2c085871ba6184c3188dd6828700149938145042a4dbc35692710a76051410a936f0d5a19f433f809900d6066c07d802902f20cd493892cf02ba01640a187391b723694712803502ae024c0c093990191060603280590d621e2435086ba8287051410a936f0d5a19f433f809900d6066c07d80f1005600a40bc833524e200149938181259e057402c809502860a640644143800a4c9c9b782c500ca016435887890d42050c2e686db1b35050e35a87850d821ac43c486a100ca01646d38e65006a055c03981430486126473e859b074108560ae814502f21afc135927106f605e40a2815d0d7e09ac33e867f013201ac0cd80fb066a49c410a86ab07b108560a286bf02f205741358333042a0a662188df2842b085414280950cfa19fc04c806b033603ec0789291033a0cd4938805901921ac435a87890f0a1aa435086c10ce20f9416193911b5a366405281571b0201cc14c93128587025402c80c90d6a1e1437286b10f121bd41428005264e08bc16185f704350f9602c8db1260e3672199c67d0cfe0264035819b01f603c4015801d24e21bec38a426b800a01ac6ec86ad1b9237446e78dc5012a10c413581c304e24b1c6d4426b845e037c04d8005264e016433d867f01921ad43c286e51c7a085c2fb81d707c905760a28179000a4c9c0ae936f0d5a49c419a853b0d5a19f433f809900d6066c07d9271259e0e2495a805904d60ccc7128db91b4a024c01a815701921ac43c486a100ea30842a443338cfa19fc04c806b033603c493892cf000a4c9c02c8095058a032435a87850d82153424c9321028509ae356867d0cfe0264035819b01f603c49388389256a0014993805904d6025406486b50f0a1b0416283330b9a32549d88da6866701646cd860f1c550b161998dbe84d701647128db91b4a39ac0498157093a36ea0c0ce371c3a173471f415d858a49c41bd8179028a1afc162867d00d6192c938833507124ad432a815d0a9a152425f855b09c64c844a183b3184239d47098095030105760a286bf02f20b1404c9271066a19f433f806b033603c407d8389256a016437c80c90d6a1e14360826b028a05e435f82c524e21be433e867f013201ac0cd80f1066a0e2495a85a502b91be632a864b0712130c32985a7012a39bc6dc8e6b25e2127446645a5845e01646f985891c79057671b8db102ba0254980414582f20014035867d0cfe05142d2806506724d0c6e780992522066c06a80fb0df116960bc81450e3e0264938806b25220cd433e867f0336007407d85a487eb36dc1fa8da28b4b1c5c035867b0c36185c06a86f90c8216a42ca8df91c1e0dec6db85a51b451be634086f88e3f00146e8800500d6373c43685cb9b8e172c993414582f201ac340867d0cfe0b1404c92910336007407d81450672035437cc0e903710516162817902891aae7088db91b4a169611783f582ae17ea1bdc1c31b550cd606f8de084d736b46cc92ff2761051633e867f013201ac0cd80fb0056005400e802924e20e24329864b0cf6195430d86172632035414185810b4a035c31881450a9a152425f933b09c60e1499093811285051638b8389000a192c32a82710986051471b8e111b7239ac117849d1481051602c8095085a05147138e1304d638e2162c0051b8108d69c683351c3905e6002932700d619f433d867f02f208d46e58df30132066c01592c1058a08d60bc806b0d0219f433d837b26de08d435586ad087202741fa83f9274a35fa1bdc00500d619f433d867f06f61be404e92070e3b0fe46e7802b03351be61bd81790d7e01ac11a86f88e2b01646df8e2f1c3639940e181dd0ce21b0c3b986e71b1d1bee00293270b9a377a37cc005264e01ac02c867b0cfe373c6ec8dc51ba21ab403380950862026c9b6937504fe380c6178dc31af603541388dd503b208ac06c82c90d0a1df42fb8aa686f705e4002806b00b219f433d86f90a9a126437d83d7013a0fd41fc83fb00560d541af924f1b9a37649768039075a10d41cc871f0f121c741bd80050bc64c9a37dc67d00d61be42a6849902f21afc11a8389256a001402c8dd91b8a3744356858906b64db41cc8dc30e4e0764115875b0dd2086237cc64b02f2194c1c485a70d7e001403580590cfa19ec13886fb07ae02741fc802b06aa0d7c9278dcd1bb2375497683ad086a1a141ca89050e461e1435a80c901b21be493f8d7a8df705e403586fb046a192c32983890b4e00140358dd31bb237146ea86ad01de1a142c4809b1206035237dc179000a09c435f806b046a03841c492b5000a37646e28dd10b12051211ac6810cfa19fc11a46ad800a4e3a355c005264e01ac6e98dd9250e4c7a338c0591b7e4c1c6d3453b838636fc6dc83338b9a36ba0cbce2f0b12381a0bcc00500d61a0433e867f0a760e5c002806b0d0219f433f833302f20e5c00286ab0ce21ab433d8617000a01ac03293431afe48546e782d705a2065a356c67b0c2e))))) (q (q (q (ReplayFast.packedGroup 6 0x377c18c81dd01c61acc3c586c90dda09b414292db028e06740c3818301ee393a071cdeb084a03240718de0828f03949724007800e3702050c017010d001e6f18de9000e051c05080d10ca6192c33d867f03120a0c016815d018d06260038188847317349bd41ff80ba4df20c4c67b0cfe377c18c8df30b9a4ce41a78c1282bb08e42d191d0800f37a4050867b0c2e0e5c06886810cfe001c9ba827f083e0b3c0da860302ba05f4121400781420e5c0a38091000e06046ef83191bba077402e867b0c3616041cb80cf01a61a040ae821d08361b941ae80510f0a1bbc13680c7050a4be4042839d09be0e120c0c681083e377c18c815d8cfa19ec33f8b8516fa0f6c5bb41479bc6192c05081ff0ca6169c068867b0cfe06040a381ff0c96194c2d38681031205749ba81b5000a09ac1388e0f1ac6160c0ab8e1884e309ac063815725f509ae33e867f17062fa40be89d08313192c32985a7000a1a0433e867f1aee386c73281571cfa161c5c18be926f205f49ba81b513a1051e32580a103fe194c2d380d10cf619fc0a381819cde4bc45c18c03180e0c6419885f91c4a2e640c48c04828f07fc0a393751be6057633d867f03020c646c441478c96194c2d38df31bba1a0420f82c3053105162798dee8143001433d867f0142026c141801f028a09ac6ae41458cfe028433d809b0506007c002814504d635a20a2c09102ba19fc050867b01360a0c00f801704fe0a149ba936d04ca06fc1388389185e08540a282c5047218e40a38e6d1c2239bc73384b70c4616143428d54828f18e4340841f028e0cce14c92f50c0217dc606423981d6007c00b8238858b03ac0cbc6530c96065a0a3c67d1cea172467d8146828b00146b780051aee10c46b1805d02890a6633e867b05322fa2161c67b0b1239746c58401178218045e2429998060f6c5df42718cfe028433d809b0506007c9b6937504fe0a140ae8091037e09ac95a92d1000a35bc10a814484d703ac06a42438cfe275c4e183311389085607780d482bb0574050417f893a32e20aec67f0cf6026c141801f1c06185a0a3c401177105160028d631ae235846ac82b3007a100406e8143a5be02a2050c6530c9619ec33f80a102864e3c0df81bd0eb239147058e1f1be636cc96385cd0b4e390c34a858902fe30da0a1c1451b96070c13881431b5105160df81bd0eb236cc0a1d2c703fd028600392b1000a050c0a2938f1bbe05740508d691c8a382c6f98db301d6173407b805d000a35a41c480670cfa19ec33f8b8517d605f430389d30a9a4b5c24c81470d861dcc3739273044e021a050c0070cfa19ec33f8319014238446dc8e6f00ba077407b8b89170a1a143008e6b043a153437484990eb61b140a340a1800e0c6410a80eb063219f433d867f102a20645be8b8507ba13cc16285cd07be03dc70d8e7b03ba153424c860b028e1b0c36087730f0a1a5c37886cb001e09b40c1803101420a140ce80b51b2505766ef81450c96194c33d85a702ba39147058e431be616242e68c0282bb192c0a286530b4e377c9c7867f0632057473792f1170505766ef8145271e0c640a1815d042a03ac030867d0c9619fc32a85490a9a12fc2718085008e011496b9305138508e612c8086842b001433d867f1b1235da0cbc08704b2168a0c0ce2f0ca6192c33d8e230b4e065c2e38c02828b05140bcc5cb1ba105161cb86810cfa05140ff8067071205e42a4860d0a9905e61cb86810cfa05e407580d5012e107c0c08e450c0e391c44c8d86830319fc18c881882f3001433e867f1ad24c741f04145872e0014340867d0cf63594712806101d6035404b88471066107c1ed88288287377c0a1938f02f24b1c1c4814501d6018c0c08e450c0e1a446f94181a58e0e249c78181042a4e7c25b4215863203ac031867b0cfe173443580d483030c64963838901d6018c33e867f19f6218c06a41798c96194c2d3814501d619ec33f81811c8a382c7218df3089616242e681788303192c32985a701d6018c33f83190302384472d8e6f0b1221a406a41818632192c32985a70d0219f433d867f02ba15242a684ad0ace055c0c085cd186e4bec70785831c31060632586530b4e19fc70d8e651cee39f41da85871835057618c867b0cfe05742e68c3f0d0a0cea0aece7b09e605720bccc3702fa4a4c505415d847237ca0abc2590c6e170a0a2c0050cfa194c325867b0cfe358c6b48d6f1aee0c642e68c2d263a4b1c2d383371ad9050e6e08ddf03fe4b1c6f79393072e1a0496385631af20e5c03180050cfa19fc4318c2907fe035425880eb1ae615446b840c7800a357a041c09701a901ae0b38082800f001c15782ad1c15001e29e8e1e800b4b0c6f18179000a01ac0a1800700ca4dbc11a80c7028a0dec9388dc0828b19ec33e9207013a0014035867f0e3a19ec33e809d00d619fc0ab8145000a01ac02c867d1b9236a49588dd901be10d406486b50f0a1c8c60e835506be37341d68393093212742a68dd482af0014035805924e237249588dd901be10d406486b10d6a1e243c286a10e463074015835506be373401c83ad2539031e032867b265e0ce2003c67b0cfa050c9038179000a01ac02c80070182031c138854d183a0dec24c835506be49c42568dcd1b92373c6e28c5d007208bc34e8076800f05e438b867b0cfa050c903809d07ae) (ReplayFast.packedGroup 6 0x16c0a040a7811e029a139c09304e50f9e04a83e680d7018c03546058f0e1dfa301c7870e9117ee3c686d2801f1e1400745df8f0a1b7a25bc789096d177638d87128bb71c6c38145d98e361b622ebc7650ec5172e3b287548b931d943a645c78eca1d0a2d2c7650dad168e3bc876e8a7b1de4396453b8ef21da225ec7910979144e3ad87748a231d6c385450f8ee61c22286c78b0db9142e3c1864889bf1e0432444bd8ef61922007c693001d12de346800e830b01740c2444b81ee016c953441581ca011494f43ff8cd649221fcc0ed08b102f604b80bc8173025c05c43f780ca470a10fc065043d0fce04e83f287eb02741fb43e58cf61762112c06504490886032822084470194111428381360a0a13dc09b04f509f604d827c87c3026c8e3428181360a02195c67f06550f7e33e850c87bb19ec2ee43db8cfa143a1ecc67d0a210e9633e850a873f019c1cf414b80c6052a0a8c06302a1054e03181528117018404540b7812e02da05ac097016902ee04b80ba829f018c0a7414d80c605321d1c67b0bb50e8633d85de873b19ec2eb43298cfe0ca21cbc0992381065604c8194832702640c94199813206621c9c67d0a250dee03383a280170f5c005433b800a4c0a19cc66924350cde1b291fa866b03b48f1433380ca46fa162c0051ae90b0e0028d72855700146b84299800a35ba143c0051ad909fe0028d6a84e300146b3426d800a3592135c0051ac509a60028d5a849b00146b44249808a039495242438aea00ba11cc0df25e503c607880f902f608d67c3819f1fd506a6049831904e61bcc3ad86af02f60004052417b812606fc18c817b0305066e855909d211a426483281dd01260aac18c82730dde1e14372805d055608b49394197837e01749b1418980ce0e92071c22f01c505ee0a28272828f15242a5846b0a2105169ad86cc81c7037c9cd4087837a17ea005c0072646001c340867b0cfe0d149309263067e0344043937525024d040da82cf002e185c6f980c7032e038c005932681c7001c93092630cfe0d1433d833f010e4a04167861701a24d0400b80c7032e37cc33e80e3000e19fc1a2867b067e021c94082cf0c2e37cc0689341002e0b1c9ba81d324c64984002931d0336065c19940878cfa19ec0438beb010e05ec9934087800e19fc1a281d3067e498c930867b018e06240228147028a4e3c30b82d5010d051e003867f018e0cfc33e86530c9619ec0a38007018e0624022925683133704003867f018e0cfc33e86530c9619ec0bd8189028f0b5412c8617028d06263408007036a05ec33f8345039e031c0e9833f0cfa19ec6ef85cd1be60e5c30b8563059e06244ed8269136106263258655260a37bc95e818902da12f20c4c67d07fe09a45818afd0a662bd20bdc0070cfe0d140e98144801719f433d800b02f619ec0be8a111aa6283a0bdc67b0cfe05ea005cd2f001617fc69341478b4637cc071c00b0bf2038a064c049241501ae023806a810b1e2436340079bd2378c0648189018e0d34003936f04920a7c6f08ddb1bbe0d241438ab4800f001c0c480c9018e021412b92588193031c003814700c20324067808683371a048ea841e8193001c0a3806101321a0433e867f2522066c07d9251037102161a89271010a025411381770e1a1c5c30183dd07be4dfc0e182391bc237746ed8d97257e1ba43ad86b90d32032406d81a901e608d211cd271010a1c5c04c867d0cfe066c07880fb1bba376c6ca81d90082085c00793510dd108d6020800e843b00ac00a83848313192c063818904b219ca0c4c007018e051c0c3c0eb02f301840434147808e0264340867d0cfe4d3a050c04923c9021602d805d1b59001e003936f02f2378c6f480a106a2001c0428d9f028e37ca0c0c1df041d021600380a1018e06fc9b782352562019433d93430312185c30e81811bbe0c6410e91d3044e092414f8243049a021411c8de101b635f2042c0ed030e0212126c42d1bcd090e02f8de6830f03b4340867d0c96195404b92db017206cc949844d02da061a11ccde125ee49ba10ec6810cfa19ec33f8047008a4b5c02593050842276c4ee83db13b1062600380a10671061e25f85448143001c06380eb049a0194050821e800f001c6e0415d8096473a003c0071bc5051e33d867f063208e2071c5f71a55001e6f4800706a2038c6f083491be6171c99a40e3800e19ec071809b0cfe0a0c0f0801f002e051c067861b0c2e031c0ae825d010d051e33d809b0cfe09fc14181e1054a007c06380e501a9038e6f4867b01c6186c2c080cf01a6001c38b818703a2051c6ef80c7008a02140438155044e377418c809100ba077496686e50f0a1bbc136828525b606749be8daa828f001c33d861b0b021c5c0488ddf063237846ee805d03ba08740ee86e50f0a1bbc0a3826c82bb16f404340e3800e19fc0718e371c4a0c641a6834916e5038e6ee800706a2038c38b867d030e15242ad815d1bbe0c640c486051bda0d2433d867f18260f6c6088415089a37943098c0f07820ea46f885951bcd06260038de082bb01740df80910cf619fc1508ddf063207746f0815d1afa0a2406d8ad104da0f7494a4187800e06060a2860482bb19f433f8acf028f0a246be40e39bba001c06380610e2e1a0433e818101ca011407185490a9a159c271808481c7039402e81bf0122)) (q (ReplayFast.packedGroup 6 0x5ec76f822900f505ee06180d7055e0a140ee826f0dde4c24078819d02f61c8c035417b832e0612043d08d03ba000406180a5010e3fac07a817b215501060ee8040810f0674043823525ce1b820cbc1dd062e076c0ee92e726220a1413786ef18c21c740cb868e83b73eb40ed8f60862f077478c8ea703b70c640cb933d04e5021e0ee8041215501ee0ee8f1900830c6434882728003426484680a50082000403d80871eea08c40ed428f81de4cfa0edc033055a077403986a10dd60a3c1374087846201ec00284370d423194039906b006a4b9c3748fdc80f708c403d81bb055a07740438f8700661bcc039408780f6039c04b86d90bbd01ee11881db03ba0ab403d8273062e4cc4156808683b708c404b80e7055a1b64043c087205d00068328041211a029400080e703b642aa053c033077e101c03a9365014d076e38b82ad03ba0c64139823100f50006020908d046200020d4c1d10295000638b908d00820ab40ee800100f609cc18c90aa80f70ab4049805d0dde4b8c351930926e201cc03d92e1007200cc1c785811f66475c7df4001814a423402082ad0002076c35f81a920011afe01a80730d4210de951818480030ab40ee809300ba0c640008273033a1bbc97192e70d464c249b88c6500e601ec9708039071e160487a91d721f1076e142829b03b643ba0d4c0050dd9010684680a503520104832428b839e0d0a020c43700823b2204fc5210d050106020828b013e0ab435f46af84a6012403581b10e26269a04fc1cf013e1abc11a46c9802a4a7a145c2ad05161afe35680a121050a2e04f8235205e011c35f408380264a92020c6c901061c7c04181cf00c2024c38680d50516059c0b581b11eb23f2c3e480f504a609647c78fcd0fa601041da8fbe8517008c145470d846a011c3784083839e020a364c70d0d921c7e11480a11f1d1c363608de90e1a1b8611490828d1f08a481c45df837a40ba0d4c0a5035210de0758ec8835306a483241fd861e143c37041a9a11a0774052843701e207f40d48f1883fb0ab435681fd014243ba0fec2ad0d5a077434781ff205e3fac0b380c9210503c604f82ad03ba067411a8ec92156011c18c82730dde31842ef8197205e03c40b3806b019204cc113908305e600f414681fc886f10dc764908d21560ab40ee831902f607fc13980f50dde4c24817871f1fd51afe35f871b844e05e221bc0a5211a0ab40ee809300ba1c5c38d8f191d120c6404b82730dde4b8c6309371032e3a9c03180d503a23cfc21484371e7a3d0c31a86bc8e370ab40ee87270e351c7e38f806a8e4f06749888285008a05e4391c1dd055a09bc37793090e3f089c0c2471d8896410238dcfad046a0c6402382730dde31840cb86f11ec11c5e0df90aa855f06749888ec8830716541cf40858c6e1162004c5230d05000600486a100e60004001817a80130c6415780850dd6060c004827283070c640df81828e2b0cf406a471387ba196c0f2830104210a9e1538682842b074c10a470d808a03ac973829b239202e2385c135027a03f417f46bd8c32185c34bc56f07b912de07592a4807700ec34b411581f2054a052c0a5213901060ee82ad00ba010408a86bd254612dc97083550b020e7a384c04902f11a5e1468696822b010417c81148e07014c24586fb86c20e1237cc0152549029605290988deb0d748fd46f38d421bac139831706891bc60b392a4814b029483246ed809a02d4374c1af0d051b2e36581848d5b0a3435646e58a461242371cfbf0b0e3f3236fc02d04210a9e07481af082e02da144c02d070508e68fe820e814b423411680a483370d740c440a5a11a0774153819b014a037c11c8f87051200cc13786ef0d461b5c03946dd89160e1211cc0a5033608e436bc1611fd605540ad86d68473029406f908d03ba0a9c0cd82390d7e40bc0e786db01d2432c3668169219a0f2403d86a10dd609cc18b92548db71afc81780970db3073c03180d48517073c0a54145830605141394239814a42340ee82a71fd60a2c11c46c78052084a361c6a300ed0a2e35086eb051609ba052d08d03ba0a9c0528f8705121b0a052c0a502aa092476446918d221bba35dc1550d751b0e13786ef2612085a052c0a501b61b0c7c346af82ce1b32052d08d03ba0a9c0cd86c31f0e3b24144826f25361abc05286c70d7e1b5e81786d3839e1b3607c814a814b3e1c11a80a51fd51b2e373850f061d1b2635f8f60814b00ec05246c782ce1b02361d08d03363b2436180e50107018404146c3839e1b0681786bf830a4a2c22546bb808a4a9235cc5c90a151ad6957844a8d6703940bc46b186ba0e120edc1db006e09bc9c280728d5b00f40ed80a526ae09ba355c1d301a91aa60b0807286c30d8c1b0865e8d3b01cc942844a8d33105c341469783b60be413781fd0bbe1bba0d4c28f03511a3e0cf868e8d2b175c2a9469380924a92348d30903091a3e07a817a8d1b086c338d2d3072906a615781a88287023c0a1464980ce4802309c0472549183e02f868e8983049c260417b855e05ea306c0532409182e002931c8c0f00148ec407780b201da039c05900e501e602c807880eb016403a407b80b201ea0c1c0910305085e02e82168153023c054426f812609ba1cac05f0729029604780a487c702541f1439980be0e6210cc05d0431086e02e821a8283) (q (ReplayFast.packedGroup 6 0x19c03287e70fd21fbc3f88377217e42242c490b495a3018c0308ecb02b640c2567c7c50bd21f02536c821106a20bc536882a959b1fac1c887e6954f48ac22a474b804200441c28061154e1d2c45c88f30fe20ddc11682311e151d2e030874b0b120e443f5822d04623c4a3a5cab50fd61fa43f7845d06ee490c1e7853d0e952ad60338061045a08c47864aa780ce01843f38889045a08c478985891e192a864458a778bd2221a35cc6670d72490a536c45d2486154c3a3875c93e301840108011104220bc41589f114da0e4441f85bf0fca20e41c2823106ee3c9a536c82b1042019c010801110720e141bb917493e32084033806500c2008400891291dee0eb41c2912291b3033446c49dd8a060fc24edc2590115183e2e985d50b410866307821893b30ad410c47378a4a123a361c6c30e6d274e02580888e630d7c1f8460983d6087a289c3e30c12144c39849bd86da197a4bbc0fd002e0bac099493b819a032c1af8055005d201e2f285e3198517462e8836d07e51f5e3eb8807122604444f84807821a044c4bb47d7927626f40878b4e8f971e6c3d981130f491d3e3a787cb02221f5a3a7c10f021a201a0d1c74f0345270e33f8682936314842b149a78cf618546f9490987da1082482c52f09e91a5e04e809b0d2d0a76103829c920713ac33a48fd8cba0bfa47bc09d013619341ee48e7821e211a0ffc097013207fa470c09d0132146c1ed48dd91ba3d8c1fe8f5e91bb1004201904891b318c422c48cd8b7e0892455c0d111330d141a7486d89c21bc2431c09d012e009c009886290d7171c23b48698b8e142a431c3850841214e04b809910a5217e068809d10b30d1400348538a4206d2414c09d0132145c414484788ba132c23c48338bb61d12414c46507b1207e01980729033214c198881e902b20542f485e31211205647b85e111f91f4e10382a28d4f417c7f2819f1f01144628886a68f9302841a947958a5e13da3c8c19f1f151e3601180d1029648ec0a9477b8a5e218a390c1e704410f9e0ef8247044107be53b8a6d06ea29820f6c1ed03de197a1ccc7510ebe15521adc42d06b60e6439083e681ef03dc3bd478b824e0c123c4c0e7052e02e2344c6630d111e1e14a878583c209ea3c1c7831e2208c488a4783848208b411f8efc8f0315ac2b68bfc8b3f167c112477f87ca481a3bec10724991dee02d8dba8ef30b3405682a08eef072408081528eeb12ac1bd477381ce02e23b7c527016606e210ac21506a51da63c786868ecb13b433c47638ac2159428f8456842b08542b3475ba6921d0a3acc45d098e11e23a1c45d0e851d5622e84c70a66490423c474d8aaa1d262eb87988e87131c99984790e7e1e5239cc5210ac11cce09183008e5f1944180472d8a3a1a0a393c51d091d04f607d8192826f04f400a81368e4717ec3af471fa6924cca38ec67d0e37146c341471788ca123a386c4e70dd51bce1b2839e870f01541c14381870200641c346f18cd619d2377c64f0ce91bb629785548dd7145c23284908dd30ba419644fd8a6e13f2370c45d0e7a11da36ec46509290c7e198831e8db719f434146d78cf61a0a360c2e906051afe16a863a8d7709dc19646af8a320fb41d246a18a361a82356c73d0a661a8e3af85528d43063c1ef46918a5e13e2347c091012a08d4313c45f0bbf48f43a943218c8e0c82282c2d506a510de08981a4872b0b3c1a9438f859e0d421c6c27707c90c6613b8328862f09dc157c2e906510a9e173832084e704bc182426f858e0d32121c091011e068a11ac45f09f507761939328838f025c0da41c58a320f620e1c6b724fa0d7c8f541bf837e06f40ee41bf837e40840e29072837f070c0df81c7204507760e081bf2085076e07080d901be3ea203bc3950c4e01da0cbc56f0739061629081b882f700e41d683950c4e01d20a2cfcf0b123efa064c045016d02fe2828396814b041c1748192810f03ac025808680f3083410782eb060101060c9928f02120e92000c001213100ee02a86dc800300040aa908d0076419405f815b008240bc36990aa807701e48468001014a00ec764807901ae00040aa861280770ab40aa8ec90192035c0aa808b254a089c022803b1fd501e6832807900021b5c8468079008242aa07ac577048503c607884290866463a078d1a9084e464205fc1611fd50106118804080f301e4764407b8a4a1a0a03cc0a501d6423400081550c2601e2020c2ad008101e68328155019203ac15686bb046a3e1c3569082801f0da41b3865e8003000484c40058452076410b4001a0ca000403d80d91f0e000403d80e1000a003c02682a72195003e000807b211a003c11880f0801f000403d908d03ba02fc06080c300ba02948558feb063203d401a8273028a1bbc0ce86a32612003c9738355210608ac03c92e1071a16041cf90c080f74194000908d014a01ec0bd81971d92061402380d703b507fe29281b4832f05ec764804d01ae065c0edc6f10d81065e06b871a82f705ec76480c301ae08d47f581850d821abc01dcf870076420a0c2c185045208cc8418335219d06167c380dd219505ee76480d7008a1c6c078c0d70db5021e12c817880f70004846808700f642ac76481dd0186035c18c81ff04e61bbc9848185044e01ac817407ba11a000406b80a501e23e1c052908d0002030c043819d25ce) (ReplayFast.packedGroup 6 0x1474248415f959a057c0b18e8e984b03bc2b24c1b87661ff2394cc130e5232b2609c5ff0bf232a2608c32d052a483a10bc37906ee297a072c1d90566085a064c0e501912e1612a829514ef078410749db839a04f2215c0dd0856050a4ecc573005d2406196834482130424284924c8a0f141c2a448f98aea0fac1ce48f383be08920f5c1eb044123b602880b491d7012c95248e981d6276a462c089003247ea45ec58913b122e629381b88f87018c3e183ad0766412245ac523092922ce1d38f46915b117c23b488b8e7a1d7c2ab48878aba1a0a412c377099245da3fec7fd077e0f148cc47fda2ea0f2c8bd47fb8a32107a3fcc2b5055a451a3fbcec51d960e9c76347f380ce01843f98f231e660ef479c47f38d363cb41d38f488f87018c0308ea3074e3aa234dc3b10f8502a614880a888931a6c22447f18cba194426147ef876a0f0479143cd8fde45dc1e6917a8fdf0f0c1e2919e8fdb0eb41dc83b723111fa679c83a91e59002e005829888073cf42018e8a8fcb42d41d990b68f8b434c1d990c68f870eac79347afa0c6067c7c2474b8c8e190c24f40f787da0e72042c1bd01ed01de41087af010a01dc2e0847b985220d203bc74b08f601dc3e284eb0f861d2c23d87c509ca13ac41087af010a019c03280610042004441a882b105e110442485bb107e20e41c2839106ee30b479147c580ee1e9a3e1c8210f5e1d2c26280850f421fb43f484e50fe61fbc3f587f10f7b0ddc22e8b85248501de40d800d861a1f92001c00d000601da3d7c7c3104111ee412874b010a019c030847b09ba13ac3de87ad08761f143d785230f8616ec57e8c248f8702143398c13183511ee042847b0ce6304c60d882088f720943d388250f86042c042874b14ee11ec0108011070a034c033806109ca1fdc2dd888b117a23e421d8377114609fc34185190a8e3cac1d991788fef1d2c27288250f86042c53b847b098a1fdc44388f31192304445a47f794ee1fe444583950be21fda3fcc7c30e961394085808514ee0084008838500ce018400f87fb117222b445e83910b820e543f4820f0ff207dc87983bf1db91fee3a584c512020ddc23f873b0e8e0e543fe85f10ff6220e22e92428ffb17c43fe447b8e9613143de8883116623a447684e506ee16ec46288eb08ba490c90b847a94ef021453b85e911d129de2208a76920323b448088d11823117492192170eb11f0e03180610f8605bc412808518561e841188c10985b08c488f4c2b8b821f143d64c11810a019c032802100221eb41d983bf070a447a3e1c82500c601843e1816f0f591f0e412808500ce01940308021002230443d987c50b8216ec3d087c3070a1f041bb8f231de208b42c48f0b0c663cba608c74b09ca30440698061004200442a583851e55304604280d300ce01841d3854b1e6d2226033888907660efc801488980ce018474b83a71d292096410874b11121374608808500ce018441a843b088220bc42488250b76148c41f8391184b0a1c3414889911230923f9c5bf0b761fca614c441109130960108011070a20ac41c806110420ddc7624889810a20841df802100220e140ad806700c622248224c21804200441c24c119822208260dc06700c230548d183cb1e6d304604280610ce6304c6088c1587660ec47a84c1180ce018c0308f3702b6413a607c66b0ce52ad6088847e8f8b1ef422087c48e971d2c042806700c22ad47a6919d11130ecc41047f38fce11043f9474b80ce018c607874b0fda2ad425d87eb099a1f9a3a5c085156a19d40318067097619a433c85c10c3220bc3a58c110792222c44485ff1119303e042806700ca018c55a84bb183630548968c0f2079306e0318067097601841188f370e960ebc43e417b86ae05ea231c66b08c53056033806500c20ebc1e48ef288c7019c0318463097d304e069866b0a951d2e033806300c23d34756849b1e6d02163a5806700c6018455a84bb010a3d347568f37093620ba042c74b010a19d2608c06700c646dc8d2849b20b1303e24d887c810b1d2c55a86690cf202143f285c1181e20fa042c0cd00ca08c411f9137010a444a55ac0d30de2152a46cc15f1d3d1d2e3a58ab511b12dde0318acd00c22b4e74f81591d212b360b0815b1fb12ad60698ab50a912a9e33e80cd154d2ad633e80cd154e2b424f8c4890d05236646c8061058a1d2c0668b7700c601844f848d98e960554277866b0ce6018c03384c300ca196455a80cd15a2236422c85a70b822b4c11880611d9d2ad6032806300c23bec0ad903c94db29b489e912d0b0644fa536ca6d234616148d24a6d8b0e16248dc49f1a0aa056c7a3474b8e9613943d3474b93e229b4069806700ca01842a58c0f0b821d2c89b8efb225a18dc889823f15991d2e53689f101a6152c60785c10b0216a42628c1111b218dc6098ab50e9613ac3d04c138b02131457e84eb0e95304603380611e8e465c1188acc981f1604066806700ca116430c9137232e16248da49f194da27c43e185bb159d27c653680cd09d61394607845913e1303e2dd883e94db29b43d347698ed21d72536c4e509d613149118a6d107d2fae34586958d2a1e623e5c18f03650b6e14a82da8e9f1d3c3e54b85a42e11da5bbc00908a92dce28b868295fb1f0c3d683910f6d2bd609a83048fff1e9c3f2830b0ffd2b4e0108011070a)))) (q (q (ReplayFast.packedGroup 6 0x10466578043082230b433f8d2d238a044c2f183d70bce2bfc582857d15b134b665780430bc6179c5894cc58bc617946624cc18cd6197a2afc51f0abd104620880431981289e0fc8a269a1b14cc343456d8ada18046864aed8bc62bb2694c2d5069931262eb85c90b8e199422e85331891349e32786729a47139433586769a27142432f4911822224424d9c5e7136530b66168cae96c348541a94ab1956217c45b0455f889a157a67fc44d0c7133062f18cc099e707ec55e4cef8872339e2fa863899bb013c05e4cd18ca219ca4dec36b137933360bb83de999317043394cc18bce2aba657cc3f19573184573ccab0be217bc5734cab961e17cc6604ca98a2a1a0a630c5e50bc6179c5714c5f809e02da62dc76b0eda176c2e382fb0c8e11f262ac0e9016d30fe61f80430bc617bc5e04c3f97fa010c2f28bbc9877186c31d4c378b7610a2505c2cb0c8110462f285e31691010e0218c2d186e270c20882a105460b2c5058343039649f40f189f694170ca41778a0b042130de33f82cf1a4e0a82618c1130d1d30be48385e311f50d460778350985b14644e14b6d8cd2169a5aec66d0b4d2d1629189c2942314dc27a4a0f8a6633ca505c01924f9010e36d80430c4127fe3a886a293fb00ac00c813893ef006410849ed858e0a924f1ccaf0bd2328a482c46d005d010e39080429117172c3cc86868e43149c4e146278a3e11342b1404380861b6c310c283005a49f22c9d1bd243e1d622bec4d30c4e2412289c6630bfe1a1a1b6c5e316c509d61638352837f03bc17140438db649f4015801902760d7c1b685930c2e19fc90383fb0d06147c208840b037e010c2148513168a09d464e8d3b1a6a33744fe8d431a8216d42ff8113203d09d6339866b0afa09d462f89f70a6618844f68c3f141518860898ff08afb339c5088cef1116344a214c6690b41010e93e802b003204ec1af836b0042185c90385bf0a262d1421482950592093c2228043193a34ec69a8cdd13fa350c6a083770bfe044c8054043985e32a413a8c3b0c2e044c0218b5d2466316a021c1bb050a19ac26181cf008510a630b927d0056006409d85bf0852144e2898cc9186e178c61885e11a463524503852f0c02044c80e4429a4fa00ac00c813b0c2e2d144ff8ca924fa0d7c30b920704ea30b463081130c4109d66a68caf19da34b45078d58837f315493e802b003204ec1af836d0c2e09d4903828504220a941718c51019e1c840ca8b6d16b20c8c0a981bf0afa144c2148c308afb49f400c8211005604ec1af89e30af92d661a1832a8c4318845ac4b6d8de213945b64a0f941e044c6764c63860e293a310c62b0c42406262dccd11a0227da62ad27d00420d4c1668445067a0d3a629c5f90c0232aa628c669043e169a626c52f0a6633325b7c4d518a12db61b5802b0cd62d9e0a584c296bb1d644fb4b599fee3ffc7fd8ff9074e304a5a2cb6d16de2d9c5ac8b5d168a17fc29784412369241622f8904989311dc24f83a70aa511be237865e987b117c61e82349887241461ed21f08ed269629b8cfe8b271b6c2c98c43052e34a41658c5324fa00ac00c813b06be278c4d285e3060e291a4d2c5e3172d10a662485e300860c1c4d2404382263f947ef8fe71eae3fc47f68fe91fc2010c06e842900be30f2624cc490bc627846268c5b022614bc7f849e393c60c1c5254c53852a15f4627c5e3166115f693e835f0af9310e33f82750db649f400c8c428afb2d645ae8b6116de14bc842857d2175310e3418c43082208441524c498bc6314a621cd2f1aa5278e4f18c5518b2318c6248c4f1886044c6acc52f06ee40226a9c5c10c8134be20586829a5311340e145938cfe0b3c93e836b06da270c205863d0c820e3c191865f0b26186a693c4110d05346e10c81729a1b0e442c545cf8ada18042e74c278662309a664c5e319913406299855499f7044c3ac4cf786ee4842609cc13195d339e6ab8441196127de4fb8d111a02344c6868c8d022617fc220901899a747ec2d3488b898e044c445875899a3134c2638c8c999317846a84ca99a9e17a46ab49ff9a6a17a46a049fb93f617a44ff4c7d99a2133463e4c9583ce0a0a632c1131fc60d247f24c3b987631862f48a0498bf32046738c3f19a5317607d813a98a3134c263895e987f11048cd4c3d8566050a61dc5e10bc6281a36dc5190db530de2f085e31a6d30c62f085e319c530be6768c2d8bd23382289c51316c217845b145138bd2178c5b644318862144a60dc2312735038e15480e2970b03b430947ed8872306a054c03d01511a6e1dc869a879b1fb41e649098a32242227ec46109f9029e06e80a68437146c10d486380ae2e12283c1cd0a0d217e28f886290b3024404a8dd101264adc6e346c58cfa19fc0cc802b0cf64a3c93e81cb000d1ace33f867b01a6008433e927d10b1118e26e8462808b011435940bf839a02fa354c67f10bd086e0c783da83bf024404982a68283044442340f38cca1a1a06fc5bf244503160148015042103060ef82208007037c001403582b608c407980350d52050406280c104364a0c03946a9806a08c4362920324f61a9410d80c30d5130ae174832a848f091c92e421982a204540ba400380060862403c807185617ac2f48cc09857201c6a685ef1991201e2f088068f231e448344c29959a3aac0ac8e9a82c7) (ReplayFast.packedGroup 6 0x437a711ce23045208dc88a4e23a1da08b48744e218a46125a70fc5c10cf1309e6258c271a293876830819f1f05386e70d8b3103ea2b0a70dc1f903ee2aa2193c029026501060e583270081386627881949c2f07b413d4e158bda17a456c4e13819e115a082c10502a5382e00a8e0a9c2307340c94e0f83a205423cdcb770f35383604980911edd382e01583829c1303ac1a949eb81da022a4f4c9eb0b6a28324f3c9ef13d214bc4f34e078aa242ba0f3c1e7043d381607c92bd0295380e02381388df305440a780cf0df138061b281889bff092412d4dfd87da07126fdc0f9029d37e60e781509bef04ac1824df58a5a1552223c425088d334666882fe93f72c2c01781190601277e4d189df0a0a27ea6f3c5a30f2d29761f783a480070aa400148d194ba2ce41838b9e90172e8c5d38ba50b262ea23f5c5d30c2d1cae39e872a8e3720d403b8de51bc2377c3398df500ee230441a880b1bde1c6c6f3830b0fd62a9c2e08df711a11c6e359801d00221c6a6facb771be9377e41a8ddf00ed37de2208ad09beb01dc6f98def1bea1acc00e801111821c6e275871b027537d66f9806300c205ba6f9c8351bce01da6f8c53300ed1a7606c80330d3937be6f08674854f0f9413282a68ce310d40ec86709bdb05f49b04deb999a06826f4c45d093d234e1d69184918320d446985330a5e23026f3c7c70a661eda6f2c87d0a6622326f0c66b1bc1378e35986829bc320d403b882f1bbf14cc4274ddd822611fa25ec2e7097926ce1c682771365376e0e989c3068937463358dd081e314ac078442181661082092c525024937662e986208153036c05447178a2e1c5a389c2950e2519c62c48671117901d61df803900e9375e0b481009bab0b2c10382629ba70b3406a4dd189c219da6e7c20705fd373617683009b9713a40b14dc9840e47fa6e3c45f021e11e491392449b8b186c31c4dc385060a8a6e0c3e507c2169a0e3c099038d29961e68f2914ca3d3a66bccd7215d36fe0b682609b7b0cc449f4dbb8d6e001a6dcc0cd08a91a2e0dc81b5023a36e2138d31b04e1190e321868a88df19b42374db9813200ba6dbc09901360cb231fc61b0c7d36d609181b88a0f15242838db383a60caa6d8c331063936be341935d0369051e0a383da9b5b033c22a428183c20a02080c1c90202052a217c1cb249903c621780f09b5700b4014928d1b5330740034da786d60fc26d2c4951b47197418041ad835a1a0a6d0c0cf0a99021624e80849b3f2e4c2978b9494cb0eac79a4a6194c21d0c5324d9d88aa19026cdc33116e9366658587329b2f4d2c51c4d95a34630548d94d9384f60f72626c11d005d2c2e17582ed005d2c0e0e88172896712cc254865e95f72c2c581852d15f52dbe757849d1e7123be21d855691c731345b748d391de238c29688d29b23118429b92429b1f048c1824b7b86622dea66bc34921412dbe667853719ad25f64be89850a6e25fa4b9cb6f12e536364c38d8b8a5a260a53ec5330a5e29f26c4d0a3069242c23c1c783048a09041198eec9b0f30fc5144c6381fa03fc32f44218a4e108252eca3518c629726c2c67b239136068e486830a360fc26bfc52f19dd070e0e191f29afb412475183b3208906a625f81a9097135ee06783429af3194433a4d7784c21a4c12e4cf988be117467c4d639ac60bfa6bacfb721ed10b6216817a9ae7199429b8461268a1a1a6b8c4ed0ce935be29089c29adb19b432f89d98ae227626b5c37d092935a602b83831acf00b41074647a64a128227bc64709ed359639e8ae69ac7080c104802e944f07ec5134d6186f20ddc63a486986f2358223ec86908f935861bb8c6c9abf137433b48b98cca118429b93450d1502be05788b89abb1d343454a27944e2aca1ccc52d099e0e648de4a1f943e17842f385e316211da63b485549ab714bc2998cf89ab319945954125824a13ac24848cd84b62334131497d8a5e14cc4be4c3f987e0c24183891a9aa71c846554c79836606d4026813892e725cc63c84cf12b934ee69d8c890996258a6a1c105029d2b9e3af879315cd34ee26484d712fd25ce26684d912e534be26986ad242134b633986790cd613ba677c3730876134c91a88ac95cf19942998ae698530dcc908479588be1e520afc15f1851332e22c8422996b10fc2208b3e8b43185c2d04ca385d204bc18049ff887e27fa630c0e705bd1546858855121590bc617782f1005d310e04c8097036d30fe4a0830b147130b64a6830917292c76275867893ff14b44ff91bc81e714dc0794b1b82ee13ea508c46114212c3e2728b078b7e47c2580c45f18852bb624f86030ea5287e50f85ed0bd22c3a50fcd4d0be22c6a507c51d138521ae8c19197075a3d1a021c04310d62d1435b4a0597f214b45f143c78a5e283a1e0c1fb03f2287a1dac3c707820ed48ba49b78a6e33f24d9c65b065121ae02185171385104628b846500ae014c24a404388222f4402184110bce2bb2021c043082217942f18cb48ed721ac3b54411985a26cc2088c3f136e1c8435b49b7936e17c45024ae78d0e33bc2a94adb89a60ddc23b49b3882230fc63087210bc626ca558c6010cc61a1a208cc3f082230b45588113163a2b9c57f8b010be20f5c56d4b019a6a34841eb857d19452b6e5808b070afa2b6a58ecd4f0be22c72657cd4f0bde332a57fc51f1385)) (q (ReplayFast.packedGroup 6 0x3f7e6bc82fe9fbb139c33c4fdb88d61aba773c331266535869bb820c996f03d41ee486990d23b9a641cd6119060dd465b4fd9836a06e498786829f9f12b47074fcd8b5a0e448d144f7859618ea18ec70f0ea213dc18e4fcb832606640e683a488033c9c2008f249f7f23748234217842e07bc5384fb792860c345c54fa9806600f401f8eda9f1f003c8fd4f8b802e00a409a4b4396862cfe59f8379168107be0f7821706e6299a7c1c0550df5085e10b81ee9f03108c28c927d0839241607f89049eeb03ec0ca4c55809a31527b7c2ed029d33160078188995f148c657852319893d8e5bd8b908ed314bc3b44869846621a2773c869046208a47734f5f8c961a0a7acc02d04f53d3e0148015041d3d0e02480889e7f09dc1514f2996160c0a78cc37f11693c4e015801902652706789810f02222702789c9f3021a2d42315c62b1fb60584754462b82b2056c74c46298a5a345230fc61f0c5618a48ac4cf599ea14cc68c4d1d9a3a356c6984f11a06a056c7674efd986a0efc79a4eeb81de1162764cbf11d5f17c45604ead83a6152a753c27707b93a8e1f683dc9d37082c0988302835f03a405a40b785fe0c1407e804d035e02dc29181348173039c02780b923924b9a0bfc4f302fd3a560e581b09d1f10749038519084513fe27f8194888f00e41df84469cfb102422b4e7b8a3a0e0264dc0ed193539e61b4839c9cef1bcc1ce4e7581de39ce3418e7188ae147c22c4e6d8b320622717d27d07e614641ef4dbd89e249f213ec1e1052a09f26b2c63508b107b60f68282995b033c22c4ca7839e054a650c21f0052053a64dd1d1003205e21adc49d06b5140e2e983f30d6e00b428189c30505322e583839e85af0b5c32080ed04c530d661a8f290766460261ac3a7075a3d12555c053026924be4978994935b24c44d5c5f312d924be5048ce5186a371c692492d8bde24b2493cb9706622e0246ccb9906622e0a39ac4af094e197a2efc5df12ad05960b28ecd02b640ca0b2c16511b11c6638c8735135a04444d54735821a043c5554719925e243408989268d87056c815444781c21b0c22342b18866024c158808487c70ff422385cd0e6a1c641f1491980aa04ea223c3fd088d242e48c891f0226242a63fc35f070921a643490e9048a3b52434c23b047a3bf23f9c32d03960ca22efcdbd128112d625a867289eb117c2ef84f48f370cc45bf4775820e064a25ac4b50fe619ac32791f70a9636b40e68dfc896b19e433d8e6d0f3612d431c86110bea14ac607854524262dcc2628ad30eea198c34387930e7a31fc63d8c8910d2453263fc6630ed11dd663f877518e20de46504ad398ee17bc653486990d232623cdc79b039a38bc33d8e6c8f3719ec7368e710cf61e6c3414acd959a2b4a3cdc487181e13ba3bacc9b191632b463f854788ba359423b44b58c821e6c33c87750a8e12d4075804b01aa4a940e68e719ce2399a411c4870d0512d631c8611096a208c73983b107723b2a739c6390c2212d441190d507663b42736c5590d0539ae1d983a71e591dd631c8611096a208c3ba90d51cd30e9c85e477587560ec485b44b58eea0dec25a8676988713742a545478026009c2a3838490474324320879b1046310c07580d5039a39ac7368e691ce319cc33c864f09d637f41c04e6f877a4652736ce670cf139ae07592a5009639a686183bd2169399e27684e50a89310e6218ec69c5f303c2a54c438796430a465c017005a0e12414cf470772465a3f9c55b0cf11e6e33987f30cf647143f9867b0cf2221c326802110520fc41ee87f31ba2004432087890cd2034c033801d0022139c27686d71c5e148409a8b770f362bf43d748298fe61ff633d8ca88fe7019c0108011106a01dc33986690cd620a46f28db907061fcc3fe88cb093a1f0a465c8cb112610ec46483750b5a4612414c0770a56193c33586af11811f4e097852518851e4604b809b0fa51a2e3c88fee803720a400d8097004e008c0098025026a04e428d868a9ccb027404b841e828f19f4068809d0132051a731d22109f5398637488aa9cbf027404d850506a60b1c4558d530d7a0e8a72ec5a907721ff272dcf7d20b6067c7ef4e59910e19022a3c0d11052139c26e85469caf161c79d483d833e3dfa3d7c7af1fd1208e2d486730cd220f442185ad10451cbe39786728107032c0414e55813a026c1ee4e539dd6173477f46e9813602643744e51840e363a708c2a326d211120e2c02b08e2071470883a49c9f0a8c07380b69c9b47fc91b80531c71392e2d38337073939265ed85e917c1391e68485f115f139165f88e438bd22fda720c5ed158538fe2f88aa896b70b1c0224aad8bd22cc2546c935128e044c48749398bde24e2517ca2f16b607dc55646df80ae1b7c1c243c187822c140fa8a8c9c7b09641a94d8d844a096a03ac0e100e925f64be8d8d131938ee2b783e49c7309dc13c820e9c6f148c36b4e3585920a92719c6090b4d07a610f81e905fd276e0e289db074938c677083b721f50a2600b82889b670bac17f421b87da086a02fc1cd1b65016e02c805b00be3a920dec1bd1d3d2dce33e8b728c8f117433293330a66131c32344e989d2125a717c5150a4206526d4cda906be001a716c055091d38ae8a68e2988ba4862689c67f1a260cb2713c5250929389630881969c47388c120823d0466) (q (ReplayFast.packedGroup 6 0x18c030815f0f661d3c3348067105e1f9c57e84c9201d0196010884f003e0194030866f04be1ffa006c021109e007c0328061003a004433a84e702722ddc3d287b7019a00343d0905f1d3a0be4772400d8042213c00f800d00ce0194030825b01be0b1c57e87c10f4607ec87f40cd8042213c35987c70a6e32a43dc40778042213c3d6402180ee14ac00f802105fe416483240219bc219cc0668021003a004406985c108b21c6c231923b02720e1441088890f8605643d340d39c4e1c6a00fc0d3003e21b4417401f9002034c449847b00ce018c41a80770a56212443e8c2110fe19ac261905908b60c04085801f114620ac23c847b0e7a1d7c41c88ef1139228e4008893003a034c424887d002201dc2958c2110fe416418081350d664722446d26b0b85007e44980d3109221f4008800d184221fc335801f19920e54107487f80ee019c03084ef08222a9c460487d88c6228c56887b6909301dc295883501a6019c031887d0cd6130c235887f0a5e2232400c8211126034c417886d08c6004400e81391842033475284590f8622240ac8ace81a7018c400806102ca2004069849909ce20d403b88a315a23792400c499112637cc06986b30e59034e6ef8801001a224c0698de3069e0ba41a248018932224c38d87e710021acc04f480198420044449801d02721acc066874f1112413c6bb8e728fcf12643d6c71b0f5a200418587e710922a82453c3ad2245224e4278077106a48ec46088930a6623fc2f786db114d224e91d884f00ee230446485ef0db6224a23dc4c51bde131400686750ca219e423d8de324d61ffa6f1c3011bc614748284ad180c601840b28b7709164124033806115a20e9c1df8ec69b73056c768467186ae19c2451c6b3001236e241cc8390bde228a3e1c06700c601843e18d7d1be2412a444c06700c222248069005075a3a62832c00d01a61c6c831d1ff1131417e11d823121cd416e1148ee4a0b3019c03187f0a09f004400f82109d4b378438d8cc91c4f48ec3ff4df1877e3a926bbc5050019213e276847a9093003406680651c3e0b542e084ed1aed20fe32e81628dbb145c36e48398bd217ac44e481b825e368c713400d909e003440d84e509da20bc6f888349037003423dc06300c205ca006c821109e413c40d80670f4e00342e085bf0c32212423d883f10da17fc41784d1072220e427391a088f71e9c41080cd08b211ec5684839904220e4033806300c20084008838510560ddc791815b20894146359801d0022027c09a504f9072208433986690cd620fc03385ad105e0e448644ed9845a3b62824c06300c2330e3618ec484f319747b0827906592c4658885f31985411e30c83e491a728bc65547ed8fda3d244699198a087015c03c4fed814205ba706d10b04623c1a5a4d22f0ca2240a56cc5e715b128be70b83dc8fdb1fb47068f38845715ac2db822a87830f04517419f9f12067c7f64b4396862d3c1b98b48a0830e744034d1981463d5a66dcd19115a336a737c3ab1cdd40f68c4919f074e46c281ccddd022620ca81ac0d10dd20d027dfc093011e02547d04085812202127b0c47308e200ba46ec8dd1f7e3d842039050a0671aec608422b8a7614f42d1857f07a608ac2c64d099a6e34242998d5096df2dbc7a841bd837a3ac2818c27705411dd61038304864b072c192877480070ecc0014e758c6e39d2647cba917e60e445ec45af8ad607e42d749b7936e34e2559c52f0a5a323a51ac5750aee39aa513d18d228617348bf41f7944e28d40fb81f91565045e08b81b0a05f19341f25023a46e0cfa810c57507de0e8249ec04900f1245e4e08917022624f2178c33f05e22d6280fc1cf069e4d9a80ec1b10372146c2174f9f8126023c7cf501980563072805c41f11da106a804cf8f0b4d16be2d7857ea0071334230852d0d71369e26a8dc6903f0e7c26146f78bd22f32054c0a90dee4b72316c7570b9617743cc862c897f48246d384be8d63015c358464381b2207a316c6431b611896316909f0c4a435a316c62d0c464292800c24913a627ac2114fff889a19027fdcbff0bc630227fcc96d0bd225c27e5c5d50cbd20ce41982fa924f249c60041038206329a0f6c6510cae19740f64f5f9f960f62083c107033132f62308537093d32ee65d85ef1a1532e665c8cbd0876347a65cc533087632e2735c11b025200ba624c4c9189113de2e084f69a1b19946864e0d876239aa0e2c3e9038934ee28e8d3a9acb03bc6b24c618a3e3d7a14bc29718c135ae2918d6a9873025c61c4e058cf6027a669c2cf053d059e0b38e0481cb08a40724433811e38320e4c1c924e902162198084992f19a46694a2785e6289a648c35d06ce1252643cc87192e14cc6484ff780a648fa05cc29b017130d628f856689ff073407d81ab09fd10d615a84348823104461a83b7075e0ea4793441188223fdc1e183bb1e653fde8ba83c91e4510462089176998b193432d865319893fc62998bea9abf19ac6af4fef85a60d4a3cac17d0f293bf61bb8e2a9a77139c24842158a4208541a74d318a3e11342b344119dfa465211cc67d08ca104411c4ccf82260682346cd3102fa284a21ac4350b121a324edc3ed13b611cc09a8055009a242263dc619073925ce4b98d3b18f625d42688cce9fd712fc07c81a883e309e40f84fe985ce0bea7f1c1cb0685) (ReplayFast.packedGroup 6 0x4c547a1830492ef091c10f82ff12ee0c122b9c6e905d248dc2b98ffa8c5318a464e4d45887a11045dd45738cb615c42b94d4198220d4a659c6650ad9314e6298cb29a430d4c2768fdf0142379268ec10b246d34467758352996314cc5094c9d9a06351429b8d1c8c53356c3148d1c91fb169c719824711f92a6e2f18a9a991b0bfc180805323d932066468c8119621d0c64e4ced84ea287a670cd411a2233b43a18d568d4748ec22085e9100e338468386db0eb2348439e852d0d454026229837b08160dba7f0c43d1fc100ee02a803b005604d27fdc4830cbd3ca679483049827304c6584ff786a60d3c5bb83449fc731843394fe186e6043c1ea872b08fd070e22681c2889f02d42278566915b17c455d41b7a45a22b408581b69c5b011404382a4995332a420e47c3840a1f0a552c8e106012a6654c85e915492be63d182fe95ab0aec57c42bd857a2b524e0c43b169926ee4a789798bde251248bc917138225e2417c2cb1bfd1ace359882f1375300e2f18c029bff0a7c15283331bfd0d9e0c48367091d238632e8e2c80cf0ba4033453f8a2a14fa069c8e101a532f63328cbc9ad711348f541c58a320712191c32303d910962338d6a80b3016493643e3884a0f8a4edc51913b507be1fd81ee9b0330746c04fd39ff617a42f08bfc9ec304bc180865700f53ca602a870a9d4b37ec6e6814e853b3724163829c9073193c41c4ea39b9e372410382c703da0a7a71ac5e9180102b60568e3486eb0ddc1ba8bb49d3b462c8d183ad1ea139768b58f21075a458a336c66d0cb639743d14c95840e1dd46e782eb04361c2c0588dc284370a0c10d429d840e0a7c64a8dcf040e096c12481ed05393a2632d86511ce7185c2d34c4d989a34a263ac377176915ce2b98c749cd739c42b04e5d8736169a6e5c4590839368e0958da31b9538b617584971e321e8a70ac7a31c29389e2338064836f0dc40db4e158f4a00a40324df383a60d125d7cbaf0ee70a6c3b94df19bf20d3a6f7c009100d019e03392369bcb0d3c6f1cd1b039e05ca6f0c2090f15377e8a689f89ba717e46a54b1b878e26da0c8c191163533d60c883d894cf0ba4533923691b32364603483d9fc220f482e49a599ea14bc4d24dc185aa366e13188f304c104f619281cb027a0c026cccd6d0412080c6b14d77a03e0d3c0e984c29adb0bfc182812d0f4512ee0e981cf0975358e3d1801f06012b1e6b18ac30bc62b1a6b1c5e70be22ff268bc2e923fe345c7f1920e9a2f0ba48ff920d065133fe17f830115573d3c555482b85d620aa65bc33d055d32a600c80b4988300ac3d2468d8d1a310234dce5d0d363c8c1de8f3298bf03a462f4ca59a4a14b46854c898f4631d624b830098df195c04f4c4d8a0a0cfa3d0c33d0f4130866318134975f013c02981b896ef033c16f4a5f923a0ff452f453f8a7e158a34ecfd31e9a415c34e907e922714b469f45798af2318a051c91312da028c49849978bc6265a5b0c61b19fd2c562f885e316292c6e0068392961700b457ec019041d26de4db8d1695bf05c40b9804723a90d461a8845495bb119428b8f5f01f60f62534c0cf0a951f2e567802e8dc31b843c94497826229a21bfc52306fe1244247837d0f950dfe29184670bfa1f2c1bf849695af2b3c1c1872691470a7c45182a095a3157431c4acf9c5a1242553c0fb03312a8609f864694d3047c01748338bda2c3223cc45d022620cc23c4a6789820bfa52ec46d0f6d28d607d813493f717c456f49d98cfa32a249ecbaf126f178c5d549118a0a048c1828395127a05d2482c5ef174123fe643852f0a6e3222477c0b30a4e06d246ec51f1c25214e33d91c48e7317a45d5421590a6085439c41b78a4e06da464cb8b1b362eca460c4890601228e02782108c93003c324489d85b248a20d1c1a309f5224e16980d491130b2406a440394ce17a453443fd91ba056c008c01108060ff42038e8890ff0c2c592487d964a0c244a1484f81020e0a424c1cf0985097612f84b704b920e632c865d201120d60e581b2905f1acc488482b9f160c0a410cbab0bd22ec2400c0e7017500360068f608fff003451a47e7801a3fda3e5c00d1cd50bc600682f0842b003410a47c7801a32da3e1c00d1e511f0600689048f7300344ec47b7801a35b23d9c00d25751eb60068dd28f4f00346cc47a5801a27ea38ac00d0e291e8e0068b0a8f4300345b04445801a1112355c00d0d551d3e00692148983003426040d5801a0352017c00d005d17f600685fc8e3717bc4ad46b38226043c49b46a18bde31b223dc3370b4d11ce1f683da88c708fc778445b8be22ada210c5f115ad06de0598421036e0f5c58d44018ade370213cc2790bd217c456e42799c2a329210dc0b3054503d607a819398ea17a46374139a31645fc279907681eb17ac2f78ca480831abc10d86590081034e28d800d031e1f2c350812d04f1010628c83ed1d4601041ed40cd801a3d8452e802e80ef003407a4067823201960068d6280c714641f686af07b6472c239819280c30df4925402181d6022a00fc00d025a313200ec0f9029900462008e84801b003400f830500423f7c273884f20a10036010886d00421acc00e8011109e003403084e700ee156c09c8c211112027c3a740618042213c3d3806300c20592006c021001a193c008801d109e019439c81331a76)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11ee01f86230f9200fa1b1cdb9206d0d76453847a807f33b401f82a1a3d219e201fc03f05fe194433985c3007e0a84182870b00320bfc328835c807f0a8401f83630d3719cc3288cfe86c70a8401f866f19fe170c175820f00320d7632d86570cba185c64f403f807e278c10582a109de0d7433992230c9619446308301070204d4015869a86bb082c33785c324ba0d3c1ae83850d620d8c739435d8542082c1ae82e9246e04d407d8d408c0f26442f7896e86bb0a8401f85c324ba082c752835325ce0d74566895286bb0a8409e8ea5007e13bc09a802b01fe0d1430b81d3192e38bc32991c5110e254c1fe8bc085430a84182810b007e0d742768397869e0cbc640435d869e0cbc01f84ed0216131467085e90d4634d219ecd6707090a8601f89e3072e3e241c2835d07020a8401f84ed0ce61b6c92e8e670c96194434183010826042c0b4834f065e33842f48a991a0e16e47548b6e85430e5c7c4803f0b860e041c2802d0056083c19e86db0c0e195c17e82831d6a0a82303c38506be13b433486fb264e399c30388db05890e5e1cb803f09da19cc328830102160d3c1a9832f25ce314c64080731d1e201a1cbca1f0b8623f419ec669041619fc91b86e905d204641a78a670f72197c1a9833d08e20e5c60848fda4ba13b447e867d0d020d3c9568e0925ce002c751c4230d6d23f62e1925d041623f47518ed706a53b6e27988da9daf0c041768eb5869e329c7f64ea385fa144247ec66911fa0c0432d8e7291fb04641a78353068a185c47e80d10f713a868e283809d1700ac00c81349ca71c2c1824e09995a0d1235ac30f0d961c1475086b51d6922f618786cb0e0a3c2478192a3117917362b285151b410a566f18295069501d65358075061d112e7ce8fb30b9a3ef203ac50f0d4a112c6be80751fa1112e28786a50e0a4abc22587e500ea419a155c3ad0555188e18280470b3338240bc45118b323e3a14ac173203e346a01fcea30e0e00fc14a83530cf219cc325865105fe34b41808053026a03ec44392230c2a3044339865105fe1e1c911830100a604d401581891a5a0304383834f068a318429f838507e201cc51d840d9d16394a14ac3471d461c1c01f86730ca20bfc18080530216488c060861502aa34841a78353065e4b9c62982950a2239fc0cd8c7f04fa394c7838f0507623cec311840c9ca73c1c1198e529cff0dec03945118c2a1ca45308f5504663bfa14ac32f00a6042c30a82f31cfe0a5490685109d530914118912f076644e214ac2f3052a1446288819b070a0d7c7458fba8a2301cc19b8e8b1f0a144418a4e8b848a08c470691410b9a44ca73fc6150e52298412282312281314e2298cad068a3aa46084707993a14363e48f4a807f3a8c01f85c2840308fc11d823121bd076611d8231210100f662981fd06be394c74581d904520c5438387050a1a4abc100803d1cfd3a2e76f8ee90b9a3b5a0feca6308f63ea471981d9045207f41004e339dba3b841d38eda98a72a6c1af8c531f752a6e5358fba807f00fc54d86171c6511ee23d8ef6885729ac10b842b1f693a1e53582170d863eea719c3050e16006417f865b0ca2195c32e8ea3193f182464b4a9b8c2e2a6a559cab3190e08c47dd4c87a1c20ecc8724a9b807e0bfc751834f0646348454d4c53847608c487590dd0b9a438a559c0370476001254dc2ff0ca2196c32e86571c660cdc304832523fe37cc1c98a9a91ff23fc6438ab3193d2a6e2f086291536417c82d8e52807f00fc1a94afd8602205632b86828857056c6be418180161a0a01fcea318a6060430b803e8207178c4b6403f869e4974215803f102a0c040818acd0bc225a240ac20b0cd219d427781350056325c32991c5100d10ae67f865b05d62bf464b403f8cd219d4277803f0602195c08191c5159a17844b881bd8bde264a01fc29504160a14334925d25ce0bf409a8c8d005603ec1c2803f066e163c0058c62807f19a433a84ef16da194c3418887238a14541fa803f14d610aa0c0c34f06a63a14093811918a63a8c0de80cb059a1ee40c0820f005a185c64b447b9de20e9c77941bd8c2e0d4c7518e850232314c17e81bc8857178454d41bd85be082c334925d037a194c23d800a837b19a47c78b6d102a1ee201fc05b14c606f47978e531e0a00441d3803f0ff210ac79d4e858602040c0b742a187021a0c20c82a098a73a8c2e14a6b8462229e45383bf0766447a453c8a72251298e7428e8b074e3a1a530ca6b14c2298a394c72918a5394e7298ef484c308941304ea98db63dd2740c305008e1c2a3f6cd211d010a36780828d1db51a6e0c4888700e5030e7838f2f07563aa2039c69b0fd9001618a87050a1e4a8c35280730c86030c7be80051efd3cbe7808f2f0b9a3c92798c15b1ff635f2754cf311e761734781417f9e663cf475c817f1d513ed618a850f0d4a01cc32180e11f820eb47da4ffb877e3f461d6904a9f770c5428786a50c863ac27c4c05500ae0c127c2c6431f0a0efc1e58fba9f0b3f441e28fb49e973f7c0b683049d0332b41a9825520c539fe73f844b1d013c167a58f3d0b9a3c12783cf411e0e17347aa4ea39d46287a758cf8907663e126adce9f08963ac23f4c3cd0fd10aae8d391930b9a451213fc2ab04fe0e9c1434d578d264a940988304954b122c470c37d154901964708064993b) (ReplayFast.packedGroup 6 0xecc83c904d233a453c0e080e2820b45447a29053232a41ec8d782a903b60212020c0411dee0f0c891404187920eec7784033806632742868032807b44ac89283a7226900ce1a98033059e010401e869a820734b406bc8870cf1010601e80d7105600cc000839506a60bfc8ff863304f6010206bc03d006600041ca83530c662aac91b83010f0e010632d83e4807b00f46688033069e0cbc1a982d9007a1cbc17e81270216000436b8d210ce6497432688f701ae18d402087a10f0e0f7463f807314c20ac415540d99ea208c489e40d78c72030c1ce403d800200f4019403f87de14a201ec03d05fe47fc32d82eb06a60e54319827b07c900f61a983e7072a18cc029811914ee098a019c03319a2000401e8f290b860c14385804d006200647ef84ef10a60bfc32d865d0cde3a948ff882b0cf60d1c179834f06a6087c64f85951cea0d1429f83f1007e02fc1fe8192817f25942f48968807f0d742158e33002208a451e403d80660bfc32886730b8600cc17f86510ce6196c000803d066e16541ce403d80660c147ef834f06a60bfc175821f23fe04f41978d210ca219cc093810b05da196c32e80010cf6169c73a8ead068a3fdc068802f007e0f741c98297007a298447f8077a0be01da01ec2ff05d60c1410f816902aa0d1c1798ab300ee00f418a40779d8208a475f403f8fd60fac72740338066000401f82e9246e014c09a80fb1c720cb2020c0d906f500ce01f86e9000248dc029811900ee00cc9118e4d208d00ce01f82e9000219ec2e2834705e6170c2c0856f0cd248dc726865f0216014c6318f83055e32dc1968105017e30840ca832f24ba01040aa8d21006613c46898471017a114c1a991fb05be035c0818a6102f600446338c6918ee1d0c636417b846205ec893912d085a44c20bdc0f106b605ec845435ba23e40ec1ad91208207040c00883a308973cac4598f3687470e8c206cc7517790e8e6be8f2306b63c92081c1fd06b900fe01f8102862301cc13c426387ca0e8c04e80768207000433992230c9a0d4c3c3904680eb0f741f587a2807f0d4c8f4803f1d4a00042778ff710a619bc1a7813d0f0e19ec1a382f30416221c2e183810ade38ec61085970b2a2b3401c8075007a0c4201fc35323d21e1c000867b0cde0f9c2e182fd0ade197c7fb80338ade1a5c260836b07b9000601f8505000232740008033105600fc08182d504c616f46c641038066040c668440b9dc644041d990fc855b01541c241038066000401f834705e63a941a982ff060a3ca431b89770cae1c2c3418019009a3f7c27785bb06f6147c28a83f5020600e41fe8ba082073a1c3fb4033800200fc01985051e8500e638d8964806700e418086510ce600e4180803f246e0d3c192835325ce00047528acd072a18dc20580331be61592019c3010cae0d4c34191c50c6e18cc32e834f0646141492e8acd072a18741a382f30ab216ec1bd80792086181c00c81031c5e004401982ad04622472205c4ef12e61a2c48a85e7121900e601f850500020bf41ca8cfe800300fc280803919a200fc01c872f0a0a00021f3ce85069d000601c80010cf10e5e22688870cfa1adc00540019a42000206cc33723f61674005800e800305a401f834f065e0d4c16c8395241a042c01c86732446192c1f3800114c2320406c8dc4856309141198ec085573b44118909281b31a0c31a840d0187102c22a4001807e0d4c16c834f0002072c04c80d480df161472b4001807e0d4c01c922307ce19cc32592e7069e0e5490682fd00a60554907890106f6000419e807280030d3c30d81bb1be60d1c17986831b5a1464205841300de0364061800114960aac2db85b31a8d0aae74e8edb1d7903661188a4b0556289c22583b901b241143fc8c1a85570f14155406f872e01bc0618efb1db63bd2037c06f062a143c35286431f320ee47c9406f848a38340378e9d207e4504158912e807300fc01c85018f920c1402385050b3100e601f85c100710a361468ef886b3104c1c0430f8a220dea156d08d211242547bf908f210e0d6406c83e2851b44941df913483fb08c4365830f0a1e1a943218f9d077e3e8a0f5c2ad056a3c2201ec705255e356a01cc155007e0d1c1798d210b7600e417f91ff060a3f7c32e86570ca20bb417588ab0216049c262834f02d207ac017839506a60cbc191832505b218cc31b80b506f600f4640834703fa0dc41c081c5051a2f4423f873b0e8e140411482311d7d14065418a91153e2a2422e852d24850a365258ec10476321a0fec35d17a22a6c53181fd1c660ddc114828d144900f61bd89370bc600f201cc03906a50e5e837906d075a3aca01cc03f059e3d3c75a803f059e348401c85bb0216014c107833d005a06241cb82cf00a6083c01680251e9e18dc208866f0d62307434187e70a0247d2358c2cf25ce10746554295852a3bdc1d78ef2852b0edc1e49128807300fc01c839505291a8e351822d04623c3a351cef9047e4442311cef922560ecc89a403986a6188c01c8f4f1d6900e601f85bb0c4649740298169041e0cf453b8353005a18cc31b92e7068e06241798f8107e600cc2f18ad8806700cc2f186a2806710ac019803908951a8e0088bbc8c470e5401f447b86f60dba01fc03f0c461a8c23d86730ca23fbc34982fe8d47188c01f847b04ae3a02311c50d007d)) (q (ReplayFast.packedGroup 6 0xa321a6c5ef17890c9633d867d240e1a0432586550ab649fc261810103690c8e6a9832b03561b5a18ac77d03610c462c7873480af015c19e42c389e63d02155ca65079a1fbc3f44033855600cc1d683bf22c90aae8ae8f150766456a140c67b0ade09fe2378a5d005d06163988c7a823b19ec72c4025804a10ec2208a72804b2a4c21e8a6e8003000401287c9060900060128001024604b498a80e79fde4a92012c001004a09fc0c2811d050213bc14e835305560a6c07382df04aa0ac6339864b013d0aae00081850a4e3f641a742818fa62a9440d418580020a0415583530a420c145d78184855700040968281069e0d4c290829d0ee63f6214ecc6f05fd0a06000811d04fe3d84277427f8cf23f7c01291e7111909c63e9812f11c108e61bb8d2e804b00940008f89244a08e41c0838506a64724016835f044a002a11cc239025e2bf211cc5250a4e0e02012c239004a1b5c000811d244a206c277850506a60d3c11183971bb6158a11cc0250002047440d821512e60b0c341402580020474292852109de009208ec12307cd009633c8e1f03b63f7c00089110a42149c28d85250d020474096834f06a60e5416c86371616083c23a802523fa39b42a2841111fe00e436c8f10843f184420041fd92d2256c21f896280673c5c1d38f1a800300045a480331aae3fbc64e41c19f1202741af8c88806700cc0e0417f8a8a00d44be91ae806b00d44c5843d12d500ce019867b000205fc0fe830482ff49ac0bf803300020c1433d81fd93e23f7a0bfc03300021b5c0bf848d090e076e6bc830082ff000401986d702fe029e33980a70cf105fe0008b49006619ec0bf872d05562dcc9128ea5072a2c2c0c481db0cea10448fb88ff1e22250a0edcb730cf6002436b866f0902122491b83010cb60fc4517417f82fe070601980010cf619cc0e0867882ff00cc33d800102fe170c41191e682ff05fc000803303b6170a0f5c96912b6258c4af89ff12c1076e33d866923ce15cc7fb417f80022d2475280330cf60d1c102820b0e5a170c71b86830ade1a5c33491e70ae62dcc92e848119121224725859506de37641a992e708a60bcc0bf8bb1159a17ac7fc41c3887e2ea20bfc54501ba112c4be86291a8a18aa02dc4890dad00ce000805b0a3a00cc40a82fe8067016c000829d006634a416a81ea806700cc14e800100b605fc10f80570a3a35a422781c282ff0a7402d8033000205fc0ed834d03d709c439641db961635ac0ed8b7307e9076e92e800b0e59070e5b981c28333178c4b2417fa5ce0d4a02dc05b05fe195c0008009006632aa0bdc2ff060a195c4f840f18a8a104447f919d1e9a46dc89d82310869016e14e922500b603862e08dc080b70a74912861d006600045a4805b0cf219d432586511d4a03045858009060206240988383017a29dc38b91f707ea0aac20888ff01c2297a02dc00100b6076a037c36302f601ba03ccc7307fa259a02dc29d244a00cc5858189053a00cc1558001043e19bc11c805b0a8a23fc162807916160b1400483f5244a18741078131009e030491b828114760386008863306a500460708efb00223cdc7a9858918e10386118912d224e44dc898913f22120d5c07083e280b7087c337827f00b601e600b91fd090601e202dc66f04722c2c10f827f00120fd47a7922516920d1c179820f002604c40278ea5018248dc6d2835d0502066406e83530c661874657805b03761d3a06ec35d1e6207f202dc5451f7e016c2258a63002207ac078817f01ba11242978cb8855718dc1a9429d8066287a10fc057091601e2019c0010066087a14bca6b1c65087e17f82eb23fe370c10f829f06460d2a10fc2ff0cae2d2416680b70d0500ce1ca803300022d2414e85c3043e19e2130c7291825087e00081dba4b219cc0e0c683014f19444604033800200cc053820b040a0274644835f0bfa139c39340a780660004102820b013a32241af8353059e4b9c16680a716e61ada053c523199500d621d844112e100ce1a980010cd219d4019848b090e2bf2019d2e700020b3c1668b49053a19a433a84e708b22dcc2c08205043e002c341857309120c04083800116923a942a28acd12fa00cc01a8ecf0462292c2f18920806b20f477d9127014e3e5a019d137202a3d1c01a90548003000433d803303820bfc18286510cb6011c2868c2083831f240194103813a0fac70a40db870a0d7c015857507ba09ec09a923680670d4c01980db00020b54163810310560bfc8ff865b04f6037c8234193995a35943d98196820700cc06f820901b609543398651060204d40158189000234b44298381058e0b54081831080df01bc77985831dfd05ee1b1815b205a161c81241038066095406d80010cf6040a09ecc7718d614dc63440db8066036c8ff8c4d0066036c17f82eb119a036c66880db1fbe036c18281690066093c1638de105a602d48ff82ff05d609ec73087a30cb60554113800105e61fb406f8d21069e0c941bd861902160d1c47c83a120420e041eb880b06ba2a6c35a40db8066080c06d82d50b8205ea06dc0330406036c09e817b81be098209ec033040e09e40008d210066378406d8e611c2a0414339864d01be39fc63f8c7a820b114c6b288f881b749ac0194085810a23fc34e40858c46041409e8ebb1e6a3a347878eab1e9a036c1548084827b) (ReplayFast.packedGroup 6 0x197433d82cd145e0fac904821f044a170412e42cd85fe0c148ff82eb026209ec03a8198851b2fdc5f6839917c109c60028928848f0fbc56e40758cb601d20a3c1c50a32051c017420f9a164d7c692412d825a18a20f2c6510cba074c42441d787d60f720e1c575074106ae2fb8dd2833306642f685eb0bd22b8a0cccb110bde17c4574412d825a064c2d583c71949064e4d28d2b0a5a343a096c1070b5626da083c9a51a7d039e8238a1e81bb183c1b740058bda17c44c94001800a000205cc693254a02de0238304800b195c00287c905fd000600280010e0e001405b87c91b1d02de7308d990032039c0024079a2aa08b489c4001800a1f240004011a1aa39a48644001800a000418282ff008e194432d923b07fe3082002c0050002004410a8353069e138c03c865724f20bfc2a0824713620c940054079800a027c008c001000a004432b8c0f05fe1aa403c8dcf016e497405c83950b8502e6329839b0e4a2d7203cc0110cae0bfc354864b0caa01e46648b0b244a3324000835706a501e600080110cae303c17f867f06a609547fb401180220e5473080050002004460780b700f200ac00c846d0b861edc1cd82e90cd60d4c1a78899059a1aac42440b79ada08141058d6280f300146cc8207058e00b4466401f88822f0a008c3530002303c05b8e6103260b54585800503860c0400f81e503ae041c096833d14ee1ccc000861d048e0d1c31b8633069e472434183e501721b4c28d81ab07ea24040e980dd00f2297c37892250e6a2b4c1a2819900220ff42978c6a81bb1bc4179873506ba02c406e828d1179070e0008c0f03260014174865d0ca2385c32d863323920f946554193816e041c002800103261ccc180812d0386083c19e8eeb03ca1bc4259873504e209e21a2c6a1193109c6058826592aa07662f4894e8387000412a8c0e832702dc17682e905fa064c175820f009e001480e834e832719449954107800a1494097881b1f1209c43b981b8816f3984002800123fe0bfc6b6865d0ca2196c05b810706ca4724469410785aa076205bd1ff1fee001417f8e6123fe35b4175827b0cb6037c05b83650c320e8450f40b7800a0bfc32880011b1e47fc182865d069e1b4c26181d311310016000886d000902c679887f6804b1a0433e867b000e36a47514005800248ec002865706020bfc029800106a6091c00583ff203204d2002c005004a0e54000866b19920ffc91d80b701620d4c000866b0ce60ffc91d8cc919fe19749128e610db60b6431b81d906ae481c65440b7800219ac1ff923b199233fc174865b0cba48947308a2f0de607641a94025800a1b6c01240b19f120cf4794402580020ffc012866b0ce648ec00285c3016e02c47c48f290406036c50f40b78d06081c4f680ad016d02c6000866b0ce600942e18005000219ac33980b124d647fa058c0011a223984335867307fe48ec1a9834f05a6095430c83450db20c1417f882b24d2074c32e865b04f610743bf84c2804b000433583ff247600141e686db004a0c0417f8f831f16082c188827f06b615c493e81c306a500960028001079a1b6c33580df0de20ffc91d865d05ca196c17482eb020e18241f1820b1f1202c41828dc305460a940858265059a064c20e83d71bb22db4255834f065e009218dcbed0bd22f9a012c4c507ce24bc1f980250636308c60f840318650c6e4978435087e100c5d8831b13dd100e22083770d1a41821f3c3e714762ec4227807687cf13141f384030049113e4f3831b183214bc60b431b86361c442d292450bd2324a224cba31b4e2e9a21fc5e919e110d64c68a0119be371c68f442d9712275c5f789571b8e2f52201c40316f22dfc2be8b7c8807391422089d517da2f4c6e38954880317a45f843f394f629444928a8b1b8e26a21f3ca43133a291451f891b1b4e28da1f1c001247619ac06f865d0c12196c1e683ff18420f8c013838506210f8e3d1866d0c2e0c1406f83eb0e260d4a1e6c0df07fe48ec67f82e91fed0d6e34b82808623025c04e80cb1b9507661678d770e9d070e9738eeb083900161ad80010cd619cc1f180050386170c00086f10cd619cc188839b05d20d3c7fb8345041603443d141c386b60f8c1f3800580021bc4258866b0ce60ffc91d83050e1600641cf80df0b360012012c3cd047608c48724005800248ec1ff83050e1601340188f29068e0bcc002840308a607641e68bb103862e82002c453000a07641e68e831d8a101c206400588a6085c0128f270d8600121f1c35b07c60fcc2008352885717a4523440180020ffc91d840105d248dc029813501f640cc7a74401a4ba0004335867307fe1bc491d8ff70416170c341852908d6100426185431131100623581010f1a12b464683930f460fbc74443f387c60f9e000866b24d619ca1f1c0010cd619cc1ad83e70b860bfc32d923b07fe20ac6288353060a0ffc91d870b009a004c17f865d23fe19ac7fb86170f5a1b5c29482a30a861fac1f143e787fe48ec182870b0032004c17f865b0cba20ac8ff80df119a0b4c163827b0cd648ec06a904707e61a0c294854307c7130c080839287470e8c26143cd9dc208a477b43a382d212e21cbd25f06950d6e000866b199248941ff923b06a60b3c67f8e610cba0bb41ab801916162bd21abc2cf0e9e0e7c6bb428d86ba08c43fb40418082))) (q (q (ReplayFast.packedGroup 6 0x1d60818a2e80bb2d24008405b8a2a333201dc5f1135500e62f489988037436c09690d88023004400d80b9049203ac03f80ed007600e4729820704ae190402d8c350701016e8f581988077006c05c807f0072394c103801b0172033c000807f007200ec729825701da03ac008878501be19cc32680e7023a18fa01dc2e9246e28d45ac4039803602e40768001049200446bd80250e59006e008800100360ba48ff9237041200e470f8a0f026a03ec5ac80cf00be1d8a01cc01101be21b400d82e9246e0cf48ff82091b9e19fc00084e7026a3a2c15680fb0312483c5ac832d00be49a401d85c1238a1b5c56885150aba174c01c8073125617cc4ad403b80360ba4000923723fe082400884e7026a03ec5ac8dcf24d2017c196920f01be21b47458189055a0cf433f82e11b3619bc63185d5110e27648f5826500733c441fe80b1027900c61748dcf0331006e0088001067e00e4009802301a200c400d81350a3a139c436854d0ac100e601c803b040e3f7a01dc0390022387c33a864b007500e602e80390eea081c38580191e52373c32b80750002004443680df1bf6062402d809681473fe404cc5eb037901b603289268073004401c83010ca2332432b803ba38a066201cc05d0076004406f80390a3e1b5c03685c116c101b600880390a3e1b5c50f40398022037c4368dfb0002017419f81991992170432882ff0412337409a802b031201b446480cd007101b619f806d01c63974066855d0dae02644c780a313020e447d540998b5a265a04bc33f01fd01962f785e917850176008805d00ca20fc180406580ba004428e8001067e047c0988097091e01941c1835f000e1a0a04bc65d1c4d01961be806480bb139c008405b910e038a008c0010022032c3749035017200c400d878d01a215243d580cd1e222064432877b10e100c63c6809701322b342ef86a70f3d0046018820700b6373c17480db00ea004464a880680b700c46e786510cea00c43ba8489102a373a018c0110062387c50f4031806200440428a1e8063004401880011a2d00c602d8e1f002205ec1018209191200c42128caa806305ec1018209191200ac02d80110002122c244805d262202f405a9269028e11440a5841b0062481c071405d891201745c280c70d050176244848b00220172036c5df03820d8a02ec4231955016e0088a1e80630cfc46480cd128500460008011050a373c10387750cba194432d82ed05d2036c03a805b0e163ca400c8031009a0a94164805d00da059405f81650bbe0cfc328865d160e0e7c0d480e312e609744ed845280db37ec6458fea80bb000419f805d00da037c22c80fd01ff232406680be81fb107437980e280db114c07e80e300da16fc0c18e7680db01b407ec453067e2324066895b12ba07f44b2837922b901b6229833f00da177c01a915d22de0f1478d406d867e0d8c03680cda052056c761406d924e16d46418cc280bb13bc2628001067e12b425886cd037632b407e83fb13b634b412780cd067e00cc1ae85df124e017415987f71d6210b43e287e500da050c1bb8539179103f63668cad09de12c407a833f0066249c3fb83750fc9033646480bf019a2ea42248b7480eb081c41785bd1ba9016e0088dcf05d2197417587750262322417e82070ca2036c000833f05da196c02d8075029e15140b28b070bbe37fc12e81050aa2253206dc0b90492029e07582a480eb3fac1b2839b18f5016e008805b0ee90046008824700e90216277866b199101d607e8209051a01d41808011026a03fc07d8dfd0056323410180db0002089c0e18b0703d62d641958225019e017c65682e124d2029c349839f12e6059404241eb960e082409a80ff0056000419f839f04f225cc0f58b85068909e63358fea838704d407f80fb1bfa00ac277866b0502070c1cf84c323ba476c34980e304f101d617487a31eb201d2146c0110332091e2e08d2c83d725cc104820301b6000419f81eb119242ba0f5cb070406104412b867704f6186481741c396b2017c40f41c191b216b449340e3867e00cc05885de819b279c85840a785e20e7c25d40118cf6004434185c1014d004607e8203041232242ba802b0bfa19ec00082cd00220ba432f80e30172033c53481950a2e0332071c02b0bfa038c28b83ef19ea152c066417f99ae2502071c02b029e15140ca81bb195a0b841ab866912fa089430c837b1b3623e4337894302fe00d414a8f4720aa038c8a940118406000417e824701720924050825701da037c2ba827b03ae151419f861906f6070c1eb81c10cf2131400885df12fa07ac01a916c8023151419f828d0022232447f8ba122da3ebc2039160802318940084247848e0c9217ec02b0a2e0fbc7af42478056053c2ba867b05fa091c32f827106af19a42a28f1102ca04b43378362868b05942ef825c859b03f4101820905990b8606782e0832b06545ac433d82021b4c19542cd99120b34192c42503310b3664485750bfa19ec17e8cc081fb0bfc3288cc901f9087e78e83ad22cd03f610f83050e16011c00091ff067e03f46fd84ef12e605942ef90ae84bb15144be917081fb087c182870b008e00048ff82ff05d6196c328865d01fa0974067827b02960b342a483e5098618642cf85bf04bd0b364ed819884bb0b84466421f85fe0c148ff82eb092e091c098865b0ca2) (ReplayFast.packedGroup 6 0x4712008c01b0022148436b8031040e32aa018c011053a006a011c0230062373c50f4031803631bc008402380363814008401b8022008c33f86e905d2328c8ff92371b32373c39982030216354c19e8575006602b400d839d07ae0d944de85070cc200c4112806d0b82387c191863b0c7213141978253087201bc4be809b17d6260c4bd8593130d026e4ba84f5130901be03781071e2100c61b28c368037004401186e91b320ba46e78d530e66328c018806d01360274056854512e6006a056c18f0a3611c41f783d8813b2c1c04dc06d004600441748733194613ba036c02305d219fc00886e91b32373c6a98575013500c6011801105d2373c6a986e91b3200cc47c8575246e1ccc1aa91ff0412080c651867f0002095412b824b00620e04229809b09de25cc036837b1d5a034c078409b88da3302036c33d02ca05fa019c01100461ba46cc82e91b9e354c2ba91ff0412080c3998ca30cfe01b430c8031960e09fc2774023802200cc6cc809b0026008c01881c704c6149c0ff806d100d00ce00880ad006501b670f8cc900da0212019c011006200cc47c802d143e081c10d406d8ca21cca019c011006200cc04e8e79100d00ce40380310aea0e74229803300220d7c0368199040e394406d406d80e603d2019c35f006601b412b8fde80db114c20880f48067114c1af801110360fbc1b5800100560cfc33780b900da00cc07a40b98022095c6c780b909de033c8ed8b6681fb16fc2144031802200c404e80fd1b3203fc06f861a81ff026c35e8e25073d03f60088031013a00b41b480fd01fe3324334861a81ff38946c982071ca220ba07ec031002203f41b4809d01be31ea04ec09d06ca366207ec0df0c2901fe2ba8f5903ad00c6000833f00fe001c00891c9006101fe018801100fe039e8e480bd8c96332203fc011013a36641f583e90c2a16fc334807e8063004401880ad9c3e33243288733060204bc0424031806200440568de10e66197432d812507020dbc3d3809b07ba185a056c011015a02f41c0812f0e5d02f640d8d2c815b00c400885bf0c2a06646e78207015a09cc1c040ad8cba196c1b78e551b3100c601880111ca21ccc32880bc80cf3d8c5f1403f8822095c04b40318262004404e8d9906be206c04280fe802300fc374801100ce00c46e48001023a0004008803f1b9200c43748067015a0ba433f800f0b3a039c70f861881cf0ba433f800f06d21cd468b88f90b3a0dea056c031015a147c4e1803e815b039c018803f0dd200440338dc9000202b409680fd1a2e23e4098ce1f160e1862096c02b05d2065428c84710a960e9208ec8f91a2d03f601f9237002205b426280ad01ce00c408591ff03e61ba4033802d246237241748de10002017c0c88d1711f215d42fa80fd0c9e19841b783710cd219bc1128c7b1b3618d408e41078326041a08ec11d08fe1d0439d853b0f1e04b409a813d026227ec5d54131826220a209ecd95176504d657d85f1041d04b634388ff163626942d6856b0afd047608e8c8519d6335466f8ce519b20e442d6852d2345047647186870f261e6439e85d7023a04b40988421175504c61e58c151e6d04b68cb91370aa6161c66d411d9b2a2e8a07ec03f0dd200440338dc90062039c174923724d219fc1b080fd0839040e67885ed15e503f66648cac815b00fc37480111bc2019c000866b0159039e018803f002237246f080010206345a056c6e9246e00b43e082e90cfe0e8c02f8b5909fe1a0a018c01101ce038c0184097815a0ed404b9185075e45ea073c03f0dd2004403392311b9200040188cc90c9e193433586690702345c07386d6815b02b481e40b1976a17bc5e640ad9cde46041d89176812f0eec1d4919880eb0fbc1b74031806200fe01f82071fbe00fc6e786511992047409686150022378403a87911c2a1dd4175820701ba025c5538df7015a0b9432b8001067e1314272816d02d2399c0ea868301fa02c417284c501fa196c32e833f06f604c420c8e1082634024019412d823a00446f0803f00ea1dd46e782eb040e037404b8aa700020cfc2df8b0703da05b40b48e67053e0a8c12f81d51871047e790916f076645aa08ec0111bc200fc03a87911c2a373c3288cc911f203fe06f861881fb249c05f88c911b215ac2f48629184e33e435c4075802200fc1038dcf0ca2332406e8075100d03762768fde80eb00446f0803f040e01d43ba8dcf0cba194432d8df70f22385406e83331992000419f838108a601b407e86770c320e741f7836501fe0324082c259054903fe113825b0592104422280ff0a8a23fc878916922c245cc338911a81ff052425f40fd9b9e196c32b865d09ca1a0c073c52907de11ea06ec5bf160e2c3c0b6838104be037419b83f7073901d6727829e807f004401f807501c713b470f4075802200fc0cc8a1f1b463784081885f00ea385410180d18aea364a05fcbd5171e0cc45bc403f807e2b1a058c8ff04c245ca03fc571240e168202ec22504bd00fe02e8011007e01d4101820900fe040c664864d1b2501d633d830505fe049c32e86510cb601d201fc011007e02c410182090f4a23dc05eccc9033100fe02e803e81630c1417f8119024e196c1758e55005d00fe2ba802d1b2600fc36b4097828e071401187a480ff19ec10482030206364c32d864d0aea0c047c183110f49)) (q (ReplayFast.packedGroup 6 0x220c6c8852b02ee290a201ca1706162aa21ccc10f021a2ca20d0c2b1000204dc410840310fe0e5451d8ab705aa37047ff82491a322e8202dc2b10cf23f743398669098a193c330841d0022109402d8071061a2e445c789c5173e2e641cc88e707221d0439d853d0b461d1c1e9856d1bd232f41b98b9b0a562e4c3578b8c80b729044ce8a49147e293c4738391021e1cec3a287470bb237a465e81a10a56016c52144259f6e28ea20ec41d10fa2e2a20ec41d061226e45998b2916560e4408788e70e761d143a385d91bd20684295805b055d10765918b91171e27145cf8b9902820e4439d87450e8e17646f48cbd0a562e4c0bbc51507be05dc6674399947216cc5cc42af96562ce429b8b2c81f7092407d411f823e0e648b283b91e350a2e9128cc91c3e17046e0864f010a4a943098f1884974d9c22241b788be06da035c28b04960dd403590ae85171074157828a884717a449342af808e061c20e9091045a4282145d09104623b32125c06b055e47fc91b8053049638e413e424ba14201ac20e8cd7147208b4848406b85160cfc91b8d7b049601ac0e786f10431092e145833f049647fc6bd870902e5092e6bd833f051647fc16d923700a6107494f86d302ca1a8c21189211c72092a211c28b07d60cfa16dc2db07d50a2e6bd828b08431bc40bc808b002a011c20ccca702e10a2e1458173083110768f382228833059420acc3f1269102e264829e881312bc2538648837706ec13744038d6625744f2810d16810ff64cf8a2d021a247a1fbc67f0c410fd628e84e8863b14bc0be831c87e71b5c6dd868287df10248e68e7d08a60a241c08e0b12761c321f5c2e901790fa6268924287cf14cc34a8d0c87c7027c22a4327802e0c9a1ecc2590cf10f361a781d31cbe224a14ac2950c450bbe2788544804b0064063867f008a05e4076925f0049081e4a1830b1475078e2768d7103c619e20f3c51f0ac1078e33485c2818b13541b0404f84ee0b3c66990311146031410f804f05de078c3e3820713b9052671d81e702910eae2058e3107920ebc76e41b98466091477740fb837206d407d8e0282a305440a780cf0d910a8e22282a2873f445c1188f1485570e7c155439b87360eac1e28ec6878f14cc263874d1a190ed619f8006874716541bd42e3819e0b8a1bacd97149d0af615e8a1d14b20afc54242bd86ea0af462543a18022079c05e439ba16a0ee476240d181a2159219dc67f067e001c1eb824d03520cea1ccc3cb07623c5a1bcc4d100cd0b4620a808b05a20a9218ac011262a105404583790d820c0c067851b06290df64de83f0847708ec52d4379882a06e21bac2c115a90a36146818886df095c1524213805200541094365952e0d945af419f80ea1ebc1d3819f20cd0b861b7886a852f0b8414b436f88960ecc1df917886d714bc91a922c86d3044c3aa4365860e315a1b0c6ed246648b21afc53306a90bc626682f086bb14cc22082f486b74c9428943578a320fb47af43558cca2ac46f3856c868b0dec8ce432d8cc63572192cc490f323b9a178c2f11b210c8e2f68b128633134c12ac53304aa180c3b08554862314cc17a42fd8bda2bda17ac5530e92144a178c6030ec23402175c4d318f90b9638c85ed122d0b86114835c85af17fc6a742cd845a455a164c3310a5e1e540be862c854f0b9c332817d08c235cc6f685f50ea61d5c30285dd0ad20a9a14eccf70722199c14e425d86ee0972159cc490f321c7a156d34911710a7e67b829d84561d0211dca5706ee294a11bc52f150d080611b82011db23b5211bc237045208ec776428d9e263242142c5ef06ee2d1a140c37704c509fe22081d484f31b8468642738e7a1d7c680426389a6198c1c885331c5509860bb851908e509763a085c70a7615fc17a850a84b710ec697425589a61174299924284a713ac58341af87da484c4848d93002e06ba125c5e31245091e51985ed142908be32b91c882430be423f40af824202ba10fc02d13ed086e2f48c0c841f3e642c48fc6841311042ab41978bea065a103c27706321de438a42038bc62cd2099c0530d8e04ca0ffc2e7170d07ae17781ea83fb08a410b41f18bde2cc20f6c2e708f107ae2bb81f083af004464e4003845e000a030c46700c1000e213800283ab19947f841c78bde2d320e2c2e7146d064e1f88ea68307064c0c1403b935a00ec49641c39b4230920e0c2d71b3906f62f985eb163d06ee16392ac8353019c464839111b106562f785f11571064e2f785f1143106462678d00830728842f98a7082ff2c5454b417b86e638aa0acc41513d610720a4c56f1c95051e0088e4c805f1f0c01741438bd617a4622412d825a291a09ec011044203046d94135979a04c62f48bd2825f01945ff85eb177904b62f78a3c820303bc22a409b81360402092c5f115e1047691388e6820f19943318d04801b003401740759c3a3f9a01ac03503f900360068074820334dc2f68b0481ff17a407ac5f1159103c65fc879b1729036e28d877c81a704045ac81cf0655034602f84ff16b102f619487f3068502e6379839f005a0342056c4eb1c3d02767f281611d85026e2f885e9161101be7f281592051008e0378023043d01be8ad8f15076e457a036cb031a3500ce27386ef0e4d00c60a7815e80470f0c1d48f168037249c1bb80be8023006c0118011017a) (q (ReplayFast.packedGroup 6 0x2d4a08bc9f50bd227e2058c6f1069e37941a980eb084100c601881170162061408989d50cea194408583010bd2131a0c2c185006204d208bc22b030a00c40e786f1042a045c5e38bd309c62f2a08bc215021600c408b822b0162073c378811112920f1c4a6422b830a02c4018810b23ce2f3c089811113a2045c4a841858062042c33a864f23ce1b940c28bbf0bd630120c2c6750c9e042c37586e51a76124c01881cf0c9a479c378849704562f0c2f28185181108ae2f584a7176d02c633a865102160c040188b370cea19441808aac806319d4328810b060219848f386790de217040588b2b166628a45928b31072200c414f8b28806319e42e086750ca20c0432786f10dca124c11589391c16274c01840b18cf2170408586750c9e1bc405886e50926382c11589d3029e057c4dd422b8cea193c37284931c161bc420c40b1839e042c33a86610c96479c378822b178e2f3c5d18bcd072202c48e489c909d204fc6988bcb099e133425284d70b920cbc3cc9332816302c4115c6790b8219d4328810b0602198432591e70de20d341158bb70bde2f6a115c6790b82073c33a866123ce08ac5fd85ef177d08ae11584df920a2eaa115c1130456273c5de821504b62fc2115c4c9072211742b585ef06ee28f411582f709bd0d3608991c9133a27444e584c7138e0e4414fc4c906ee0a7a0e7c6750ca2042c180864b0c9e2ce460081cf17aa044c2f789d723922f120e7c6e50699045e33a86510cf21bc41a78de306a605c420c825901d61ddc0e78015022e0b7c477878912010f1e088810b078e25541a7832f154205c21e3c5ff078d13a633a865102160c041cc84e902e224d2274c6750ca2042c1808399022605c44a344e386ba2e8a26bc5e90be22f4c1c78aba899f14cc2968bd50dd62fba263cb310226273a20cc419069d0de62ef83791191130e2d585ad17611306602839117c112fe51f8377148d12ee18684b98bd22e5a259ca4d095f25541868b9c857f286415f8a54880f101c05444ad8322251a231c4631e1608c48864463845a118a255c5c11415125e5dd85ef17e1112e2f785e3177636145fa41499c860e5475740fd8bd617a407e8bab088213342258bfc81fb17a42558669092e15bc24c8bab088213341f385f511f247ec07e814889571074253c5e906ba2eaa24bc5e917790d76266835c84f3131c13c448186e61202245c0111235105649482f300b617041ca8414890717041658ffe89031ce45d8848112b2000449a820700e71704039448190fa0d1c0088fb712350ff626c84d717950fa61fe810f0222266a011c06700462e921adc4610a6e0d6c1f4447d800224d2227c5e914990e6e1cd844e87ef19f41fb40c5821e031212dc37304b505664e9815888f736ac9a6821088eb135c7f044738caa20e2238c86d08df13b42b3856100da475456f801503a2054a1f1c4ed042906e60dc8f2104624472074cc5f01d20f8a168cf4305a10306060833319a505f60be8e63063d06de39e8751036d11b65228467972a0c1c597418d831a2262228c45113d2280a228c5ad0b62281a107c20f1fad07de61f81f71645113e86490bd075a3b42225c5f907cd01860308189233a1b6c2a24449908e2ad4222c37317490bee70d8a29142e07ec52341f7861a361a0fac1f7153a2c4c0fa8b64851701843e541418cca117423e4073a44600ec16a8dc10c8203b4145845480b700ec02d8073028230b45ca8b2f061a00445224141807601cc0a083951c89050601d8ec900e7016c0a082fb00e510fe2f88a1680e701cc5cb8011061a291a196ca4d00222cda17dc6730c96016c0a0803b0bde10a40048d2c852717a45ce4191971e0c3451f41418002016c21f81910ce619ac32585e905260e540a08be0852717c402d803b080603fc0ca82d50c82114414541418bd20e540328b37001205045e941a790fe28ea0c8c679098a19cc335864b24462fec5ed800116620c2c0a08a47179a2eac1c8853300f6273c0868191065a1d7c3b0832f0bf61bfc301826f034e1d2c561829305f510fe60086730c9600ec69685ef00122f1221ac5f11595007e21d801e828313542999241028110b65cf8309061a2ce40088a4e88532e34184830d164e004451e42b19656004452040999732098c5c8407396620c245cb405b929e016c2f4895480b701cc4a9894f00b6250c4ab803b129a357c4a48533096a19cc334895106f63f32039c94f00b6250c4ab8d5f129200ec4a685330ce619a44a885ad06a9016e696803b80b63f8c01d805b1fba02647f1895b12da0e042f4807312e106862f48980813306841fd805b1fba0e0404c80730bde2592039cdd10ce619a41bd82b10c8201cc1658020856319cc32580d68133016c04c41a180b617cc2f7893080b7374402d417785aa3ffa02dc05b05623f749118001026e05dc4e389d1139627244dc839102220dec80885ad139d05de02d81770a0a068472444278bd22f6a0d0c05b244605dc28281a1084b301420ec5e917f5068602d922300020ac47ee813703420e6433c867302ee141432784c507220dec80885b117a63034423873b0e8a1d1c2ec88831b2214ac5f685151bd505de7ee805b00020e6491181a1056204dc339864f0cf213140bb8b33165628a42d9839106f640420bbc30b1482292451f8a4f11ce1cec3a287470bb2) (ReplayFast.packedGroup 6 0x400c0fb403d82aa007c02d8021148e17047e9867b00ee00245de401f82ae073c2c080490042069c00f886d007a28dc51f8a410252239c22e873b097a15ac523403d90da04340aa805b0b8200f40ff8be1181a2f4c5ff83770ad6050201ec15500b60c240ce80c7007a131443685a90bd22e045ed8bcd0cce0e44473845d0e821cec29e8747097a128c2b4878102b609d41e984751b8e0dc45de81af17cd007e0d38155039e067409b81570092016c09685c11c8a043400f86db040e02c43af85e90bf62e049228be6840f2e1c5e98da717d9007e00f84530702401403b840c82af0554024830902ae080c43681cf00b616a401081a7018e00f42628207149e290451f88e70e821cec2d187471966364452587fd1485081e0aa8309040621b402d85c1040e2ffc6008bdb06b627645f3420782aa016c2d4856b0bd230345f08bd30cc6239c22e825c818f031c02d420380b6139c01880c682af0124184815500b6055c063cc3f0b82031a0abc15500b600840d3820707fe080c5228a4f14820d745268157148d080e33f80090405081e0aa805b009200f426281cf025a170410182070413086c60042079c8a198c10385ff0bd21da436d8be6840f2f4c06286db17d904b60e78021148a293c51f80c514861b6c09641a782aa016c0d385c11041080e0aa805b0b8204ba0a4cb9502922fc20e7c15500b6073c2e080490612031c02d85c104ea080c2f48e4084072b242f88bfe83e310d460041cf8042073c4ce81f1148e17c41ca840283e300845278581149a17fc0f841f7947a1b6c52141f1934e47242f58a3c818f12e45ce4049804228a40aa805b0b822ab4196402182aa089c0e780210616089c02481f1164e36146278b34809305540e78031018e2b3443f80711be213740248e90818f05540e78031018e04da0e7c15503ed031e0aa9315018e27c20e3c67f0769063e28e84db0ac1029e12480a7254906367b2849b1f89062670785608253199c52440b189b2082203bc5eb0bde2ffa024ca8d0732272408889b8807f0a940248d60806300c4000803f072a010671f8b308063000401f8b310bd2000401f8b63040600fc018800116c500c60008041007e00c45b88077165e071c71b875b16a101de01f829f038d010601f86f100022d5201fc03f00ee02c413791e70de22f845e98bb117fe1304264837706f645da01fc077016209bc33c86750c9e479c3788bb10e4e1c5c2a28629249604a422982e10de608ac020803f1e9a46bc8c391ad0462111a01fc03f07860eec7a3403fa3060f24795403d80ee02c413782f30cea193c8f386790de22ec401e87270926492c38b87370252114c31485451e260624170403d84de01dc378818f04de01dc5d880b105e600c401e8215026e00fc5ff403d84de01dc33c81cf176202c417980310cea193c8f386f1040e00f413f8d09031a00fe803837717a500f65d8822714d20dec22c803f0822096412882490c263ff401e8f57200e404c7fa82a9080d09fe01886750c9e406c0c6c1370a3606341ef420797620bcc3148545203627f40c484c12339073e03b826f149a0c2c4aa418f97c225542658bd280ef02c417986750c9e479c33c86f10b82073c1a6818f040e25cc249871702521cdc3068f130a8a0624111820100ee18dc14b88fe840f063c13f834d03f2073c33c85c101620bcc01886750c9e08543938395083204dc1068ff31d260f0c103418f84fe0d340fc81cf0cf2170405882f3031e00c433a864f0de20e3410a8727072a04dc1068ff4871b081c185894912ae25342f78319128a492c4a3434d84fe055c33c427f8cf2170452381cf0616253a0e7c39505e619e42e0820d05f609fc1e3818f23ce1bc45d58bdb039e2fc213fc3c70cf21704179818f23ce1bc41ca820d02ae3abc2f881f9156e2af40e7c391099a0dec87e41578b820e5421f40f597a217bc0048bc08163055c07a80b10cf103d633c815701ea2eac37891e7033617040c7839517b60bcc1c8820d05f6253c26890fc82af03d41378bfe81eb09bc0e780f504ea09bc0e7884d0de22f84606837105e6063c01886750c9a479c52685af03f21d9c3b6878f0bb63fa45c3838d181218046868bf70616055c4aa41cf872a0d4c37886790b82073c8f3819b05e6083417d86370756116a0abc6790de2055c0e7806c84df38d430e882104de19d40c7835d0bd22fc42f58c61177909be378842682530d4c474849306a604a412c8186845706240168224831f479c1158e1f031e352c2f48d54831f1bc48f3834d0456387c1c7818f084217a45868d05175609bc197827e884309d458b427f899a09fa0c7c18f1a650e3e2f884208457479c11585f117f508ae8f3822b14462a5c1ca844e84570d3411582f3006219d4326864b23ce1bc44218bdd180e2fec5f98ac503f20e3c5c18c03071b0e3436b438f9fd21bf4380878f0b8e4ccc3ac832f179e0e3c0048064871b013c30c838c884317b46a4418f8bd234f20c6c18f031910661e386790b8200860108352878f19e42e086f102ae01b42378515069e3684210434d869a479c14f83c708322b942f88cbe883317bc2f98b0c878f0f1c2f783951a910f1e1ca8cc6869b479c2f585e9197e0a7e6308674845700048f38b3282af479c33c86f10aca0d4c0ab8de4839f021c1a940b18b8202c20c2cb550bd2))))) (q (q (q (ReplayFast.packedGroup 6 0x146204830e8057004400f40218a5a46f4230866707221334576401b8042006c0488095011e00ac47287e300a222fc22f81a280a300ac00d87e3004223940488095011e0ffc46a8461034500ae0588837004200ac46b8021003602d48e28110805700ac03f8091012a023c04980bb00a217bc36b851d116e08d422f875702fa17644338437034a3474408405180a2023205dc01b016a014405d91c510e502ee048808f0126031c3ab85d90bba069418f810b003602d4048808f238a02ec42b8437246e2012063c091012a08d405dc01b016a1b5c8e2851d112100ae0108091012a00ac3b885cb0176031c27c852b0bc617942f088fb0c4e227a063c0210bc6235a05dc091012a237c11a84fd09f222ec467852b031d00ae04a8093017617842e7802b185d02ee00d80b511ea17bc8e288a08163006c3e788510042024404a82430da248743488830811b17bc43d40218042043203fc01b0f9d008628c807e8037014405d802100361fd42f98721104d008640b88510042207419f81c701220254047833120e206b47d6402ba44a2102010c85100560084049833f212d00ae40e8331102d008600d827b005a360200dc10f02820514046871d021e006c219808f0126360c9ac8f9b2392024c047843303923d6c7d28d832412031c7cf849d0239006e0a2808d0e3a043c0478dd9003619ac334833f10823804199802b01620724010401b811a1c746ec801b068200ac3be81090c4219ec7e5402b828a043c048808f1eee3dec7b8868510a1006e046871d1bb2188433d8d85003500860ab818a80370514046871d021e023c904873107e20df4015801b039210bc063818b023a055c7e28fb9031a00840968878804303dc3ae8553074e008420288a88043008407f888082af047404781571f9212747b3418b811e3ebc7d58f5d093a231c46a852f1185006e0a2808d0e3a043c048808f1eee3dec7b9801b02ae0cfc7b841578d0a0474478852d11c9006e048808f07fe07947b8801b119105160878091011e05140e68f68828b1c742a4408d8e42051438e808d04ee1ada046c71d021e10cc0c583430d6e023479f903104ee26cc18b84330ba2062c0c98889043d05160878141811e02547c3412d8f3623c208ec87511aa0cc442e41118bde225a087c0b3021b209c2f7883a81ff207404880950d221d5c2ee8093063e215c42d8d7f10a903de048809325fa03dc43b88e5063e218207bd2fd243a024404a80930d2213ec190886e818f0724904866b0fe20df203fc6d700fe1a0a05dce0500fe027a058cf971faa16247e2407f90b236ac33f828304cd01de00f893480a3014401884ed09ce000403b852101f602540498e05013e09b41fb829880ef0144018800109da131403b80b500fe24d43e68683021e1454347880e80ff02d401884e109da13148e280b100fd02d6362885881632764058879d18621eea058c091011e044434784490fba1d142ec843680ff024404787d50f62225408e843680ef014401884ed09ce000400f87b480a3014441b800100ee007c3d4407780ee00c427588b1110248ec46182b311c901de01884eb247605542628091012a023c03b87570bb2177405a81df016202ec4578c3d086e01fc39087da817700c4275809101760ab445f40bb8a5a118491d803109d601dc3ab85dd03be02c42ec87530c061cfc2628091011e10dc05d884124860ab444740bba44a208456d8c290fc21c8444f40b580ee1d4c39f880d100620242308adb102102c603b87530e7e216c42a845f15b6219a03bc091012a08d48de88ae80a30244047803100a200040318077165e1efc91d84eb118e22145e589c30e3a14643ef889b086e489c614407780c60144000807713861c7428c80b10f3a1f8c3ea923b0fb6096c3e840b18a36145c3ec407793862dcc28c8077016222442f788b6816300c42628091011e044c21b86d50e7e11fc3ac807f80fe48ec24087b080ff111444a40779026202440289352476203412d880280c7000400f40518002014403185eb0db6215a031c0510122023c03f871d00ee2cbc03187cd247624d4401810f01621c8c0d240778122023c0ef87110b4a10dc2f5807680ff014403f85eb016a02e628b86d6816b1b6c448407f8bc22112031c81301fa2032028c0c71096000438e839500a212d403192250176210405c80f7016a01fa07bc22311e60b540e040b590820244047809301ee02d47b68f9103ba140c1a8863881ef210403f8091011e024c7bc8fa70a06083a05ac08f0b0a161c7e485d31f3d01fe04a808f0dc63e52031cd270d5d01461ca871d006216ec2e0866f108202e407f851907da01fc08680b50c62484c8058051019e0e146218062816b227407b80b50cb200541ab410d812a023c0498fa10ff60f8431881451f2903fe106871d0cfa024404780bb01fe0f8470b8465070204347b98f6d03fa3daa086c65903ba14241ce8633069503fe106808f01260bec7c640bb90020e5c05d40c7818e1b6c1ca8caa818f241c2f286db114901de36d87d480930ba41d0403d871610c2010cb730a4a0fca00fc01f02aa016c01085c10b7e1092010c021003e2924912842b1499007e0d3815500920c2402d803d003e1704149815500b6007c2e0803d04ea03fa00fc03d0ad605540248309003e080c0ab8021038a29141ff8a410bde) (ReplayFast.packedGroup 6 0x1c9c0b1819b00d613441bc89510722088c03c4023804219d4328800110da003406c822700c212b2006c02110da00041138d7109da2d243348065001a2f745e784c900d605d2006c227004201946b8864b169213b44368001001a0e241c88099067e3a840114099844e0194276886d01410036113802100ca35c433484ed10da0004006813d013202866f18d710ca213b4436832b0eee05ca04cc02110da2e446b8866900ae0cfc5bd837b00f33c5c1189118801b089c01080651ae219a409e800c80cb1d9406e833509da21b47ef87090b9a11c2006c0211ae219a4436837b004213b43b28227001a08fc1188295221e18dc0f1400d804235c43268b4909da1d944368001044e3cd477984c9045a08a44168f0d1dba019491b83eb05b6049c08c827d10c6078400681c280cb0cfc05f8f1680af00841138057000210b44ab886d1ae213b45a48be30ca22f54030c4c900d60c0202bc04f167100860278021167200845fc8001085a255c5a48bd509a601846069225180e300491d8377053a2f8a010c061018201e45a4802117ee2f2c9128bf30cc62fc491d837717b2323c2054021818201e45a480b900c200845ce8b8f172e48941bb923b0131008606080791692008405c8061044e02845e98bff09a60ddc05a8be109ca11ac0359237060a408c1808b8705da0cc42f1915f1812019402b876f06ad02865a49225247602845fd8bdd179e02d6266827319ed028691d8b4901420bac5e6825517b502865a486db0bde2ed45db840d04c501e601080b901760c344a786db12f1008605c8061044e024405a84b300f2489429780a107fe151406c8021061a0bc44a84021844e2e645cb8941072200842f7807108520f5c0ac837b1e6d028604880b9016a01e42978227095a02846bf80eb172e25045c685e3018a2e6c6c289c481d7117c18680eb129d03664a4830d172102d604880c100c22d2406c8bf7179648945f9866317e248ec5ec8c8f012602d206cc0c116920244030852f01b22f4c269845f17fe03ae9208ada81b3024406092250a5e2d2491d80d917b62f1c269837708be490423b40d9899a11841788bfb179e09cc56d40c18172013c030801f08ce24d459b9225166648ec0608b2b05e20242060cb310bde1b6c59340b9809e01840008031003e2cbc49a8b3709ca13ac9128b2b16522ccc1408b3081430ff4050406180c200040278aac80c316e4027806109760762050c4d3128d01e64a6830d1729018691d80610cd2240c30e807908022ab471a85e9172e2f6c5e683250eaa34745c0407980020252030c227044601e40008b2f1672018459540798c3a089c2e180a10f06388c384861901da187c03c40a18c3a089c16e82e3037e0dec75480b9008a028407582a281733ce47a48441191d01861ae8b32809f018406c804f18020e5421a404f85e6018405c804f01822eac2f786db1741030605880610172023c91d80d9244a03045ed8bcd06322fea060c0b100c202e4047923b01b248941ca80c10be22b12060c5f1157a0c6455d40b981b24894030830b05e6089c4a1894f0172251c1bb85f112520b3c06082d108c61b7c10040b98616016c4a780b112ae16a4912895107fe25241af85ef12a6251433d8b45239224fc05c890f054e024206cc30b04ca082405882f300c2013c047923b104203645ff8bdb179a110412d8d2f0db6103206cc06101620bcc027808f247620842f48be117a6096c36d8bc280c30c1c5cb8293060e02c42a78227187e2e7c06c8b8b172e367c9128b9924762e442668391063217bc5c78b8d09d6018206cc30701772e5c2f786db171902c61798227016230fc23680bb018f145423840bb860e02c4179822708da21b45c88c3f1ae219a45cc8b8b07222e7c04885370cc22e5c05a8b8f0a3a11c205ac4c91df902c618582f30162013c4a68031061613b44a785e912aa17c420a40b1861602c44a6830b016a1b6c1ca80a2816b0c2c33e89290be647144a240b1806213b436d8496811f13ac018404f80620244262808f0b5248ec27584ed009e2fc45978bcb17522f640fc837719ee112c3a089cd0a7602c2027c5a9009e2084724852d012a02d45e68bff088233bc2f68553177a2b0c3af873d036e131c91640b5826207e42f483770bc633dc2f78c090e822f0c6c2853b13aa02c62bf864508f102565568b36809f489404a852d009e2ca45998b250f7a2cc2027c04f175617c41ca8ab6809f489404a8227016220b45e78bcd0ad6400c1738b790be2178c33f89c31576013c07a40b1a44a02540588bfb06323002058c37719ee1d042f8853b0b5e0e545624095974a2f6c5ee8b2b178e07e41bb856b08be1dac2bf408f812248ec27692231cce02541138223011d025650280938a5e14dc5ec408f812608cc114808f220d024e89e823d048a09048738efb0142444a048c31b012200c49128be917de2f9c5d38001003e252c91d84ed09d62f5c5f2828117910246049894b17ce02545f284ed1ae202445d3409597260c6c9128be9060e2cb45f7809312960254328866b17ae0c04085812b0eaa2f2204acbe717de240c5e48ba724760ddc1318bd68123192c2f78bb9012247145f240918cd62f5c5f7854f099a02448fb90d881270c345c940918a662f5a047c0d9227a0284166403f808a00fa046c4e7006101fe1818d6d0149)) (q (ReplayFast.packedGroup 6 0x2d20efc3db016907761c980b4839f0fb405a41c98a2e02d20e1c5150169063633e80b480d70044035417f801a0c4a0b1c011149902a6291828a8117007c4aa403d88820162011c0ed0872494c01192251936022c31b91d513d6011c01e80a907ea388422a40a98872494c01192251936022c31b833513d6475400b8047007a0884022817f001a016430e818d072202a426684c914362f2c226821702c502a687e91772256453c7e181ef0151063654b8a2314f20ddc2648d7482ff008c00689eb247601e201ec4c509d61394276800d00b20d4c01e81c302fe0e4403c417f839e016203cca1d0be22a0201ec059007a48dc19f837500f205fc53a818d150105fe1c88a4880f301fc11d915a807b1874468846d00f21a1452082b70aa6060c563875f0ec20fec36d85c50ea2180c01e80b48117008c076843902fe022c00686730cf2194426289eb02da13b402c8709060623442368079065e0dd452083e70bea18ec12583288117348c045417f82fe18d41a941c397ba2a8c1f38a8e82ff00340e180310ce619340768179002e489464d89eb09d60164272802324a609ec1f2817f001a07241c881cf897e42d20e4ca1d0bce2a0a0e1c0ed02f2004c38a834e80470e540e480231a460b42011c1c9038627ac9128c9b044603b43848023008a0a9431a84390cfe221c0b69237039e1b6c22a41cf89d602d4733800d11a211b453e81cf14da2f720e7c0590a5a29b400688d106ca08e453c41c3839219e2011c1c901da10e402c89eb02f2348c00980190cf213b401181c2839318dc19a80450549071e02c8067035202fc412892680f3003403c846c83870034468846d06ea01e603c8a40838300340c141bf8736016204bc09700b106e62e08090836f13ac04841af999202420b1c1632295031e2d680588183030406341ad88ca02d20d5cddf13e5069e1558058834b3f6c05a41a38dba02d20cec71d0169064e1d280b4807b118465e9243007a46ea059c37300b1001e1a981930cfa02d433d819d0166068c0d280070d6e182a0d2c19316b606720d1c67f033f4ca41a7419d8d0219ec33f8dc31b5606d20c9c6810cae064c13a873306a60a6c23d81b483270d4c1638110831f09d40c740078cfa19fc35b8df3000d063e1f18110831b0ddc853418b89920162017ce9b005d05f621d805882f717040cc4163a1e60a447d841599d6e13cc792415787d2242a0a6c41100b105162288058828330d473d8566827b0034522412d99e62f6a00ec01d029a11a424a412b8a3202d2093cdb71155047e15d82c115d10476006837482230004048410f80220222086c5b100b104262da805881ff10f402c40b597ce17c455f85ef0bd202d40068bed1486120c5dc40b581fe2f9c5f7831b001a2f9491d8a4300b22f5c05680b5179103fe4a5801f0022003452140a9855202a207bc3b700b103d61e1805881d70efc02c40e9801a293206ec3b300b1036e1e5805881b30ee402c40d186ee0162060c0c10c0217dc6a840c79a8e06ac6a440c185ae353205dcde3185501660608bad127a2ecc4108059018e2eac33d80bb00220e542e084ab059613dc25a85f501a2036446486890f2624148e48483164a1c3c5d48b75138e0c741738db104c22e9a06cc67b138640c420b80e881a302ec1ca8b8a818f01645d580bb0bde2e8416584ab0cf61a0c20b82a4817702ec55b40c58eca00ea060c739244a2ec205dc5f1175502e600f894681632bc42f88ce2814317040514099879a0d4a048c00d003e246a044c00d1235020e08f81b9147501fe8548349213501e626681d480b3003451d401b80360162032c40923f5018692e81e880af208465a89c0809f03442384043819e1ccc91c80db1b6900ce91d847c8047008c57c82050f49008e105878a80430a1459f400d804600340108b49174600cc4108043138e2ecc0008b8b244a48ec5d286db0122013c8e28ba90eaa0b24085923716e9013e000864b0cae0cec33a816d0601010e11787328067003426f4023804200340008fb6804300340278b24801b00842a78057001a007c43680b1126a1d946b884ed0b52193c334803116662c8c0118b2b166a180465983550b4614ac15787970a2a1a241d28331164217840218b36804700842a78057016200344368b2b003e24d46b8866916660e446ac8023055e1b5c28f851d164e2ca4264817a80470034010854f0162007c49a8227018d0036000802100c200343968ea0801b01940118021001a089c03c807f0066253c8ff923700a60ba451a8cff0bc61aec4a9407f80020084030809e80f30194011800d246e0004010886d01b2089c18684d100d6139c256923705d20cf40008b9706ee330a032c00d004221b40008227008a022c04189d301124c547a188c513d6033c00c831500fe067c487830d1389008e000802300c3089c03c4023800200340118099095e0184113802109ce12b419f8ea1238a0194211839e8133089c000800d0042139c25684c500ae21b406c8665244a276419d8091110e1a0c8e28ea10a6e156417083891c5601961b9840c80c30004010800d044e008c273805b0cde04f49128591095e018403c80650cba0bfc029809f184101e60e3802518390196113800d0046016c337860880c321b46508acd03b1008e000833f004221b400680d9044e19d432786690046) (q (ReplayFast.packedGroup 6 0x3411d82171b12010c043c12b03be02d430b847280ab01540244067809200340278011123637ec033405582a604546e640498022003402a891b16920194017804902dd0156027805480fb072c44c406180220182035c00100d5005600a8d8b1319005629b801480cb013c032406f80de01f478b80f522cd01f60f781fd1e3901be8af8f1501ee456a032c86d005e00040328d710cd213b4007833f001a192c5a48011238a0e0410b915f1e2a03dc1bd915a80cb0194035c00f067d019e037815101390196436810f00ca0c047b7806e80cb043c4368dfb00ab00bc06640438022010c11b8a7e808700442968537152900be008802f01da0152017c1d7002201140178d8f02461c2402181b0805f004401780558e1202dc0bc402fa47600ba029c001001e0cfc00880f10d4e00344d1402f819e00440178a6903c2070c238402f80a62d2400880010aca01540178bcb001a01ac0c58a7e805f0004007833f002200ba02ac05300fa033c065817102a600a46204053819e05b4180816d00220114000800f067e029402786a700220146006899c809f003c00080110239003e000801105d2003c027805100a60bfc91b8055008a4c543848b49023205b406780ed012e2d6470c88cb1276095202ac053009e003c0df822d0826270a029c00f00aa348c0078053001a013c032405580a601540338b49246e0126085804880cf0034027800f00cb0ba400080d303ae122c1b182291d9603648614055801e0312029c00f0cfe035c174800f0002114c91280bd028e0402028d239001e016a027c00f181e0ba4027866906f5013e33f8f8e809b35bc3908452809716ec378837a801f012c007923705d20cf491d92370022059c174833d0eee02ea025c00f009601340b9800f05d20bfc91b8053000200448ea804e809b48dc0258b49001e042c33a866b0091012e007800d03ae0594245400fa46e042c17482ff001a19fc000866f0e06012c06981d70916003c661404b89ca35c42758048801f00340eb800f09150126006801105e6293c1588a450eaa28fa007c66f001a0ba433f804b00920814763800f00c9012600080491d820ba433f80111d960144763804d1492162476986310c31013600885bb148e17a40b1404b83fa056c028902c808f004c6fd8d430921004e0098678803300c419f80671c0e33f42f48d02802b14bc4bf40138032148c5a480470096170433a864f002600541c1848d043e38b40ba404ba3d2011c33a864f002a1234292852302ea0324043836e808f072428e83ff0062011c02582ef00aa2e5401883ff1722072428e85230a5a0794026833906f6315c0f4919c809b00c4229804d235d01561ff81c90a3a0bbc01885230142015422982dd011205f405391af22a6079415e40a78a5e06f202ac0a107fe072428e82ef1692148c19c837b041a015417d90ff220a03dc0ff8ee50046440a02ac52f00a9028628e8b49006211b2044cbc300620b74044811f057d022601e85ed22a20794570404d82fa00f4623404b8a460652023c52302f500fe03f81ef19ad0066291801902f600fc33a864f09260ffc6fd9315008d00fe24680190cea194418081b90a46066200cc03f091a076c00c403f8dde005200cc52307fe12142468289002609dc00c821104ae17040af80a28033148c242801307fe09dc24680a702be0284048401587fe1c9c39b924b003200fc33c8b07002a032412b8104807f387c2294019a496124c39b8013003231541ff80310cf2475414782a51ac22d246fd80468033123c39384930e6e00fc00c404782ca022201fc3ff007e2d240eb8dfb02ca043a01fc6750cd219441ff81c905de19e4018801523c64c540678d7b023638641958234805f047470340199fbe004c1ff86750cd200540c3803e802b0dec0a64013959e147400b8013002a02a400c83ff005e124c02391fb009900be567804b091a005c009801501520064017867480ab14b465d402f87fe00c4328802f02ea053c0af8935187e387c051404d80320154029804d029a0a9422986370672069a13bc5231c16053a0e9c1d303c1090606e916c8437044404841ad839206b4120821a800f001c8e4427387ae2c040e7426f8a5614bc0d2426da29a1cac0864267839e31ea131c6670c3a17fc63d83d7039e284429b888a84c307a424f410d83d20434105425d8b7e023a126c67f001a4c5c1ba824c84b72f7429b891284ab04ac20f424b8386270a124c12b039e106a122c00102220832121cec301ba42a2120c387091d08fe83e91b309e646aa11ece99202e036480641019b8a040461d4235823a08d211ccf3d09e63d1a11ace0708d908ce0f48e2a80bf017c0f041118022007c088827504e104462e0803a813f044404f808d0462004413a850505c90446088823189da00c20abc001001a055a04fc34f021614840d99323013d08be7a882c31d7908b611490c321aa03647654229845203741018ed084533b1c06d90c8811f023c08842219af6116210dc1ad0392124210ac5330429077e09581cf03bd08560f2855480b30f4402c420f87a60162105c3cf00b1081e1ea8058840b0e9c02c420387620162100c44300b107fe1d7805883fb0eb402c407180e201620fcc3bd00b107de1e2805883df0ea402c41e9872201620f2c4cd00b1078e269805883c313c42a640b587be) (ReplayFast.packedGroup 6 0x4018803509de19ac390819f1b0a149c0018001036615e463c4021800e02641a780210396149c0ce8031106a05b4118801b195a037c6c28353000200cc1278225005a232c6de8060806700c4293834f004220d40b681cb036a001c06f923b06f608c400d8cad013200cc207804f0d06096c4d3826b0b120a1a019c0310a4e0d3c010883502da06041a940218e422262003c527000e0d4c00d8b7705be02ac6d7401b8006008429380e7239202441a780af00350086001801f000600840198073012100ce91d8505005700345204021872a00842e081c08043126401083950a0a48941118003041a00ac434818280570d4c16c834f0a0a19cc3288127006201140b68e9501a900861ca92250006000401884ef022214841228223123603ec43440058056000c01b8505030a000c0198231165e001401b850500ae037c0008031098a00840248b4d168e09b45a54049800600cc1188b2f004200dc06f8001006213142f58b5116d2199c0f48e2b0a662dc201bc00d000a000c51585ef146100860028003000200845a14035822200960018090800b000c0028d85166a17840128003000a361459a850506d900960028033015e0d3c29391c90037009492b8034800b006c0018005244a2d8c30e800501be006c015800316ca018c0248b2e800b019401b801b005600c4262800316a62d7c5b2806f165e08c413a800480cb00dc00d8003072a2d8a031c231000900de00d800300022d3c00d802b0006000401b837100d62d4c5af8aaf16ca041c0f4850500c62cbc118809f0a3e04dc03240638062131400185331bd2179c3018b350ec2018a035c01b005600c4262800300d6014c5978b5316c62d7c5b2806f807a0c42035c003001a091a031c5531bea10e41244037800600dc0318b2f00cf08c40484065926a2d4c5188b5f20020dec03881e91d2d018e00d802b006213140018b5316be2d940838042806f000c0298037165d014e1188110806f006c01b8053005600c4262800316ae2dc45b5803d04d9014e00d802b000601265a980fd16c500de01580030b8205dc5a98b650d7e2cbc2fa82788037006c2828003001a28a2019c00300ed001628f8004803717a4001800f126a08c45978001005600c42628b5516a2117406884770bc61cec59a878f00361b5c0958b7101e609cc0cb401b800624d41188b2f00022d440688049006213140158b5508ba11dc3a085a30a7a14ec01985c316d2089c33381e90ad638ac105820f0b1616342bf85310a6a080401b82b500350126000800316a200ac5aa8031098a488c3398b7116d21984021c533046500ce00185a9098604249118b68800b000c00081370d064004002402b8006007c0194009807a0bd2002c00102ae09a2000c0310012121c00286d7072a37bc018800109d606ec04840058062002400084eb000a057400f8091002a09c2002c031000213ac0488005009200c4275802b008624ca024c61d006213ac0318270800b000400f8005008717049234005806213ac002401d8052084c02e401581be0382004c03109d6005400488e906a5002600a803109d602341ff8053011e17040218453195a148c45a801d0caa2b3401884eb0012028a021c015011e170402981a304ba00c4024800109d602341ff8043051a0cdc1d18cc50a464102029c34f0062012400084eb1e26122401a404385de010a01ac9c30d0637cc03e818d183a182a00ac353011e19cc3278031000213ac04683ff05a60b5402984b70c263c640d1801f05de114c01a801521a5014e04782d50ce6193c01884eb011a0ffc1a78df900ca068c45a8acd05de114c01a805280cb023c13a80df009200c400084eb064e04cc02e40538c560054029405580aa036c0fc82031e45015602a8f2d040a3ce2030c06100ca019c03581f704723ae2035d17d09e641d2033c0db03f20562032c06501b607e479540659e8e07dc8c14061845e04e4075823e80ab03ac06e917a8087010c0274053a30646cc0fb8f468093012403d404f809e3cac7a382051e6d013e02780eb01ba45e2027d18303fa465a024c04f0a4a00c400084eb011a0ffc32a818d012212541778fef0c260122027c52500620004275808d07fe1a0c0c682ef01223fbc4758049858a010e00f8014805f00f407f8a6e801f007c001c00d0022000c007923b1235003e000800f067e000c1ff804f00ca00440aa8191027a135421690af005e3b0c04e80cd02c2375c25484b101f2052c7e783610486033c05a81dd018642b2001c06b0006019c5a480490eee04fc000800d009e0194008802f049a010c02a837b00de05a40308dad23921a64029406180060dec021802f009e018478a915d01ba456a030c00300c200bc027805506f6004404180670092010c0378169060a0744000824d16921ddc09f800d00ca021c10b93552392014a043c37b0022170c043821680a7013c03280110d4e014c4d089a90c8e267a021c06716920124021821d02a5010e0088001005e09340338b4900920034027806503a20e04341812b008642c2043c02f0c7a186c0ef80431e3e09048b4400380c2019c5a480490eee0004006804f00ca00442c09225005e01540e88cad05c6022404b86f50702021c021911b1e3e45248b4800322d9025e02790a68113012402a81d100ce48940308b490eee0004032801105c6)))) (q (q (ReplayFast.packedGroup 6 0xd4276818b006e301c60080d1002900de0c585e917f601bc5f84035801200140c5849906f646540f4841c801300140198427000a00b44368b0f1c6a18742f085e917e22fec5fe81e3001209bc0974033801a10aa002c00d006600d45268005148100d60198035000a12ac5ed85f1157900d6016803324762f82019c18b08ba00b400680330eca00d401b8c0d17ee19943aa853305ee154c3af873d0d9e45342bd8bfe806f00b43b284ab1d92062c31c85f507ce07c201ac001005a1d940068003149a23442368ce707cd00ce0c585a9006a29349128a470066292201ac5a9031617042df8c0517fe00ce06881e9229a1cac105403180022e62016c0030122003c010c5c100b5003e0078264803b000400188d08023004c1ff819b06cd001e003801117aa2f2c10a875d0f1e34342fa800d147e04d427b801b915a2f32008c0170022038c09a4011802202e2003c0071799005e0068a3e800f04c45e38005800619ac91d81ae8003001c01980530002001401880850006005c00f8992802f0004019803100a6001404280070be2003c13a8932800f17a40028029002e001c007898e802f00140198053000600f400d4007800e001401980530002000c3eb8e35002e00c427780850bc2006c01884c506d60024295800f1322069405140178bd200045e64015a29a1d0429e85e9021a00f469c4005806a001400a80d117fe001400a80d1006e00cc13a923b06460bf40148031098a01bc4194015806e00cc13a923b0002005c00a8af30be2339200ac001002a007200bc001006600d413a80b0800b00cc13a8035000200140588001006609d4002923b002e00762f68aea802f00dc0028001006609d401a8103002b00040148031098a01bc2f68aee800b00dc0198275006a48ec01480070062131400a80170ce61984002801d141a27e40218a12803b001c01e801d0bda26ba00ec029000e00c4262826d0bda26d2002c037002a005c3398661006609d401a923b0052001401884c51bba1cf43af801d007a17b42a98abd0a662b2a00ecc0d180a010c5f04017806a48ec0148005006213142d48017022640e462d86450afe30045ed8bfb00de2ffa00bc5a9006a48ec0008029000e00c42628017141a00740d540178052001c01884c5007a17a45018a09062227d200ac037006609d401a923b0052001c0028031098a000c00a80170b5226fc090801d8e821cec29e8747022e117433381e90416127c01e8cb0802f00540f980350052001c0028031098a0be423f801d0e82005c29e8069004205141034015800a00c42628ddd0e8214f40898037006609d401a923b0052013c0228661001619cc00a803d009100562d481f3006213141038069005a40ac01a923b0066014c01881690eee401403a801508a6105c4e1402d806609d491d81550052001c0018001068e087446589191b1a05bc169824f0eee329c476802c809f00c426280051bba1d0429e873b0f1e04fc02781f300aa005c0348059006e00cc13a923b00a204b200bc0330052001c0b7801700b9015609f8005006213146ee87410d3e14f40f98037006609d401a923b0052001c2d48207041601a40b780171b1a0ae40288bdd1c8e17a431785ff1a15014639e875f0062131424e8552809f001401b803304ea00d491d803d1c8e0d3c197933300932c7c0fd8d50808b001401884c51bba1cec3a38037006609d401a923b0092117402284a28093391c2f482fc808b00a40028031098a117425081e90a662c640fd8d4a803b00c40b4816b247600cc014800104be017400e822b1196015201bc03304ea00cc0298035013500760b7923b0052007411e90171d32066c0fb9004803b00cc13a923b006a014c0148003195a00740a940358a0a00ca010c03102da48ec0198021006a14143398661006609d40008053005200c42628037009201141b8819b1c8e013c6718d491a1208ca027cc0d0ce61984000802900621314299804f018e080c7158ce8809f40442f881e9162d01260198275006e2ffc0198275000204940688fe6808b00cc0298bf6806f00cc029803d013500d671e803280430d4c0198227004200f4002800105aa00d40898bd2806b00cc1138021000e00f44ea4033800602440068231148a00cc0068029000e001401884c5000228fc5278a49133a04a429981e91c5233ea019c00d24762902017c53304c100a606f922501d217a406f8023801a291a010c09f000e001400083471796044c4ef4015801a000c0148023002a0084014802f0c6e0d2c1978023002a0e5421c800300ce000c0038005006213140008079006607545e58b7f078207b44d14033800e00144d48a5105ce00ca017c00300520e540118015041a489421c802f044621a401a823100b500d6339866b072a001401884c5038a01e401980352692075201ac00500621314001800117960f0423c4033800a00c42628003000207d423c8a7a805f001c0284023805214140114029800600a4118821a805b396c353883d01ca1b9c287817e805332b444c40178006000400b80290275008691d80908037007c4c4400b8cc619945ee40078016006c003818f06a60b1c00680010702114c5268217005e42da005c01b0332001e6c2852706a60d3c0018001004200d407d8d2d000e093c016818d2646002c0d989fd1b7900b600380df0042) (ReplayFast.packedGroup 5 0x44022803d000a39c44e1802680231bc401e8005160e387c1bd8011007e335c03f8047009a1be40ae90a700ba126c724404d807a001402380ed160e0dec008807f0002387c02684591ae2193c3268059091e0fbc63d805b1386015a02ec349204d016e30c90b30bd2030202cce1f0022018c66b404d808e020401e8005160e0dec008803f1c3e000c00986750ca20d648538059065601343bb8c5d02e1011e01e80051c3e011c0368d1b019e39ac65640478022335c000805b00ba011c70781e712e5017666b8b0706f601fc07b81650342126c74f405b807a001470f8e13043205940514011807a00145838e1f01de004470986190f6619d4326904080230f64000803d000a387c02d8cad1a360864008405b8002147c2b0806d031200460b281d8800300f40028e1f0006004404580010cf221b45f0805b00ba018466b825900da346c46e856080c3387c000803d000a009c0228aff08ad016e0018e1f011600046b8864b00b500060018e1f0116004401e8005195a00041ff83f91a3500060008bf717a6078c7758cd68023387c008403d8de210e45838e1f00c200f42b285670cf230d41bd801303860534724825900ba074c66b8035217100f601e806517ed00f6035803d17c207a40f2806680e33ab41a2406786f64312030c439160e387c0a0806100ce01ae5f98069807a3012030ce1f08720504583806103364312030c0611c91019e0f48e4880cb00f4200406380ba3922030c1e51c8901760c5813480b7004c34140498a5a14dc5fc4037809203440274035806e034405980348003000411040598002071a02bc00103510156000846c80a700041ba40518002050a027c001124d012600080be808b00046bd404380023162020c001172100de0008b8e806b0004622403380022782013c001067d006e0008b3c8033000459d40158002315a008c001173900260008b9e800b0024002802d00222f5405682088023001400880090dee2f4c255801a8023002401684eb015a004c00880150cb212443ff8fd2802300b42758013004e39940084015801200b40568015025d004601684eb002600446b8864f15ad004601684eb001206b4129801107fe0bbc0498009005a46bc8cb80f703de3d1c4279182802b00b4275837f001200b4275801304a602b47e982670ace002400a802d015a3f4c275825300220ffc1778093235e465c07b8c8f1e8e0794128825703d6006200acb1d00590026000802d0006001400b84eb002600242b3846c8013001400b83ff005600b427581e521a100160068003000a28a400484ab008100260018095000b002401980048013037c004802d000a)) (q (ReplayFast.packedGroup 4 0x440098001005a139401484c5000e00242e080d10a8e17c4664864d0c9609cc1ee8333157a0b2c8e48ea71b7e272c0138c648027001c0148011000200b4272800b000a003c262800317b62fec5f88b3103d214cc1b48e2b1bd2273c05985c9177a1e6439080372665001e003800f800213ac0048021000213ac00740118006007c00480010022005c0098cc90cd62f8a00bcd0b09ca2652009c03909ca17a468a4011800200442758956802300440f48667000a002400084c518022f5406885ef0bd2178c7158bc5181a302c2958049039e3324095864f032500460148c06801b1ab48a640098002000c0db800500021314001800d0122015400b802309ca0344015914d08ba1cec3a385e9149a489400e8009025200ba002c00109da00ec00285c1000213b40074005800213b401240018de20014000800323ce00340158009002219e40258675004607a432880310026005c0c580d1007a45dc295855f0701004e00886750006000400286f123ce19e4025865100620244009846e807b467401e802700a6459a01ec05f049500c6004802b03d2003402a81e50a664674038854b22ce07341958052802300041504009801a2922002c01d00031bc4002804100022c1c33a864d001200145838030801300242f485e100a2098c02140059c3e) (q (ReplayFast.packedGroup 3 0x7a471580d117fd00265fd8001098a0344034800c8007001c0148011000200b4272800b000a003c00484c50026010400181490b8214cc00b80d1006a00540f48ae71bd21cf42e48cfb0f3200cc9998721009d005e2e08546800700042628003165e006c00c853303d2034471540138012001c0088001005a139400282270006004c0688017165e0ac42e08001098a151a00bc001005a001c00980d1001213940028029098a005c5ec914d0e8217c429e8ac117e6323c25580c70872082a00bc001005a001c00980d1002200242e084e5098a151c2f78bb700260004016800701a2004427284c5001217042a385e317be) (ReplayFast.packedGroup 1 0x401684e50006392400280110006001c0148001005a13940058e4500021314299800900de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33447 : (runProg 6 (evenMask 217) (s33447,get4 s33447 0) p33447).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h16 h27 h28 h46 h54 h64 h80 h87 h91 h94 h100 h103 h114 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have good : Claims4 f s33447 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4266 u100 100),Z7139,(R u1 Z5 1)⟩,⟨Z888,(R Z5041 u127 127),Z888,Z888⟩,⟨Z1928,(R (R (R (R Z5498 u27 27) u91 91) u114 114) u127 127),Z1928,Z1928⟩,⟨Z2836,Z6392,Z2836,Z2836⟩⟩,⟨⟨Z181,(R Z4483 u100 100),(R (R Z7398 u16 16) u80 80),Z181⟩,⟨Z1074,(R Z5159 u114 114),Z1074,Z1074⟩,⟨Z2163,(R Z5668 u100 100),Z2163,Z2163⟩,⟨(R u126 Z3198 126),Z6715,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4698,Z7557,(R u65 Z424 65)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5288,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2326,Z5798,Z2326,Z2326⟩,⟨Z3569,Z6821,Z3569,Z3569⟩⟩,⟨⟨Z618,(R Z4870 u114 114),Z7808,Z618⟩,⟨(R (R Z1759 u100 100) u114 114),(R (R (R Z5425 u27 27) u91 91) u114 114),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2613,Z6052,Z2613,Z2613⟩,⟨Z3839,(R (R Z6937 u16 16) u80 80),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4322 u27 27) u91 91) u100 100),Z7179,(R u65 Z27 65)⟩,⟨(R Z966 u87 87),(R Z5067 u114 114),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R Z1975 u118 118),Z5538,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u54 Z2882 54),Z6464,(R u54 Z2882 54),(R u54 Z2882 54)⟩⟩,⟨⟨Z259,Z4539,(R (R Z7440 u16 16) u80 80),Z259⟩,⟨(R (R Z1126 u94 94) u118 118),Z5184,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2212,(R (R Z5693 u100 100) u114 114),Z2212,Z2212⟩,⟨Z3351,Z6752,Z3351,Z3351⟩⟩,⟨⟨Z477,(R Z4762 u114 114),Z7606,Z477⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5313 u27 27) u91 91),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2390 126),(R Z5824 u114 114),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3644,Z6854,Z3644,Z3644⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z4912,Z7829,(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R Z1815 u100 100),(R (R (R Z5443 u27 27) u91 91) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2660,Z6140,Z2660,Z2660⟩,⟨Z3978,Z6976,Z3978,Z3978⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4351 u27 27) u91 91),Z7259,(R u1 Z43 1)⟩,⟨(R u28 Z988 28),(R (R Z5093 u27 27) u91 91),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z2047,(R Z5585 u127 127),Z2047,Z2047⟩,⟨(R (R Z2930 u118 118) u128 128),Z6572,(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z304 7),Z4590,(R (R Z7468 u16 16) u80 80),(R u7 Z304 7)⟩,⟨Z1200,(R (R Z5215 u27 27) u91 91),Z1200,Z1200⟩,⟨Z2240,(R Z5739 u114 114),Z2240,Z2240⟩,⟨Z3425,(R (R Z6780 u16 16) u80 80),Z3425,Z3425⟩⟩,⟨⟨(R Z514 u27 27),(R (R Z4800 u27 27) u91 91),Z7632,(R Z514 u27 27)⟩,⟨(R (R Z1603 u87 87) u127 127),(R Z5353 u100 100),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨Z2434,Z5847,Z2434,Z2434⟩,⟨Z3712,Z6872,Z3712,Z3712⟩⟩,⟨⟨(R u7 Z720 7),Z4949,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1832,(R (R Z5460 u27 27) u91 91),Z1832,Z1832⟩,⟨(R u124 Z2710 124),(R (R Z6236 u16 16) u80 80),(R u124 Z2710 124),(R u124 Z2710 124)⟩,⟨(R Z4026 u114 114),Z7017,(R Z4026 u114 114),(R Z4026 u114 114)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4391,(R (R Z7299 u16 16) u80 80),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1021 u92 92),(R Z5128 u100 100),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u57 Z2095 57),Z5647,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3018,Z6644,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z341 7),Z4636,Z7494,(R u7 Z341 7)⟩,⟨(R Z1232 u87 87),Z5259,(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨(R u124 Z2274 124),(R Z5775 u114 114),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3493,Z6801,Z3493,Z3493⟩⟩,⟨⟨(R u28 Z560 28),(R Z4841 u100 100),Z7773,(R u28 Z560 28)⟩,⟨(R u65 Z1694 65),(R Z5404 u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2503 u80 80) u128 128),Z5976,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3760,Z6911,Z3760,Z3760⟩⟩,⟨⟨(R u65 Z843 65),(R Z4985 u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1893,(R (R Z5478 u27 27) u91 91),Z1893,Z1893⟩,⟨(R u62 (R u54 Z2774 54) 62),(R (R Z6308 u16 16) u80 80),(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩,⟨(R Z4099 u114 114),(R (R Z7069 u16 16) u80 80),(R Z4099 u114 114),(R Z4099 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4275,Z7149,(R u1 Z15 1)⟩,⟨Z904,(R (R Z5046 u114 114) u127 127),Z904,Z904⟩,⟨Z1951,(R (R Z5503 u27 27) u91 91),Z1951,Z1951⟩,⟨Z2848,Z6408,Z2848,Z2848⟩⟩,⟨⟨(R Z191 u100 100),(R Z4494 u100 100),(R (R Z7415 u16 16) u80 80),(R Z191 u100 100)⟩,⟨Z1079,Z5168,Z1079,Z1079⟩,⟨Z2175,(R Z5673 u100 100),Z2175,Z2175⟩,⟨(R (R Z3233 u61 61) u64 64),Z6725,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4712,Z7575,(R u65 Z431 65)⟩,⟨(R u28 Z1406 28),Z5295,(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨Z2339,(R Z5804 u114 114),Z2339,Z2339⟩,⟨Z3585,Z6828,Z3585,Z3585⟩⟩,⟨⟨Z625,(R Z4883 u114 114),Z7813,Z625⟩,⟨Z1765,(R (R (R Z5430 u27 27) u91 91) u127 127),Z1765,Z1765⟩,⟨Z2632,Z6072,Z2632,Z2632⟩,⟨Z3866,(R (R Z6941 u16 16) u80 80),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4328 u27 27) u91 91),(R (R Z7193 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R u28 Z972 28),(R (R Z5073 u27 27) u91 91),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u7 Z1986 7),Z5559,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u54 Z2890 54),Z6480,(R u54 Z2890 54),(R u54 Z2890 54)⟩⟩,⟨⟨Z270,(R Z4551 u127 127),(R (R Z7454 u16 16) u80 80),Z270⟩,⟨(R u7 Z1135 7),(R (R Z5193 u27 27) u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2219,(R Z5698 u100 100),Z2219,Z2219⟩,⟨Z3372,Z6759,Z3372,Z3372⟩⟩,⟨⟨Z481,(R (R Z4769 u27 27) u91 91),Z7613,Z481⟩,⟨(R Z1495 u94 94),(R (R Z5317 u27 27) u91 91),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2396,Z5829,Z2396,Z2396⟩,⟨Z3651,Z6859,Z3651,Z3651⟩⟩,⟨⟨Z683,(R Z4920 u127 127),Z7834,Z683⟩,⟨Z1820,(R (R (R Z5447 u27 27) u91 91) u100 100),Z1820,Z1820⟩,⟨Z2666,Z6172,Z2666,Z2666⟩,⟨(R (R Z3991 u27 27) u91 91),Z6987,(R (R Z3991 u27 27) u91 91),(R (R Z3991 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4358 u27 27) u91 91),Z7267,(R u65 Z64 65)⟩,⟨Z999,(R (R Z5097 u27 27) u91 91),Z999,Z999⟩,⟨Z2054,Z5613,Z2054,Z2054⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6588,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4598 u114 114),(R (R Z7472 u16 16) u80 80),(R u7 Z317 7)⟩,⟨Z1220,(R (R Z5219 u27 27) u91 91),Z1220,Z1220⟩,⟨Z2244,Z5747,Z2244,Z2244⟩,⟨Z3443,(R (R Z6787 u16 16) u80 80),Z3443,Z3443⟩⟩,⟨⟨Z526,(R (R Z4804 u27 27) u91 91),Z7702,Z526⟩,⟨(R u28 Z1611 28),(R Z5367 u114 114),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R (R Z2451 u103 103) u127 127),(R Z5854 u114 114),(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,⟨Z3719,Z6876,Z3719,Z3719⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4956 u27 27) u91 91),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1836,(R (R Z5465 u27 27) u91 91),Z1836,Z1836⟩,⟨(R u54 Z2723 54),Z6252,(R u54 Z2723 54),(R u54 Z2723 54)⟩,⟨Z4052,Z7021,Z4052,Z4052⟩⟩⟩,⟨⟨⟨Z141,Z4404,(R (R Z7303 u16 16) u80 80),Z141⟩,⟨Z1032,(R Z5135 u100 100),Z1032,Z1032⟩,⟨(R u121 Z2119 121),(R Z5654 u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u124 (R u121 Z3046 121) 124),Z6660,(R u124 (R u121 Z3046 121) 124),(R u124 (R u121 Z3046 121) 124)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4650 u114 114),Z7499,(R u71 Z364 71)⟩,⟨(R u121 Z1268 121),Z5265,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2281,Z5780,Z2281,Z2281⟩,⟨Z3505,Z6805,Z3505,Z3505⟩⟩,⟨⟨Z576,(R Z4846 u100 100),Z7779,Z576⟩,⟨(R u65 Z1701 65),Z5409,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2507,Z5996,Z2507,Z2507⟩,⟨Z3780,(R (R Z6917 u16 16) u80 80),Z3780,Z3780⟩⟩,⟨⟨(R u65 Z851 65),(R Z4995 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1902,(R (R Z5483 u27 27) u91 91),Z1902,Z1902⟩,⟨(R u62 (R u54 Z2783 54) 62),(R (R Z6328 u16 16) u80 80),(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩,⟨Z4150,(R (R Z7075 u16 16) u80 80),Z4150,Z4150⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4291 u114 114),Z7156,(R u65 Z19 65)⟩,⟨(R Z914 u114 114),(R Z5053 u127 127),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1959,Z5510,Z1959,Z1959⟩,⟨Z2852,Z6428,Z2852,Z2852⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4515,(R (R Z7419 u16 16) u80 80),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1088,Z5174,Z1088,Z1088⟩,⟨(R Z2185 u122 122),(R Z5680 u100 100),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3319,(R (R Z6733 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨Z456,(R Z4739 u100 100),Z7584,Z456⟩,⟨(R (R u28 (R Z1417 u27 27) 28) u60 60),(R Z5300 u114 114),(R (R u28 (R Z1417 u27 27) 28) u60 60),(R (R u28 (R Z1417 u27 27) 28) u60 60)⟩,⟨Z2346,Z5811,Z2346,Z2346⟩,⟨Z3595,Z6837,Z3595,Z3595⟩⟩,⟨⟨Z641,(R Z4890 u114 114),Z7820,Z641⟩,⟨Z1773,(R (R Z5434 u27 27) u91 91),Z1773,Z1773⟩,⟨Z2643,Z6096,Z2643,Z2643⟩,⟨Z3881,Z6959,Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4339 u27 27) u91 91),(R (R Z7197 u16 16) u80 80),Z35⟩,⟨(R u28 Z978 28),(R Z5082 u114 114),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u7 Z1993 7),(R Z5565 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2910,Z6500,Z2910,Z2910⟩⟩,⟨⟨Z292,Z4559,(R (R Z7458 u16 16) u80 80),Z292⟩,⟨(R u7 Z1145 7),Z5204,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2224,(R (R Z5704 u100 100) u127 127),Z2224,Z2224⟩,⟨Z3382,(R (R Z6764 u16 16) u80 80),Z3382,Z3382⟩⟩,⟨⟨Z486,(R Z4778 u114 114),Z7620,Z486⟩,⟨Z1557,(R (R (R Z5321 u27 27) u91 91) u114 114),Z1557,Z1557⟩,⟨Z2406,(R Z5836 u127 127),Z2406,Z2406⟩,⟨Z3668,Z6863,Z3668,Z3668⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z4929,Z7844,(R (R Z699 u80 80) u94 94)⟩,⟨Z1824,(R (R (R Z5451 u27 27) u91 91) u100 100),Z1824,Z1824⟩,⟨Z2672,Z6192,Z2672,Z2672⟩,⟨Z4007,Z7009,Z4007,Z4007⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4367 u27 27) u91 91) u127 127),Z7278,(R u65 Z68 65)⟩,⟨Z1006,(R Z5114 u127 127),Z1006,Z1006⟩,⟨Z2072,(R Z5631 u127 127),Z2072,Z2072⟩,⟨(R u121 Z2957 121),Z6604,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4610,(R (R Z7479 u16 16) u80 80),(R u71 Z324 71)⟩,⟨Z1224,Z5231,Z1224,Z1224⟩,⟨Z2251,(R Z5755 u114 114),Z2251,Z2251⟩,⟨Z3451,(R (R Z6791 u16 16) u80 80),Z3451,Z3451⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z4808 u27 27) u91 91),Z7723,(R Z544 u91 91)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z5379,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2459,(R (R Z5861 u114 114) u127 127),Z2459,Z2459⟩,⟨Z3735,Z6881,Z3735,Z3735⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4961 u27 27) u91 91),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1840,(R (R Z5469 u27 27) u91 91),Z1840,Z1840⟩,⟨Z2757,Z6272,Z2757,Z2757⟩,⟨(R Z4075 u100 100),Z7029,(R Z4075 u100 100),(R Z4075 u100 100)⟩⟩⟩,⟨⟨⟨Z161,(R Z4420 u127 127),Z7364,Z161⟩,⟨Z1047,(R Z5142 u114 114),Z1047,Z1047⟩,⟨(R u121 Z2126 121),(R Z5658 u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u124 (R Z3118 u122 122) 124) u128 128),Z6680,(R (R u124 (R Z3118 u122 122) 124) u128 128),(R (R u124 (R Z3118 u122 122) 124) u128 128)⟩⟩,⟨⟨Z387,(R Z4671 u127 127),Z7536,Z387⟩,⟨(R u121 Z1280 121),Z5274,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2295,(R Z5787 u127 127),Z2295,Z2295⟩,⟨Z3522,Z6810,Z3522,Z3522⟩⟩,⟨⟨(R (R Z595 u80 80) u92 92),Z4856,Z7791,(R (R Z595 u80 80) u92 92)⟩,⟨Z1712,(R Z5416 u127 127),Z1712,Z1712⟩,⟨(R u121 Z2547 121),Z6012,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3808,Z6923,Z3808,Z3808⟩⟩,⟨⟨Z859,(R Z5015 u114 114),Z859,Z859⟩,⟨(R Z1919 u103 103),(R (R (R Z5488 u27 27) u91 91) u114 114),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u62 (R u54 Z2790 54) 62),(R (R Z6344 u16 16) u80 80),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,⟨Z4170,(R (R Z7079 u16 16) u80 80),Z4170,Z4170⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4316 u27 27) u91 91),Z7166,(R u65 Z23 65)⟩,⟨Z940,Z5062,Z940,Z940⟩,⟨Z1968,(R Z5525 u100 100),Z1968,Z1968⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),Z6444,(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4524,(R (R Z7428 u16 16) u80 80),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1108,(R Z5179 u114 114),Z1108,Z1108⟩,⟨Z2189,(R (R Z5687 u100 100) u114 114),Z2189,Z2189⟩,⟨Z3325,Z6743,Z3325,Z3325⟩⟩,⟨⟨Z469,Z4752,Z7598,Z469⟩,⟨Z1461,(R Z5306 u127 127),Z1461,Z1461⟩,⟨(R u126 Z2382 126),Z5818,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3613,Z6850,Z3613,Z3613⟩⟩,⟨⟨Z650,(R Z4902 u127 127),Z7825,Z650⟩,⟨Z1791,(R (R Z5438 u27 27) u91 91),Z1791,Z1791⟩,⟨Z2647,Z6120,Z2647,Z2647⟩,⟨Z3885,Z6969,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4346 u27 27) u91 91) u114 114),Z7209,(R u1 Z39 1)⟩,⟨Z982,(R (R Z5089 u27 27) u91 91),Z982,Z982⟩,⟨Z2030,Z5578,Z2030,Z2030⟩,⟨(R (R Z2925 u118 118) u128 128),Z6516,(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩⟩,⟨⟨Z296,Z4570,(R (R Z7464 u16 16) u80 80),Z296⟩,⟨Z1182,(R (R Z5211 u27 27) u91 91),Z1182,Z1182⟩,⟨Z2236,Z5717,Z2236,Z2236⟩,⟨Z3388,Z6774,Z3388,Z3388⟩⟩,⟨⟨Z490,Z4788,Z7625,Z490⟩,⟨(R Z1578 u27 27),(R (R (R Z5326 u27 27) u91 91) u127 127),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2415,(R (R Z5842 u114 114) u127 127),Z2415,Z2415⟩,⟨Z3696,Z6867,Z3696,Z3696⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R Z4937 u27 27) u91 91),Z7852,(R (R Z704 u80 80) u94 94)⟩,⟨Z1828,(R (R Z5456 u27 27) u91 91),Z1828,Z1828⟩,⟨Z2685,Z6212,Z2685,Z2685⟩,⟨Z4018,Z7013,Z4018,Z4018⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4380,Z7291,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1015,Z5118,Z1015,Z1015⟩,⟨(R (R Z2081 u100 100) u103 103),(R Z5639 u114 114),(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨(R u121 Z2961 121),Z6628,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4630,(R (R Z7483 u16 16) u80 80),(R u7 Z335 7)⟩,⟨Z1228,(R (R Z5252 u100 100) u114 114),Z1228,Z1228⟩,⟨Z2260,(R Z5767 u127 127),Z2260,Z2260⟩,⟨Z3458,Z6795,Z3458,Z3458⟩⟩,⟨⟨(R u28 Z549 28),(R Z4826 u100 100),Z7732,(R u28 Z549 28)⟩,⟨(R u1 Z1666 1),Z5393,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2481,Z5956,Z2481,Z2481⟩,⟨Z3754,Z6895,Z3754,Z3754⟩⟩,⟨⟨(R u1 Z814 1),Z4968,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1876,(R (R Z5474 u27 27) u91 91),Z1876,Z1876⟩,⟨(R Z2767 u118 118),Z6292,(R Z2767 u118 118),(R Z2767 u118 118)⟩,⟨Z4083,(R (R Z7038 u16 16) u80 80),Z4083,Z4083⟩⟩⟩,⟨⟨⟨Z165,Z4443,Z7379,Z165⟩,⟨Z1067,Z5152,Z1067,Z1067⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5663 u100 100),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128),Z6704,(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4682 u114 114),Z7546,(R u65 Z415 65)⟩,⟨(R u28 Z1302 28),Z5282,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5793,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3547,Z6814,Z3547,Z3547⟩⟩,⟨⟨Z605,Z4865,Z7800,Z605⟩,⟨Z1729,(R (R Z5421 u27 27) u91 91),Z1729,Z1729⟩,⟨(R Z2556 u114 114),Z6032,(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3830,Z6930,Z3830,Z3830⟩⟩,⟨⟨Z879,Z5026,Z879,Z879⟩,⟨(R Z1923 u103 103),(R (R (R Z5493 u27 27) u91 91) u127 127),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨Z2827,Z6360,Z2827,Z2827⟩,⟨Z4214,Z7121,Z4214,Z4214⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4267 u100 100),Z7145,(R u1 Z6 1)⟩,⟨Z892,(R Z5042 u114 114),Z892,Z892⟩,⟨Z1931,(R (R Z5499 u27 27) u91 91),Z1931,Z1931⟩,⟨Z2837,Z6396,Z2837,Z2837⟩⟩,⟨⟨Z188,(R Z4486 u100 100),(R (R Z7405 u16 16) u80 80),Z188⟩,⟨(R Z1075 u87 87),Z5161,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2166,(R Z5669 u100 100),Z2166,Z2166⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),(R (R Z6716 u16 16) u80 80),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4706 u127 127),Z7558,(R u65 Z427 65)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5291 u127 127),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2330,Z5799,Z2330,Z2330⟩,⟨Z3570,Z6822,Z3570,Z3570⟩⟩,⟨⟨Z620,(R Z4875 u127 127),Z7809,Z620⟩,⟨(R (R Z1761 u100 100) u114 114),(R (R Z5426 u27 27) u91 91),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2619,Z6056,Z2619,Z2619⟩,⟨Z3840,(R (R Z6938 u16 16) u80 80),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4324 u27 27) u91 91) u100 100),Z7185,(R u65 Z28 65)⟩,⟨(R (R Z968 u87 87) u91 91),Z5068,(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨(R Z1976 u118 118),(R Z5550 u127 127),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2884,Z6468,Z2884,Z2884⟩⟩,⟨⟨Z267,Z4542,(R (R Z7441 u16 16) u80 80),Z267⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5186 u127 127),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2213,(R (R Z5694 u100 100) u114 114),Z2213,Z2213⟩,⟨Z3353,Z6756,Z3353,Z3353⟩⟩,⟨⟨Z478,Z4764,Z7607,Z478⟩,⟨Z1484,(R (R Z5314 u27 27) u91 91),Z1484,Z1484⟩,⟨(R u126 Z2391 126),(R Z5825 u114 114),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3645,Z6856,Z3645,Z3645⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z4914,Z7830,(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R (R Z1816 u100 100) u103 103),(R (R (R Z5444 u27 27) u91 91) u100 100),(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨Z2661,Z6144,Z2661,Z2661⟩,⟨Z3982,Z6977,Z3982,Z3982⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4352 u27 27) u91 91),Z7262,(R u1 Z45 1)⟩,⟨Z989,(R (R Z5094 u27 27) u91 91),Z989,Z989⟩,⟨Z2048,(R Z5594 u100 100),Z2048,Z2048⟩,⟨(R u57 Z2941 57),Z6576,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4591,(R (R Z7469 u16 16) u80 80),(R u7 Z305 7)⟩,⟨Z1205,(R (R (R Z5216 u27 27) u91 91) u114 114),Z1205,Z1205⟩,⟨Z2241,(R Z5740 u114 114),Z2241,Z2241⟩,⟨Z3427,(R (R Z6784 u16 16) u80 80),Z3427,Z3427⟩⟩,⟨⟨Z515,(R (R (R Z4801 u27 27) u91 91) u100 100),Z7665,Z515⟩,⟨(R (R (R Z1604 u87 87) u91 91) u127 127),(R (R Z5357 u100 100) u114 114),(R (R (R Z1604 u87 87) u91 91) u127 127),(R (R (R Z1604 u87 87) u91 91) u127 127)⟩,⟨Z2440,(R Z5849 u127 127),Z2440,Z2440⟩,⟨Z3713,Z6873,Z3713,Z3713⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4952 u27 27) u91 91),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1833,(R (R Z5461 u27 27) u91 91),Z1833,Z1833⟩,⟨(R (R Z2715 u100 100) u114 114),Z6240,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,⟨Z4030,Z7018,Z4030,Z4030⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4392,(R (R Z7300 u16 16) u80 80),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1022 u92 92),(R Z5129 u100 100),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u121 Z2112 121),(R Z5649 u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3029 57),Z6648,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4646 u127 127),Z7495,(R u7 Z344 7)⟩,⟨(R Z1233 u87 87),(R Z5262 u114 114),(R Z1233 u87 87),(R Z1233 u87 87)⟩,⟨Z2275,(R Z5776 u114 114),Z2275,Z2275⟩,⟨Z3498,Z6802,Z3498,Z3498⟩⟩,⟨⟨(R u28 Z562 28),(R Z4842 u100 100),Z7774,(R u28 Z562 28)⟩,⟨(R u65 Z1695 65),(R Z5405 u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2504 u80 80) u128 128),Z5980,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3762,Z6912,Z3762,Z3762⟩⟩,⟨⟨(R u65 Z845 65),Z4987,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1894,(R (R (R Z5480 u27 27) u91 91) u127 127),Z1894,Z1894⟩,⟨(R u62 (R u54 Z2777 54) 62),(R (R Z6316 u16 16) u80 80),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,⟨(R Z4119 u127 127),(R (R Z7071 u16 16) u80 80),(R Z4119 u127 127),(R Z4119 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4278,Z7151,(R u1 Z16 1)⟩,⟨Z907,Z5047,Z907,Z907⟩,⟨Z1952,(R (R (R Z5505 u27 27) u91 91) u127 127),Z1952,Z1952⟩,⟨Z2849,Z6416,Z2849,Z2849⟩⟩,⟨⟨(R Z192 u100 100),(R Z4502 u100 100),(R (R Z7416 u16 16) u80 80),(R Z192 u100 100)⟩,⟨(R u54 Z1080 54),(R Z5171 u127 127),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z2177,(R Z5675 u100 100),Z2177,Z2177⟩,⟨(R (R Z3234 u61 61) u64 64),Z6726,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z440,Z4733,Z7576,Z440⟩,⟨(R u28 Z1408 28),(R Z5297 u127 127),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2342,(R (R Z5806 u114 114) u127 127),Z2342,Z2342⟩,⟨Z3586,Z6831,Z3586,Z3586⟩⟩,⟨⟨Z628,Z4886,Z7815,Z628⟩,⟨Z1767,(R (R (R Z5431 u27 27) u91 91) u100 100),Z1767,Z1767⟩,⟨Z2634,Z6076,Z2634,Z2634⟩,⟨Z3868,(R (R Z6942 u16 16) u80 80),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4330 u27 27) u91 91),(R (R Z7194 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z973,Z5077,Z973,Z973⟩,⟨(R u7 Z1987 7),Z5561,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u54 Z2894 54),Z6484,(R u54 Z2894 54),(R u54 Z2894 54)⟩⟩,⟨⟨Z288,(R Z4552 u127 127),(R (R Z7455 u16 16) u80 80),Z288⟩,⟨(R u7 Z1137 7),Z5198,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2220,(R Z5699 u100 100),Z2220,Z2220⟩,⟨Z3373,Z6760,Z3373,Z3373⟩⟩,⟨⟨Z482,(R Z4772 u100 100),Z7614,Z482⟩,⟨(R Z1496 u94 94),(R (R Z5318 u27 27) u91 91),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2401,(R Z5831 u127 127),Z2401,Z2401⟩,⟨Z3653,Z6860,Z3653,Z3653⟩⟩,⟨⟨Z685,Z4921,Z7835,Z685⟩,⟨Z1821,(R (R (R (R Z5448 u27 27) u91 91) u100 100) u114 114),Z1821,Z1821⟩,⟨Z2667,(R (R Z6176 u16 16) u80 80),Z2667,Z2667⟩,⟨(R (R Z3992 u27 27) u91 91),Z7002,(R (R Z3992 u27 27) u91 91),(R (R Z3992 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4359 u27 27) u91 91),Z7273,(R u65 Z65 65)⟩,⟨Z1000,(R (R Z5098 u27 27) u91 91),Z1000,Z1000⟩,⟨Z2055,Z5622,Z2055,Z2055⟩,⟨(R u121 Z2954 121),Z6592,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4602,(R (R Z7474 u16 16) u80 80),(R u71 Z318 71)⟩,⟨Z1221,(R (R (R Z5221 u27 27) u91 91) u127 127),Z1221,Z1221⟩,⟨Z2246,(R Z5749 u127 127),Z2246,Z2246⟩,⟨Z3445,(R (R Z6788 u16 16) u80 80),Z3445,Z3445⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4805 u27 27) u91 91),Z7705,(R Z540 u91 91)⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),Z5368,(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨(R (R Z2452 u103 103) u127 127),(R (R Z5856 u114 114) u127 127),(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,⟨Z3721,Z6877,Z3721,Z3721⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4957 u27 27) u91 91),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1837,(R (R Z5466 u27 27) u91 91),Z1837,Z1837⟩,⟨(R u54 Z2729 54),Z6260,(R u54 Z2729 54),(R u54 Z2729 54)⟩,⟨Z4058,Z7023,Z4058,Z4058⟩⟩⟩,⟨⟨⟨Z152,Z4408,Z7314,Z152⟩,⟨Z1038,(R (R Z5137 u100 100) u127 127),Z1038,Z1038⟩,⟨(R u121 Z2121 121),(R Z5655 u100 100),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u124 (R u121 Z3047 121) 124),Z6664,(R u124 (R u121 Z3047 121) 124),(R u124 (R u121 Z3047 121) 124)⟩⟩,⟨⟨(R u71 Z366 71),Z4654,Z7500,(R u71 Z366 71)⟩,⟨(R u121 Z1270 121),Z5268,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u124 Z2284 124),(R Z5782 u127 127),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3517,Z6806,Z3517,Z3517⟩⟩,⟨⟨Z581,Z4852,Z7780,Z581⟩,⟨(R u65 Z1703 65),(R Z5411 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2509 57),Z6000,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3782,Z6918,Z3782,Z3782⟩⟩,⟨⟨(R u65 Z853 65),(R Z4997 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1903,(R (R Z5484 u27 27) u91 91),Z1903,Z1903⟩,⟨(R u62 (R u54 Z2786 54) 62),(R (R Z6332 u16 16) u80 80),(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩,⟨Z4154,(R (R Z7076 u16 16) u80 80),Z4154,Z4154⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4311 u127 127),Z7163,(R u65 Z20 65)⟩,⟨(R Z915 u114 114),(R Z5055 u127 127),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1961,Z5517,Z1961,Z1961⟩,⟨(R (R Z2872 u103 103) u127 127),Z6432,(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4518,(R (R Z7421 u16 16) u80 80),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u54 Z1095 54),Z5175,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R Z2186 u122 122),(R (R Z5681 u100 100) u114 114),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3321,Z6734,Z3321,Z3321⟩⟩,⟨⟨Z459,(R Z4745 u114 114),Z7585,Z459⟩,⟨(R (R u28 (R Z1419 u27 27) 28) u60 60),(R (R Z5302 u114 114) u127 127),(R (R u28 (R Z1419 u27 27) 28) u60 60),(R (R u28 (R Z1419 u27 27) 28) u60 60)⟩,⟨Z2347,(R Z5813 u127 127),Z2347,Z2347⟩,⟨Z3596,Z6838,Z3596,Z3596⟩⟩,⟨⟨Z646,(R Z4891 u114 114),Z7821,Z646⟩,⟨Z1787,(R (R Z5435 u27 27) u91 91),Z1787,Z1787⟩,⟨Z2644,Z6100,Z2644,Z2644⟩,⟨Z3882,Z6964,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4340 u27 27) u91 91),(R (R Z7198 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R u28 Z979 28),Z5085,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u7 Z1995 7),(R Z5571 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2911,Z6504,Z2911,Z2911⟩⟩,⟨⟨Z293,Z4562,(R (R Z7460 u16 16) u80 80),Z293⟩,⟨(R u7 Z1146 7),(R Z5207 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2225,(R (R Z5706 u100 100) u127 127),Z2225,Z2225⟩,⟨Z3384,Z6766,Z3384,Z3384⟩⟩,⟨⟨Z487,Z4781,Z7621,Z487⟩,⟨Z1569,(R (R Z5322 u27 27) u91 91),Z1569,Z1569⟩,⟨Z2407,(R Z5838 u114 114),Z2407,Z2407⟩,⟨Z3689,Z6864,Z3689,Z3689⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z4931 u114 114),Z7846,(R (R Z701 u80 80) u94 94)⟩,⟨Z1825,(R (R (R (R Z5453 u27 27) u91 91) u100 100) u127 127),Z1825,Z1825⟩,⟨Z2676,Z6200,Z2676,Z2676⟩,⟨Z4010,Z7010,Z4010,Z4010⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4368 u27 27) u91 91) u127 127),Z7283,(R u65 Z69 65)⟩,⟨Z1008,(R Z5115 u100 100),Z1008,Z1008⟩,⟨(R (R Z2077 u100 100) u103 103),(R Z5632 u114 114),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R u121 Z2958 121),Z6612,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4618 u127 127),(R (R Z7480 u16 16) u80 80),(R u71 Z327 71)⟩,⟨Z1225,(R Z5234 u127 127),Z1225,Z1225⟩,⟨Z2253,Z5757,Z2253,Z2253⟩,⟨Z3452,(R (R Z6792 u16 16) u80 80),Z3452,Z3452⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4809 u27 27) u91 91),Z7724,(R Z545 u91 91)⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R Z5384 u114 114),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5865 u127 127),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3737,Z6882,Z3737,Z3737⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4962 u27 27) u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1842,(R (R Z5470 u27 27) u91 91),Z1842,Z1842⟩,⟨Z2761,Z6276,Z2761,Z2761⟩,⟨(R Z4076 u100 100),Z7031,(R Z4076 u100 100),(R Z4076 u100 100)⟩⟩⟩,⟨⟨⟨Z162,Z4427,Z7367,Z162⟩,⟨Z1049,Z5145,Z1049,Z1049⟩,⟨(R u121 Z2128 121),(R Z5659 u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128),Z6684,(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4674 u114 114),Z7539,(R u1 Z389 1)⟩,⟨Z1288,(R Z5276 u127 127),Z1288,Z1288⟩,⟨Z2310,(R Z5790 u114 114),Z2310,Z2310⟩,⟨Z3524,Z6811,Z3524,Z3524⟩⟩,⟨⟨(R (R Z597 u80 80) u92 92),Z4859,Z7795,(R (R Z597 u80 80) u92 92)⟩,⟨Z1723,(R (R Z5418 u27 27) u91 91),Z1723,Z1723⟩,⟨(R u121 Z2548 121),Z6016,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3823,Z6924,Z3823,Z3823⟩⟩,⟨⟨Z864,Z5018,Z864,Z864⟩,⟨(R Z1920 u103 103),(R (R Z5489 u27 27) u91 91),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u62 (R u54 Z2792 54) 62),(R (R Z6348 u16 16) u80 80),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,⟨Z4178,Z7087,Z4178,Z4178⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4318 u27 27) u91 91),Z7167,(R u65 Z24 65)⟩,⟨(R Z942 u27 27),Z5063,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R Z1971 u118 118),(R Z5527 u100 100),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R (R Z2877 u87 87) u103 103) u127 127),Z6448,(R (R (R Z2877 u87 87) u103 103) u127 127),(R (R (R Z2877 u87 87) u103 103) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4527,(R (R Z7437 u16 16) u80 80),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1114,(R Z5180 u114 114),Z1114,Z1114⟩,⟨Z2198,(R Z5688 u100 100),Z2198,Z2198⟩,⟨Z3326,Z6744,Z3326,Z3326⟩⟩,⟨⟨Z470,(R (R Z4753 u27 27) u91 91),Z7602,Z470⟩,⟨(R (R Z1469 u30 30) u61 61),Z5307,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2384 126),Z5819,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3620,Z6851,Z3620,Z3620⟩⟩,⟨⟨Z651,Z4905,Z7826,Z651⟩,⟨Z1805,(R (R Z5439 u27 27) u91 91),Z1805,Z1805⟩,⟨Z2649,Z6124,Z2649,Z2649⟩,⟨Z3974,Z6973,Z3974,Z3974⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4347 u27 27) u91 91) u114 114),Z7219,(R u1 Z40 1)⟩,⟨(R u28 Z984 28),(R (R (R Z5090 u27 27) u91 91) u100 100),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2041,(R Z5580 u127 127),Z2041,Z2041⟩,⟨(R (R Z2926 u118 118) u128 128),Z6524,(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩⟩,⟨⟨Z297,Z4575,(R (R Z7465 u16 16) u80 80),Z297⟩,⟨Z1193,(R (R Z5212 u27 27) u91 91),Z1193,Z1193⟩,⟨Z2237,(R Z5724 u127 127),Z2237,Z2237⟩,⟨Z3390,Z6775,Z3390,Z3390⟩⟩,⟨⟨Z491,(R Z4793 u114 114),Z7627,Z491⟩,⟨(R Z1579 u27 27),(R Z5346 u114 114),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2425,Z5843,Z2425,Z2425⟩,⟨Z3707,Z6868,Z3707,Z3707⟩⟩,⟨⟨Z705,(R Z4940 u100 100),Z705,Z705⟩,⟨Z1829,(R (R Z5457 u27 27) u91 91),Z1829,Z1829⟩,⟨(R u124 Z2697 124),Z6216,(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z4019,Z7014,Z4019,Z4019⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4383,(R (R Z7293 u16 16) u80 80),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1017 u92 92),(R Z5121 u114 114),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2083,(R (R Z5642 u114 114) u127 127),Z2083,Z2083⟩,⟨(R u121 Z2962 121),Z6632,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4632,(R (R Z7484 u16 16) u80 80),(R u7 Z337 7)⟩,⟨(R Z1229 u87 87),(R Z5254 u100 100),(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨Z2269,Z5769,Z2269,Z2269⟩,⟨Z3488,Z6798,Z3488,Z3488⟩⟩,⟨⟨(R u28 Z554 28),(R Z4838 u100 100),Z7769,(R u28 Z554 28)⟩,⟨(R u1 Z1672 1),(R Z5397 u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2485,Z5960,Z2485,Z2485⟩,⟨Z3756,Z6905,Z3756,Z3756⟩⟩,⟨⟨(R u1 Z817 1),Z4971,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1879,(R (R (R Z5475 u27 27) u91 91) u114 114),Z1879,Z1879⟩,⟨(R Z2769 u118 118),(R (R Z6296 u16 16) u80 80),(R Z2769 u118 118),(R Z2769 u118 118)⟩,⟨Z4087,Z7048,Z4087,Z4087⟩⟩⟩,⟨⟨⟨Z166,(R Z4447 u114 114),Z7388,Z166⟩,⟨(R Z1070 u87 87),(R Z5156 u127 127),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R Z2160 u58 58),(R Z5665 u100 100),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6708,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4683 u114 114),Z7547,(R u65 Z418 65)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5284 u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5795 u127 127),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3550,Z6815,Z3550,Z3550⟩⟩,⟨⟨Z606,(R Z4867 u127 127),Z7801,Z606⟩,⟨Z1735,(R (R Z5422 u27 27) u91 91),Z1735,Z1735⟩,⟨(R u54 Z2566 54),Z6040,(R u54 Z2566 54),(R u54 Z2566 54)⟩,⟨Z3833,Z6931,Z3833,Z3833⟩⟩,⟨⟨Z882,(R Z5036 u114 114),Z882,Z882⟩,⟨Z1924,(R (R (R Z5494 u27 27) u91 91) u114 114),Z1924,Z1924⟩,⟨Z2828,Z6368,Z2828,Z2828⟩,⟨Z4218,Z7123,Z4218,Z4218⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4271,Z7147,(R u1 Z7 1)⟩,⟨Z895,(R Z5043 u114 114),Z895,Z895⟩,⟨(R u54 Z1936 54),(R (R Z5500 u27 27) u91 91),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨Z2839,Z6400,Z2839,Z2839⟩⟩,⟨⟨(R Z189 u100 100),(R Z4487 u100 100),(R (R Z7408 u16 16) u80 80),(R Z189 u100 100)⟩,⟨Z1076,Z5162,Z1076,Z1076⟩,⟨Z2167,(R (R Z5671 u100 100) u127 127),Z2167,Z2167⟩,⟨Z3231,Z6723,Z3231,Z3231⟩⟩,⟨⟨(R u65 Z428 65),(R Z4707 u127 127),Z7561,(R u65 Z428 65)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z5292 u114 114),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2334,(R Z5802 u114 114),Z2334,Z2334⟩,⟨Z3581,Z6824,Z3581,Z3581⟩⟩,⟨⟨Z621,Z4876,Z7810,Z621⟩,⟨(R (R Z1762 u100 100) u114 114),(R (R Z5427 u27 27) u91 91),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2620,Z6060,Z2620,Z2620⟩,⟨Z3854,(R (R Z6939 u16 16) u80 80),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4326 u27 27) u91 91),(R (R Z7189 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R (R Z969 u87 87) u91 91),Z5069,(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R u7 Z1981 7),Z5551,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2885,Z6472,Z2885,Z2885⟩⟩,⟨⟨Z268,Z4543,(R (R Z7443 u16 16) u80 80),Z268⟩,⟨(R (R Z1128 u94 94) u118 118),Z5187,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2214,(R (R Z5695 u100 100) u114 114),Z2214,Z2214⟩,⟨Z3355,Z6757,Z3355,Z3355⟩⟩,⟨⟨Z479,(R Z4767 u127 127),Z7608,Z479⟩,⟨Z1485,(R (R (R Z5315 u27 27) u91 91) u100 100),Z1485,Z1485⟩,⟨(R u126 Z2393 126),(R (R Z5827 u114 114) u127 127),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3647,Z6857,Z3647,Z3647⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4915 u114 114),Z7831,(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1817 u103 103),(R (R (R Z5445 u27 27) u91 91) u100 100),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2663,Z6148,Z2663,Z2663⟩,⟨Z3986,Z6979,Z3986,Z3986⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4355 u27 27) u91 91),Z7265,(R u65 Z62 65)⟩,⟨(R u28 Z990 28),(R (R Z5095 u27 27) u91 91),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2052,(R Z5602 u114 114),Z2052,Z2052⟩,⟨(R u57 Z2946 57),Z6580,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4594,(R (R Z7470 u16 16) u80 80),(R u7 Z314 7)⟩,⟨Z1207,(R (R Z5217 u27 27) u91 91),Z1207,Z1207⟩,⟨Z2242,(R (R Z5742 u114 114) u127 127),Z2242,Z2242⟩,⟨Z3428,(R (R Z6785 u16 16) u80 80),Z3428,Z3428⟩⟩,⟨⟨(R Z518 u27 27),(R (R Z4802 u27 27) u91 91),Z7671,(R Z518 u27 27)⟩,⟨(R (R (R Z1605 u87 87) u91 91) u127 127),(R Z5359 u100 100),(R (R (R Z1605 u87 87) u91 91) u127 127),(R (R (R Z1605 u87 87) u91 91) u127 127)⟩,⟨(R (R Z2448 u103 103) u127 127),(R Z5851 u127 127),(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,⟨Z3715,Z6874,Z3715,Z3715⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4953 u27 27) u91 91),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1834,(R (R (R Z5463 u27 27) u91 91) u127 127),Z1834,Z1834⟩,⟨Z2719,Z6244,Z2719,Z2719⟩,⟨Z4038,Z7019,Z4038,Z4038⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4396,(R (R Z7301 u16 16) u80 80),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1023,(R Z5131 u100 100),Z1023,Z1023⟩,⟨(R u121 Z2115 121),(R Z5651 u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3030 57),Z6652,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4647 u127 127),Z7496,(R u71 Z361 71)⟩,⟨Z1235,Z5263,Z1235,Z1235⟩,⟨(R u124 Z2278 124),(R (R Z5778 u114 114) u127 127),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3501,Z6803,Z3501,Z3501⟩⟩,⟨⟨(R u28 Z566 28),(R (R Z4843 u100 100) u114 114),Z7777,(R u28 Z566 28)⟩,⟨(R u65 Z1698 65),(R (R Z5407 u114 114) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2505 u80 80) u128 128),Z5984,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3763,Z6914,Z3763,Z3763⟩⟩,⟨⟨(R u65 Z847 65),(R Z4992 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1895,(R (R Z5481 u27 27) u91 91),Z1895,Z1895⟩,⟨(R u62 (R u54 Z2780 54) 62),(R (R Z6320 u16 16) u80 80),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,⟨(R (R Z4130 u27 27) u91 91),(R (R Z7073 u16 16) u80 80),(R (R Z4130 u27 27) u91 91),(R (R Z4130 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4279,Z7153,(R u1 Z17 1)⟩,⟨(R Z912 u114 114),Z5048,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1954,(R (R (R Z5507 u27 27) u91 91) u127 127),Z1954,Z1954⟩,⟨Z2850,Z6420,Z2850,Z2850⟩⟩,⟨⟨Z194,(R (R Z4510 u100 100) u127 127),(R (R Z7417 u16 16) u80 80),Z194⟩,⟨Z1082,(R Z5172 u114 114),Z1082,Z1082⟩,⟨Z2180,(R Z5676 u100 100),Z2180,Z2180⟩,⟨Z3317,Z6727,Z3317,Z3317⟩⟩,⟨⟨Z452,Z4734,Z7580,Z452⟩,⟨(R u28 Z1411 28),(R Z5298 u114 114),(R u28 Z1411 28),(R u28 Z1411 28)⟩,⟨Z2344,Z5807,Z2344,Z2344⟩,⟨Z3589,Z6832,Z3589,Z3589⟩⟩,⟨⟨Z629,(R Z4888 u127 127),Z7817,Z629⟩,⟨Z1768,(R (R Z5432 u27 27) u91 91),Z1768,Z1768⟩,⟨Z2637,Z6084,Z2637,Z2637⟩,⟨Z3875,Z6947,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4332 u27 27) u91 91),(R (R Z7195 u16 16) u80 80),(R u65 Z33 65)⟩,⟨(R u28 Z975 28),Z5078,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u7 Z1990 7),Z5562,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2897,Z6488,Z2897,Z2897⟩⟩,⟨⟨Z289,Z4554,(R (R Z7456 u16 16) u80 80),Z289⟩,⟨(R u7 Z1141 7),Z5201,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2222,(R (R Z5701 u100 100) u127 127),Z2222,Z2222⟩,⟨Z3375,Z6761,Z3375,Z3375⟩⟩,⟨⟨Z483,Z4773,Z7615,Z483⟩,⟨(R Z1498 u94 94),(R (R Z5319 u27 27) u91 91),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2402,Z5832,Z2402,Z2402⟩,⟨Z3656,Z6861,Z3656,Z3656⟩⟩,⟨⟨Z687,Z4927,Z7837,Z687⟩,⟨Z1822,(R (R (R Z5449 u27 27) u91 91) u100 100),Z1822,Z1822⟩,⟨Z2669,Z6184,Z2669,Z2669⟩,⟨(R Z4002 u100 100),Z7003,(R Z4002 u100 100),(R Z4002 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4360 u27 27) u91 91),Z7274,(R u65 Z66 65)⟩,⟨Z1002,(R (R Z5099 u27 27) u91 91),Z1002,Z1002⟩,⟨Z2070,(R Z5626 u114 114),Z2070,Z2070⟩,⟨(R u121 Z2955 121),Z6596,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4603,(R (R Z7475 u16 16) u80 80),(R u71 Z319 71)⟩,⟨Z1222,(R Z5223 u100 100),Z1222,Z1222⟩,⟨Z2247,Z5753,Z2247,Z2247⟩,⟨Z3446,(R (R Z6789 u16 16) u80 80),Z3446,Z3446⟩⟩,⟨⟨Z541,(R (R Z4806 u27 27) u91 91),Z7708,Z541⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5370,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R (R Z2453 u103 103) u127 127),(R Z5857 u114 114),(R (R Z2453 u103 103) u127 127),(R (R Z2453 u103 103) u127 127)⟩,⟨Z3722,Z6878,Z3722,Z3722⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4959 u27 27) u91 91),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1838,(R (R (R Z5467 u27 27) u91 91) u114 114),Z1838,Z1838⟩,⟨Z2735,Z6264,Z2735,Z2735⟩,⟨Z4059,Z7025,Z4059,Z4059⟩⟩⟩,⟨⟨⟨Z159,(R Z4418 u127 127),Z7324,Z159⟩,⟨Z1044,Z5138,Z1044,Z1044⟩,⟨(R u121 Z2123 121),(R Z5656 u100 100),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3058 121),Z6668,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4662,Z7520,(R u71 Z367 71)⟩,⟨(R u121 Z1271 121),(R Z5271 u114 114),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u124 Z2287 124),Z5783,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3519,Z6807,Z3519,Z3519⟩⟩,⟨⟨Z587,(R Z4853 u114 114),Z7788,Z587⟩,⟨(R u65 Z1704 65),Z5412,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2518 57),Z6004,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3783,Z6919,Z3783,Z3783⟩⟩,⟨⟨(R u65 Z854 65),(R Z4998 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1905,(R (R Z5485 u27 27) u91 91),Z1905,Z1905⟩,⟨(R u62 (R u54 Z2787 54) 62),(R (R Z6336 u16 16) u80 80),(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩,⟨Z4162,(R (R Z7077 u16 16) u80 80),Z4162,Z4162⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4313 u27 27) u91 91),Z7164,(R u65 Z21 65)⟩,⟨(R Z916 u114 114),Z5057,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1963,(R Z5520 u127 127),Z1963,Z1963⟩,⟨(R (R Z2873 u87 87) u127 127),Z6436,(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4519,(R (R Z7422 u16 16) u80 80),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1103,(R Z5177 u127 127),Z1103,Z1103⟩,⟨(R Z2187 u122 122),(R Z5683 u100 100),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3322,Z6740,Z3322,Z3322⟩⟩,⟨⟨Z461,Z4747,Z7586,Z461⟩,⟨(R (R u28 Z1420 28) u60 60),Z5303,(R (R u28 Z1420 28) u60 60),(R (R u28 Z1420 28) u60 60)⟩,⟨(R u126 Z2377 126),(R Z5815 u127 127),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3609,Z6848,Z3609,Z3609⟩⟩,⟨⟨Z647,(R (R Z4893 u114 114) u127 127),Z7823,Z647⟩,⟨Z1788,(R (R Z5436 u27 27) u91 91),Z1788,Z1788⟩,⟨Z2645,(R (R Z6112 u16 16) u80 80),Z2645,Z2645⟩,⟨Z3883,Z6965,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4342 u27 27) u91 91),(R (R Z7199 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z980,(R Z5087 u127 127),Z980,Z980⟩,⟨(R u7 Z1996 7),(R (R Z5576 u114 114) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2914,Z6508,Z2914,Z2914⟩⟩,⟨⟨Z294,(R Z4566 u114 114),(R (R Z7461 u16 16) u80 80),Z294⟩,⟨(R u7 Z1148 7),(R (R Z5209 u27 27) u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2232,(R Z5711 u114 114),Z2232,Z2232⟩,⟨Z3385,Z6767,Z3385,Z3385⟩⟩,⟨⟨Z488,(R (R Z4784 u27 27) u91 91),Z7623,Z488⟩,⟨(R Z1574 u27 27),(R (R Z5323 u27 27) u91 91),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2408,(R Z5839 u114 114),Z2408,Z2408⟩,⟨Z3690,Z6865,Z3690,Z3690⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z4932,Z7847,(R (R Z702 u80 80) u94 94)⟩,⟨Z1826,(R (R Z5454 u27 27) u91 91),Z1826,Z1826⟩,⟨Z2678,Z6204,Z2678,Z2678⟩,⟨Z4011,Z7011,Z4011,Z4011⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4375 u100 100),Z7284,(R u65 Z70 65)⟩,⟨Z1009,Z5116,Z1009,Z1009⟩,⟨(R (R Z2078 u100 100) u103 103),Z5634,(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R u121 Z2959 121),Z6616,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u87 87) u103 103),(R Z4619 u127 127),(R (R Z7481 u16 16) u80 80),(R (R (R u71 Z333 71) u87 87) u103 103)⟩,⟨Z1226,Z5238,Z1226,Z1226⟩,⟨Z2255,(R Z5760 u127 127),Z2255,Z2255⟩,⟨Z3454,Z6793,Z3454,Z3454⟩⟩,⟨⟨Z546,(R (R Z4810 u27 27) u91 91),Z7725,Z546⟩,⟨Z1659,Z5387,Z1659,Z1659⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R Z5867 u127 127),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3739,Z6883,Z3739,Z3739⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z4963 u27 27) u91 91),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1844,(R (R (R Z5472 u27 27) u91 91) u127 127),Z1844,Z1844⟩,⟨Z2764,Z6284,Z2764,Z2764⟩,⟨Z4079,Z7035,Z4079,Z4079⟩⟩⟩,⟨⟨⟨Z163,Z4435,Z7372,Z163⟩,⟨Z1054,Z5148,Z1054,Z1054⟩,⟨Z2131,(R Z5660 u100 100),Z2131,Z2131⟩,⟨(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),Z6688,(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4679 u114 114),Z7540,(R u1 Z392 1)⟩,⟨(R u28 Z1290 28),Z5277,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5791,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3545,Z6812,Z3545,Z3545⟩⟩,⟨⟨(R (R Z598 u80 80) u92 92),Z4861,Z7798,(R (R Z598 u80 80) u92 92)⟩,⟨Z1724,(R (R (R Z5419 u27 27) u91 91) u100 100),Z1724,Z1724⟩,⟨(R u121 Z2550 121),Z6020,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3824,Z6926,Z3824,Z3824⟩⟩,⟨⟨Z875,(R Z5023 u114 114),Z875,Z875⟩,⟨(R Z1921 u103 103),(R (R Z5490 u27 27) u91 91),(R Z1921 u103 103),(R Z1921 u103 103)⟩,⟨Z2825,Z6352,Z2825,Z2825⟩,⟨(R (R Z4195 u27 27) u91 91),Z7091,(R (R Z4195 u27 27) u91 91),(R (R Z4195 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4319 u27 27) u91 91),Z7171,(R u65 Z25 65)⟩,⟨(R Z943 u27 27),Z5064,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R Z1973 u118 118),(R Z5529 u100 100),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2878,Z6452,Z2878,Z2878⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4530 u114 114),(R (R Z7438 u16 16) u80 80),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1123 u94 94),(R (R Z5182 u114 114) u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2207,(R Z5689 u100 100),Z2207,Z2207⟩,⟨Z3328,Z6745,Z3328,Z3328⟩⟩,⟨⟨Z472,(R Z4756 u100 100),Z7603,Z472⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5309 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2386 126),Z5820,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3632,Z6852,Z3632,Z3632⟩⟩,⟨⟨Z652,(R (R Z4906 u27 27) u91 91),Z7827,Z652⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z5440 u27 27) u91 91),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2656,Z6128,Z2656,Z2656⟩,⟨Z3975,Z6974,Z3975,Z3975⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4348 u27 27) u91 91) u114 114),Z7224,(R u1 Z41 1)⟩,⟨(R u28 Z985 28),(R (R Z5091 u27 27) u91 91),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z2042,Z5581,Z2042,Z2042⟩,⟨(R (R Z2928 u118 118) u128 128),Z6528,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨Z298,Z4578,(R (R Z7466 u16 16) u80 80),Z298⟩,⟨Z1195,(R (R Z5213 u27 27) u91 91),Z1195,Z1195⟩,⟨Z2238,(R Z5731 u127 127),Z2238,Z2238⟩,⟨Z3412,Z6777,Z3412,Z3412⟩⟩,⟨⟨Z492,Z4796,Z7630,Z492⟩,⟨Z1582,Z5347,Z1582,Z1582⟩,⟨Z2427,Z5844,Z2427,Z2427⟩,⟨Z3708,Z6869,Z3708,Z3708⟩⟩,⟨⟨(R u7 Z716 7),(R Z4946 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1830,(R (R (R Z5458 u27 27) u91 91) u114 114),Z1830,Z1830⟩,⟨Z2699,Z6224,Z2699,Z2699⟩,⟨Z4022,Z7015,Z4022,Z4022⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4387,(R (R Z7294 u16 16) u80 80),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1018 u92 92),(R Z5126 u127 127),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u57 Z2086 57),Z5643,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2963 121),Z6636,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4634,Z7489,(R u7 Z338 7)⟩,⟨(R Z1230 u87 87),(R Z5255 u100 100),(R Z1230 u87 87),(R Z1230 u87 87)⟩,⟨(R u124 Z2271 124),Z5770,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3489,Z6799,Z3489,Z3489⟩⟩,⟨⟨Z555,(R Z4839 u100 100),Z7771,Z555⟩,⟨(R u65 Z1689 65),Z5399,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2491,Z5968,Z2491,Z2491⟩,⟨Z3758,Z6908,Z3758,Z3758⟩⟩,⟨⟨(R u1 Z823 1),Z4975,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1885,(R (R Z5476 u27 27) u91 91),Z1885,Z1885⟩,⟨(R Z2770 u118 118),(R (R Z6300 u16 16) u80 80),(R Z2770 u118 118),(R Z2770 u118 118)⟩,⟨Z4091,Z7062,Z4091,Z4091⟩⟩⟩,⟨⟨⟨Z178,(R Z4478 u100 100),Z7390,Z178⟩,⟨(R Z1072 u87 87),Z5157,(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5666 u100 100) u114 114),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6712,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4684 u114 114),Z7548,(R u65 Z421 65)⟩,⟨Z1322,Z5285,Z1322,Z1322⟩,⟨(R Z2321 u61 61),(R Z5796 u114 114),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3563,Z6816,Z3563,Z3563⟩⟩,⟨⟨Z609,Z4868,Z7803,Z609⟩,⟨Z1743,(R (R Z5423 u27 27) u91 91),Z1743,Z1743⟩,⟨(R u54 Z2579 54),(R (R Z6044 u16 16) u80 80),(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3835,(R (R Z6932 u16 16) u80 80),Z3835,Z3835⟩⟩,⟨⟨Z885,Z5038,Z885,Z885⟩,⟨Z1925,(R (R (R Z5495 u27 27) u91 91) u114 114),Z1925,Z1925⟩,⟨Z2829,Z6376,Z2829,Z2829⟩,⟨Z4234,Z7124,Z4234,Z4234⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4274,Z7148,(R u1 Z13 1)⟩,⟨Z901,(R Z5044 u114 114),Z901,Z901⟩,⟨Z1937,(R (R (R Z5502 u27 27) u91 91) u127 127),Z1937,Z1937⟩,⟨Z2840,Z6404,Z2840,Z2840⟩⟩,⟨⟨(R Z190 u100 100),(R (R Z4490 u100 100) u114 114),(R (R Z7411 u16 16) u80 80),(R Z190 u100 100)⟩,⟨Z1077,(R Z5164 u127 127),Z1077,Z1077⟩,⟨Z2173,(R Z5672 u100 100),Z2173,Z2173⟩,⟨(R (R Z3232 u61 61) u64 64),Z6724,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4711,Z7564,(R u65 Z430 65)⟩,⟨(R u28 Z1405 28),Z5294,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2336,(R Z5803 u114 114),Z2336,Z2336⟩,⟨Z3582,Z6827,Z3582,Z3582⟩⟩,⟨⟨Z623,(R Z4882 u127 127),Z7812,Z623⟩,⟨(R (R Z1764 u100 100) u114 114),(R (R Z5428 u27 27) u91 91),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2623,Z6068,Z2623,Z2623⟩,⟨Z3861,(R (R Z6940 u16 16) u80 80),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4327 u27 27) u91 91),(R (R Z7191 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z970,(R Z5072 u127 127),Z970,Z970⟩,⟨(R u7 Z1984 7),Z5556,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2888,Z6476,Z2888,Z2888⟩⟩,⟨⟨Z269,(R Z4550 u127 127),(R (R Z7453 u16 16) u80 80),Z269⟩,⟨(R u7 Z1132 7),(R Z5191 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2217,(R (R (R Z5697 u100 100) u114 114) u127 127),Z2217,Z2217⟩,⟨Z3357,Z6758,Z3357,Z3357⟩⟩,⟨⟨Z480,Z4768,Z7609,Z480⟩,⟨Z1487,(R (R Z5316 u27 27) u91 91),Z1487,Z1487⟩,⟨(R u126 Z2394 126),Z5828,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3649,Z6858,Z3649,Z3649⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z4917,Z7832,(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1819,(R (R (R Z5446 u27 27) u91 91) u100 100),Z1819,Z1819⟩,⟨Z2665,Z6168,Z2665,Z2665⟩,⟨(R (R Z3990 u27 27) u91 91),Z6980,(R (R Z3990 u27 27) u91 91),(R (R Z3990 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4356 u27 27) u91 91),Z7266,(R u65 Z63 65)⟩,⟨Z997,(R (R (R Z5096 u27 27) u91 91) u114 114),Z997,Z997⟩,⟨Z2053,Z5605,Z2053,Z2053⟩,⟨(R u57 Z2947 57),Z6584,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4595,(R (R Z7471 u16 16) u80 80),(R u7 Z315 7)⟩,⟨Z1219,(R (R Z5218 u27 27) u91 91),Z1219,Z1219⟩,⟨Z2243,Z5744,Z2243,Z2243⟩,⟨Z3441,(R (R Z6786 u16 16) u80 80),Z3441,Z3441⟩⟩,⟨⟨(R Z519 u27 27),(R (R Z4803 u27 27) u91 91),Z7672,(R Z519 u27 27)⟩,⟨Z1606,Z5363,Z1606,Z1606⟩,⟨(R Z2449 u103 103),(R Z5853 u114 114),(R Z2449 u103 103),(R Z2449 u103 103)⟩,⟨Z3716,Z6875,Z3716,Z3716⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4954 u27 27) u91 91) u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1835,(R (R Z5464 u27 27) u91 91),Z1835,Z1835⟩,⟨(R u54 Z2722 54),Z6248,(R u54 Z2722 54),(R u54 Z2722 54)⟩,⟨(R Z4046 u127 127),Z7020,(R Z4046 u127 127),(R Z4046 u127 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4399 u114 114),(R (R Z7302 u16 16) u80 80),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1027,(R (R Z5132 u100 100) u114 114),Z1027,Z1027⟩,⟨(R u121 Z2117 121),(R Z5653 u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3032 57),Z6656,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4648 u127 127),Z7498,(R u71 Z363 71)⟩,⟨(R u57 Z1242 57),Z5264,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u124 Z2280 124),Z5779,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3503,Z6804,Z3503,Z3503⟩⟩,⟨⟨Z574,(R Z4845 u100 100),Z7778,Z574⟩,⟨(R u65 Z1700 65),Z5408,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2506 u80 80) u128 128),Z5988,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3775,Z6916,Z3775,Z3775⟩⟩,⟨⟨(R u65 Z849 65),(R Z4994 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1897,(R (R (R Z5482 u27 27) u91 91) u114 114),Z1897,Z1897⟩,⟨(R u62 (R u54 Z2781 54) 62),(R (R Z6324 u16 16) u80 80),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,⟨(R Z4142 u100 100),(R (R Z7074 u16 16) u80 80),(R Z4142 u100 100),(R Z4142 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4283,Z7154,(R u1 Z18 1)⟩,⟨(R Z913 u114 114),Z5051,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1957,(R Z5509 u100 100),Z1957,Z1957⟩,⟨Z2851,Z6424,Z2851,Z2851⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4511 u100 100) u127 127),(R (R Z7418 u16 16) u80 80),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u54 Z1086 54),Z5173,(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R Z2183 u122 122),(R (R Z5679 u100 100) u127 127),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3318,Z6731,Z3318,Z3318⟩⟩,⟨⟨Z453,(R (R Z4736 u27 27) u91 91),Z7581,Z453⟩,⟨(R u28 (R Z1415 u27 27) 28),(R Z5299 u114 114),(R u28 (R Z1415 u27 27) 28),(R u28 (R Z1415 u27 27) 28)⟩,⟨Z2345,(R Z5810 u127 127),Z2345,Z2345⟩,⟨Z3591,Z6835,Z3591,Z3591⟩⟩,⟨⟨Z635,(R Z4889 u114 114),Z7818,Z635⟩,⟨Z1771,(R (R Z5433 u27 27) u91 91),Z1771,Z1771⟩,⟨Z2642,Z6092,Z2642,Z2642⟩,⟨Z3880,Z6953,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4334 u27 27) u91 91),(R (R Z7196 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z976,Z5081,Z976,Z976⟩,⟨(R u7 Z1992 7),Z5563,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2903 u64 64),Z6492,(R Z2903 u64 64),(R Z2903 u64 64)⟩⟩,⟨⟨Z291,Z4555,(R (R Z7457 u16 16) u80 80),Z291⟩,⟨(R u7 Z1143 7),(R Z5202 u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2223,(R Z5702 u100 100),Z2223,Z2223⟩,⟨Z3378,Z6762,Z3378,Z3378⟩⟩,⟨⟨Z485,Z4774,Z7616,Z485⟩,⟨Z1553,(R (R Z5320 u27 27) u91 91),Z1553,Z1553⟩,⟨Z2404,(R Z5834 u127 127),Z2404,Z2404⟩,⟨Z3663,Z6862,Z3663,Z3663⟩⟩,⟨⟨Z696,Z4928,Z7843,Z696⟩,⟨Z1823,(R (R (R Z5450 u27 27) u91 91) u100 100),Z1823,Z1823⟩,⟨Z2670,Z6188,Z2670,Z2670⟩,⟨Z4006,Z7006,Z4006,Z4006⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4366 u27 27) u91 91) u127 127),Z7275,(R u65 Z67 65)⟩,⟨Z1003,(R (R (R Z5101 u27 27) u91 91) u127 127),Z1003,Z1003⟩,⟨Z2071,Z5628,Z2071,Z2071⟩,⟨(R u121 Z2956 121),Z6600,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4607,(R (R Z7477 u16 16) u80 80),(R u71 Z320 71)⟩,⟨Z1223,Z5227,Z1223,Z1223⟩,⟨Z2249,Z5754,Z2249,Z2249⟩,⟨Z3447,(R (R Z6790 u16 16) u80 80),Z3447,Z3447⟩⟩,⟨⟨(R Z543 u91 91),(R (R (R Z4807 u27 27) u91 91) u114 114),Z7714,(R Z543 u91 91)⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R Z5376 u114 114),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨Z2454,(R (R Z5859 u114 114) u127 127),Z2454,Z2454⟩,⟨Z3733,Z6879,Z3733,Z3733⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4960 u27 27) u91 91) u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1839,(R (R Z5468 u27 27) u91 91),Z1839,Z1839⟩,⟨(R Z2745 u61 61),Z6268,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨(R (R Z4063 u27 27) u91 91),Z7026,(R (R Z4063 u27 27) u91 91),(R (R Z4063 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨Z160,(R Z4419 u127 127),Z7325,Z160⟩,⟨Z1046,Z5141,Z1046,Z1046⟩,⟨(R u121 Z2125 121),(R (R Z5657 u100 100) u114 114),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u124 Z3105 124),Z6672,(R u124 Z3105 124),(R u124 Z3105 124)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4670 u127 127),Z7533,(R u71 Z370 71)⟩,⟨(R u121 Z1279 121),Z5272,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2290 u100 100),(R Z5785 u127 127),(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3521,Z6809,Z3521,Z3521⟩⟩,⟨⟨(R (R Z593 u80 80) u92 92),Z4855,Z7789,(R (R Z593 u80 80) u92 92)⟩,⟨Z1706,(R Z5414 u127 127),Z1706,Z1706⟩,⟨(R u121 Z2544 121),Z6008,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3789,Z6920,Z3789,Z3789⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5001 u100 100) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1914,(R (R (R Z5487 u27 27) u91 91) u127 127),Z1914,Z1914⟩,⟨(R u62 (R u54 Z2789 54) 62),(R (R Z6340 u16 16) u80 80),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,⟨(R Z4166 u114 114),(R (R Z7078 u16 16) u80 80),(R Z4166 u114 114),(R Z4166 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4315 u27 27) u91 91),Z7165,(R u65 Z22 65)⟩,⟨(R Z938 u27 27),(R (R Z5058 u27 27) u91 91),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1965,(R Z5524 u100 100),Z1965,Z1965⟩,⟨(R (R (R Z2875 u87 87) u103 103) u127 127),Z6440,(R (R (R Z2875 u87 87) u103 103) u127 127),(R (R (R Z2875 u87 87) u103 103) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4523,(R (R Z7425 u16 16) u80 80),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1105,(R Z5178 u114 114),Z1105,Z1105⟩,⟨(R Z2188 u122 122),(R (R Z5686 u100 100) u127 127),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3323,Z6741,Z3323,Z3323⟩⟩,⟨⟨Z467,Z4748,Z7597,Z467⟩,⟨Z1447,Z5304,Z1447,Z1447⟩,⟨(R u126 Z2380 126),(R Z5817 u114 114),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3610,Z6849,Z3610,Z3610⟩⟩,⟨⟨Z649,Z4894,Z7824,Z649⟩,⟨Z1790,(R (R (R Z5437 u27 27) u91 91) u114 114),Z1790,Z1790⟩,⟨Z2646,Z6116,Z2646,Z2646⟩,⟨Z3884,Z6968,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4343 u27 27) u91 91),(R (R Z7200 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R u28 Z981 28),(R (R Z5088 u27 27) u91 91),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u7 Z1997 7),Z5577,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2923,Z6512,Z2923,Z2923⟩⟩,⟨⟨Z295,(R Z4567 u114 114),(R (R Z7463 u16 16) u80 80),Z295⟩,⟨(R u7 Z1149 7),(R (R (R Z5210 u27 27) u91 91) u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2233,Z5714,Z2233,Z2233⟩,⟨Z3386,Z6771,Z3386,Z3386⟩⟩,⟨⟨Z489,(R Z4787 u100 100),Z7624,Z489⟩,⟨Z1577,(R (R Z5324 u27 27) u91 91),Z1577,Z1577⟩,⟨Z2413,(R Z5840 u114 114),Z2413,Z2413⟩,⟨Z3691,Z6866,Z3691,Z3691⟩⟩,⟨⟨(R Z703 u94 94),Z4933,Z7850,(R Z703 u94 94)⟩,⟨Z1827,(R (R Z5455 u27 27) u91 91),Z1827,Z1827⟩,⟨Z2682,Z6208,Z2682,Z2682⟩,⟨Z4014,Z7012,Z4014,Z4014⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4379,Z7287,(R u65 Z71 65)⟩,⟨Z1012,Z5117,Z1012,Z1012⟩,⟨(R (R Z2079 u100 100) u103 103),(R Z5638 u114 114),(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,⟨(R u121 Z2960 121),Z6620,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z334,(R Z4627 u114 114),(R (R Z7482 u16 16) u80 80),Z334⟩,⟨Z1227,(R Z5248 u100 100),Z1227,Z1227⟩,⟨Z2257,Z5761,Z2257,Z2257⟩,⟨Z3456,Z6794,Z3456,Z3456⟩⟩,⟨⟨Z548,(R (R (R Z4812 u27 27) u91 91) u127 127),Z7730,Z548⟩,⟨(R u1 Z1663 1),(R Z5389 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z5870 u127 127),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3741,(R (R Z6886 u16 16) u80 80),Z3741,Z3741⟩⟩,⟨⟨Z811,(R (R (R Z4965 u27 27) u91 91) u127 127),Z811,Z811⟩,⟨Z1871,(R (R Z5473 u27 27) u91 91),Z1871,Z1871⟩,⟨(R Z2766 u118 118),Z6288,(R Z2766 u118 118),(R Z2766 u118 118)⟩,⟨Z4082,Z7036,Z4082,Z4082⟩⟩⟩,⟨⟨⟨Z164,Z4439,Z7375,Z164⟩,⟨Z1058,(R Z5151 u114 114),Z1058,Z1058⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z5662 u100 100) u127 127),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u124 (R (R Z3121 u92 92) u122 122) 124),Z6700,(R u124 (R (R Z3121 u92 92) u122 122) 124),(R u124 (R (R Z3121 u92 92) u122 122) 124)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4680 u114 114),Z7542,(R u1 Z398 1)⟩,⟨(R u28 Z1291 28),(R Z5279 u114 114),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5792,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3546,Z6813,Z3546,Z3546⟩⟩,⟨⟨Z599,(R Z4862 u114 114),Z7799,Z599⟩,⟨Z1726,(R (R Z5420 u27 27) u91 91),Z1726,Z1726⟩,⟨(R u121 Z2551 121),Z6028,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3829,Z6929,Z3829,Z3829⟩⟩,⟨⟨Z877,Z5025,Z877,Z877⟩,⟨Z1922,(R (R Z5491 u27 27) u91 91),Z1922,Z1922⟩,⟨Z2826,Z6356,Z2826,Z2826⟩,⟨(R Z4206 u100 100),Z7120,(R Z4206 u100 100),(R Z4206 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4320 u27 27) u91 91),Z7172,(R u65 Z26 65)⟩,⟨(R (R Z964 u87 87) u91 91),Z5066,(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨(R Z1974 u118 118),(R (R Z5531 u100 100) u127 127),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u54 Z2881 54),Z6460,(R u54 Z2881 54),(R u54 Z2881 54)⟩⟩,⟨⟨Z247,(R Z4531 u114 114),(R (R Z7439 u16 16) u80 80),Z247⟩,⟨(R (R Z1124 u94 94) u118 118),Z5183,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2210,(R (R Z5692 u100 100) u127 127),Z2210,Z2210⟩,⟨Z3335,(R (R Z6749 u16 16) u80 80),Z3335,Z3335⟩⟩,⟨⟨Z476,Z4758,Z7605,Z476⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5311 u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u126 Z2388 126),(R Z5822 u127 127),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3642,Z6853,Z3642,Z3642⟩⟩,⟨⟨Z657,Z4911,Z7828,Z657⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R (R Z5442 u27 27) u91 91) u127 127),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2658,Z6136,Z2658,Z2658⟩,⟨Z3976,Z6975,Z3976,Z3976⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4350 u27 27) u91 91),Z7225,(R u1 Z42 1)⟩,⟨(R u28 Z987 28),(R (R Z5092 u27 27) u91 91),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2044,(R Z5583 u127 127),Z2044,Z2044⟩,⟨(R Z2929 u128 128),Z6532,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4587 u127 127),(R (R Z7467 u16 16) u80 80),(R u7 Z302 7)⟩,⟨Z1197,(R (R Z5214 u27 27) u91 91),Z1197,Z1197⟩,⟨Z2239,(R Z5738 u114 114),Z2239,Z2239⟩,⟨Z3422,(R (R Z6779 u16 16) u80 80),Z3422,Z3422⟩⟩,⟨⟨Z493,(R (R Z4799 u27 27) u91 91),Z7631,Z493⟩,⟨(R (R (R Z1601 u87 87) u91 91) u127 127),(R Z5352 u100 100),(R (R (R Z1601 u87 87) u91 91) u127 127),(R (R (R Z1601 u87 87) u91 91) u127 127)⟩,⟨Z2431,(R Z5846 u127 127),Z2431,Z2431⟩,⟨Z3710,Z6871,Z3710,Z3710⟩⟩,⟨⟨(R u7 Z719 7),Z4947,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1831,(R (R Z5459 u27 27) u91 91),Z1831,Z1831⟩,⟨(R u124 Z2701 124),Z6232,(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z4023,Z7016,Z4023,Z4023⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4390,(R (R Z7298 u16 16) u80 80),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1020 u92 92),(R Z5127 u100 100),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u57 Z2089 57),Z5644,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6640,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u7 Z340 7),Z4635,Z7490,(R u7 Z340 7)⟩,⟨(R Z1231 u87 87),(R (R Z5257 u100 100) u127 127),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2272,(R Z5773 u127 127),Z2272,Z2272⟩,⟨Z3491,Z6800,Z3491,Z3491⟩⟩,⟨⟨(R u28 Z556 28),(R Z4840 u100 100),Z7772,(R u28 Z556 28)⟩,⟨(R u65 Z1692 65),(R Z5403 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2501 u128 128),(R (R Z5972 u16 16) u80 80),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3759,Z6909,Z3759,Z3759⟩⟩,⟨⟨(R u65 Z840 65),Z4984,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1888,(R (R Z5477 u27 27) u91 91),Z1888,Z1888⟩,⟨Z2771,(R (R Z6304 u16 16) u80 80),Z2771,Z2771⟩,⟨Z4095,(R (R Z7068 u16 16) u80 80),Z4095,Z4095⟩⟩⟩,⟨⟨⟨Z179,(R Z4482 u100 100),Z7392,Z179⟩,⟨(R Z1073 u87 87),Z5158,(R Z1073 u87 87),(R Z1073 u87 87)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5667 u100 100),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6714,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4690 u114 114) u127 127),Z7549,(R u65 Z422 65)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z5286 u114 114),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2325,Z5797,Z2325,Z2325⟩,⟨Z3564,Z6817,Z3564,Z3564⟩⟩,⟨⟨Z615,Z4869,Z7806,Z615⟩,⟨Z1756,(R (R Z5424 u27 27) u91 91),Z1756,Z1756⟩,⟨(R Z2584 u58 58),Z6048,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3837,(R (R Z6933 u16 16) u80 80),Z3837,Z3837⟩⟩,⟨⟨Z887,Z5039,Z887,Z887⟩,⟨(R u54 Z1927 54),(R (R (R Z5496 u27 27) u91 91) u114 114),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨Z2830,Z6380,Z2830,Z2830⟩,⟨(R (R Z4254 u27 27) u91 91),Z7127,(R (R Z4254 u27 27) u91 91),(R (R Z4254 u27 27) u91 91)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33447 ok33447)
